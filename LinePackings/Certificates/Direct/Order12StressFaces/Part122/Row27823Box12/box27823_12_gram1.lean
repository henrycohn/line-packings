module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box12.Bounds

/-! # Gram checks for row 27823 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram0_left.bind (run row27823Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27823_12_gram1_run0 : Option (Grid 12) := box27823_12_gram1_run0Rows.map Grid.ofRows
private theorem box27823_12_gram1_run0_eq : (box27823_12_gram0_left.bind (run row27823Orientation.signs 1 0xb253)) = box27823_12_gram1_run0 := by decide +kernel

private theorem box27823_12_gram1_run : box27823_12_gram0_left.bind (run row27823Orientation.signs 1 0xb253) = box27823_12_gram1_run0 :=
  box27823_12_gram1_run0_eq

private def box27823_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram1_run0 0 0 1 11 (103720502629606) false).map Grid.toRows)
private def box27823_12_gram1_left : Option (Grid 12) := box27823_12_gram1_leftRows.map Grid.ofRows
private theorem box27823_12_gram1_left_eq : splitChild? row27823Orientation.signs box27823_12_gram1_run0 0 0 1 11 (103720502629606) false = box27823_12_gram1_left := by decide +kernel

private def box27823_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram1_run0 0 0 1 11 (103720502629606) true).map Grid.toRows)
private def box27823_12_gram1_right : Option (Grid 12) := box27823_12_gram1_rightRows.map Grid.ofRows
private theorem box27823_12_gram1_right_eq : splitChild? row27823Orientation.signs box27823_12_gram1_run0 0 0 1 11 (103720502629606) true = box27823_12_gram1_right := by decide +kernel

private def box27823_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram1_left.bind (run row27823Orientation.signs 3 0x4210321021b5))).map Grid.toRows)
private def box27823_12_gram2_run0 : Option (Grid 12) := box27823_12_gram2_run0Rows.map Grid.ofRows
private theorem box27823_12_gram2_run0_eq : (box27823_12_gram1_left.bind (run row27823Orientation.signs 3 0x4210321021b5)) = box27823_12_gram2_run0 := by decide +kernel

private theorem box27823_12_gram2_run : box27823_12_gram1_left.bind (run row27823Orientation.signs 3 0x4210321021b5) = box27823_12_gram2_run0 :=
  box27823_12_gram2_run0_eq

private def box27823_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram2_run0 0 0 3 11 (-132285631817276) false).map Grid.toRows)
private def box27823_12_gram2_left : Option (Grid 12) := box27823_12_gram2_leftRows.map Grid.ofRows
private theorem box27823_12_gram2_left_eq : splitChild? row27823Orientation.signs box27823_12_gram2_run0 0 0 3 11 (-132285631817276) false = box27823_12_gram2_left := by decide +kernel

private def box27823_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram2_run0 0 0 3 11 (-132285631817276) true).map Grid.toRows)
private def box27823_12_gram2_right : Option (Grid 12) := box27823_12_gram2_rightRows.map Grid.ofRows
private theorem box27823_12_gram2_right_eq : splitChild? row27823Orientation.signs box27823_12_gram2_run0 0 0 3 11 (-132285631817276) true = box27823_12_gram2_right := by decide +kernel

private def box27823_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram2_left.bind (run row27823Orientation.signs 27 0xb42042ba42a7a2b4b4937493b0739753b25353b2ba72b0414231403143b932b997b873b8a2b792b632b598b3b753b253925353b243b1))).map Grid.toRows)
private def box27823_12_gram3_run0 : Option (Grid 12) := box27823_12_gram3_run0Rows.map Grid.ofRows
private theorem box27823_12_gram3_run0_eq : (box27823_12_gram2_left.bind (run row27823Orientation.signs 27 0xb42042ba42a7a2b4b4937493b0739753b25353b2ba72b0414231403143b932b997b873b8a2b792b632b598b3b753b253925353b243b1)) = box27823_12_gram3_run0 := by decide +kernel

private theorem box27823_12_gram3_run : box27823_12_gram2_left.bind (run row27823Orientation.signs 27 0xb42042ba42a7a2b4b4937493b0739753b25353b2ba72b0414231403143b932b997b873b8a2b792b632b598b3b753b253925353b243b1) = box27823_12_gram3_run0 :=
  box27823_12_gram3_run0_eq

def box27823_12_gram3 : Tree 12 := .close 27 0xb42042ba42a7a2b4b4937493b0739753b25353b2ba72b0414231403143b932b997b873b8a2b792b632b598b3b753b253925353b243b1
private theorem box27823_12_gram3_checked : box27823_12_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram3_run (by decide +kernel)

private theorem box27823_12_gram4_run : box27823_12_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_12_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_12_gram2_right

private def box27823_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram2_right 0 0 1 11 (72824466771607) false).map Grid.toRows)
private def box27823_12_gram4_left : Option (Grid 12) := box27823_12_gram4_leftRows.map Grid.ofRows
private theorem box27823_12_gram4_left_eq : splitChild? row27823Orientation.signs box27823_12_gram2_right 0 0 1 11 (72824466771607) false = box27823_12_gram4_left := by decide +kernel

private def box27823_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram2_right 0 0 1 11 (72824466771607) true).map Grid.toRows)
private def box27823_12_gram4_right : Option (Grid 12) := box27823_12_gram4_rightRows.map Grid.ofRows
private theorem box27823_12_gram4_right_eq : splitChild? row27823Orientation.signs box27823_12_gram2_right 0 0 1 11 (72824466771607) true = box27823_12_gram4_right := by decide +kernel

private def box27823_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram4_left.bind (run row27823Orientation.signs 2 0x321021b5))).map Grid.toRows)
private def box27823_12_gram5_run0 : Option (Grid 12) := box27823_12_gram5_run0Rows.map Grid.ofRows
private theorem box27823_12_gram5_run0_eq : (box27823_12_gram4_left.bind (run row27823Orientation.signs 2 0x321021b5)) = box27823_12_gram5_run0 := by decide +kernel

private theorem box27823_12_gram5_run : box27823_12_gram4_left.bind (run row27823Orientation.signs 2 0x321021b5) = box27823_12_gram5_run0 :=
  box27823_12_gram5_run0_eq

private def box27823_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram5_run0 0 0 3 11 (-114669386761807) false).map Grid.toRows)
private def box27823_12_gram5_left : Option (Grid 12) := box27823_12_gram5_leftRows.map Grid.ofRows
private theorem box27823_12_gram5_left_eq : splitChild? row27823Orientation.signs box27823_12_gram5_run0 0 0 3 11 (-114669386761807) false = box27823_12_gram5_left := by decide +kernel

private def box27823_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram5_run0 0 0 3 11 (-114669386761807) true).map Grid.toRows)
private def box27823_12_gram5_right : Option (Grid 12) := box27823_12_gram5_rightRows.map Grid.ofRows
private theorem box27823_12_gram5_right_eq : splitChild? row27823Orientation.signs box27823_12_gram5_run0 0 0 3 11 (-114669386761807) true = box27823_12_gram5_right := by decide +kernel

private def box27823_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram5_left.bind (run row27823Orientation.signs 5 0x63b943b973b898b3b753))).map Grid.toRows)
private def box27823_12_gram6_run0 : Option (Grid 12) := box27823_12_gram6_run0Rows.map Grid.ofRows
private theorem box27823_12_gram6_run0_eq : (box27823_12_gram5_left.bind (run row27823Orientation.signs 5 0x63b943b973b898b3b753)) = box27823_12_gram6_run0 := by decide +kernel

private theorem box27823_12_gram6_run : box27823_12_gram5_left.bind (run row27823Orientation.signs 5 0x63b943b973b898b3b753) = box27823_12_gram6_run0 :=
  box27823_12_gram6_run0_eq

private def box27823_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram6_run0 0 0 1 11 (57376448842607) false).map Grid.toRows)
private def box27823_12_gram6_left : Option (Grid 12) := box27823_12_gram6_leftRows.map Grid.ofRows
private theorem box27823_12_gram6_left_eq : splitChild? row27823Orientation.signs box27823_12_gram6_run0 0 0 1 11 (57376448842607) false = box27823_12_gram6_left := by decide +kernel

private def box27823_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram6_run0 0 0 1 11 (57376448842607) true).map Grid.toRows)
private def box27823_12_gram6_right : Option (Grid 12) := box27823_12_gram6_rightRows.map Grid.ofRows
private theorem box27823_12_gram6_right_eq : splitChild? row27823Orientation.signs box27823_12_gram6_run0 0 0 1 11 (57376448842607) true = box27823_12_gram6_right := by decide +kernel

private def box27823_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram6_left.bind (run row27823Orientation.signs 32 0xba62a2b1b2a1ba51ba21a184a573a372a276a1947632a981321063b932b992b681939681b25161b591b361b365b291b292b621b581b38493925376b284b143b1b251))).map Grid.toRows)
private def box27823_12_gram7_run0 : Option (Grid 12) := box27823_12_gram7_run0Rows.map Grid.ofRows
private theorem box27823_12_gram7_run0_eq : (box27823_12_gram6_left.bind (run row27823Orientation.signs 32 0xba62a2b1b2a1ba51ba21a184a573a372a276a1947632a981321063b932b992b681939681b25161b591b361b365b291b292b621b581b38493925376b284b143b1b251)) = box27823_12_gram7_run0 := by decide +kernel

private def box27823_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram7_run0.bind (run row27823Orientation.signs 1 0xba62))).map Grid.toRows)
private def box27823_12_gram7_run32 : Option (Grid 12) := box27823_12_gram7_run32Rows.map Grid.ofRows
private theorem box27823_12_gram7_run32_eq : (box27823_12_gram7_run0.bind (run row27823Orientation.signs 1 0xba62)) = box27823_12_gram7_run32 := by decide +kernel

private theorem box27823_12_gram7_run : box27823_12_gram6_left.bind (run row27823Orientation.signs 33 0xba62a2b1b2a1ba51ba21a184a573a372a276a1947632a981321063b932b992b681939681b25161b591b361b365b291b292b621b581b38493925376b284b143b1b251) = box27823_12_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 1 0xba62a2b1b2a1ba51ba21a184a573a372a276a1947632a981321063b932b992b681939681b25161b591b361b365b291b292b621b581b38493925376b284b143b1b251 box27823_12_gram7_run0_eq (box27823_12_gram7_run32_eq)

def box27823_12_gram7 : Tree 12 := .close 33 0xba62a2b1b2a1ba51ba21a184a573a372a276a1947632a981321063b932b992b681939681b25161b591b361b365b291b292b621b581b38493925376b284b143b1b251
private theorem box27823_12_gram7_checked : box27823_12_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram7_run (by decide +kernel)

private def box27823_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram6_right.bind (run row27823Orientation.signs 30 0xb42042ba42a7b2a6b0a4a09474b3a062a2b1b7a1b2a1a981a281ba21a184a18660b46184b0414231403164a891b361b3b493849384b143b1ba81b031))).map Grid.toRows)
private def box27823_12_gram8_run0 : Option (Grid 12) := box27823_12_gram8_run0Rows.map Grid.ofRows
private theorem box27823_12_gram8_run0_eq : (box27823_12_gram6_right.bind (run row27823Orientation.signs 30 0xb42042ba42a7b2a6b0a4a09474b3a062a2b1b7a1b2a1a981a281ba21a184a18660b46184b0414231403164a891b361b3b493849384b143b1ba81b031)) = box27823_12_gram8_run0 := by decide +kernel

private theorem box27823_12_gram8_run : box27823_12_gram6_right.bind (run row27823Orientation.signs 30 0xb42042ba42a7b2a6b0a4a09474b3a062a2b1b7a1b2a1a981a281ba21a184a18660b46184b0414231403164a891b361b3b493849384b143b1ba81b031) = box27823_12_gram8_run0 :=
  box27823_12_gram8_run0_eq

def box27823_12_gram8 : Tree 12 := .close 30 0xb42042ba42a7b2a6b0a4a09474b3a062a2b1b7a1b2a1a981a281ba21a184a18660b46184b0414231403164a891b361b3b493849384b143b1ba81b031
private theorem box27823_12_gram8_checked : box27823_12_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram8_run (by decide +kernel)

def box27823_12_gram6 : Tree 12 := .split 5 0x63b943b973b898b3b753 1 11 (57376448842607) box27823_12_gram7 box27823_12_gram8
private theorem box27823_12_gram6_checked : box27823_12_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram6_run box27823_12_gram6_left_eq box27823_12_gram6_right_eq box27823_12_gram7_checked box27823_12_gram8_checked

private def box27823_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram5_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_12_gram9_run0 : Option (Grid 12) := box27823_12_gram9_run0Rows.map Grid.ofRows
private theorem box27823_12_gram9_run0_eq : (box27823_12_gram5_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_12_gram9_run0 := by decide +kernel

private theorem box27823_12_gram9_run : box27823_12_gram5_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_12_gram9_run0 :=
  box27823_12_gram9_run0_eq

private def box27823_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram9_run0 0 0 1 11 (57376448842607) false).map Grid.toRows)
private def box27823_12_gram9_left : Option (Grid 12) := box27823_12_gram9_leftRows.map Grid.ofRows
private theorem box27823_12_gram9_left_eq : splitChild? row27823Orientation.signs box27823_12_gram9_run0 0 0 1 11 (57376448842607) false = box27823_12_gram9_left := by decide +kernel

private def box27823_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram9_run0 0 0 1 11 (57376448842607) true).map Grid.toRows)
private def box27823_12_gram9_right : Option (Grid 12) := box27823_12_gram9_rightRows.map Grid.ofRows
private theorem box27823_12_gram9_right_eq : splitChild? row27823Orientation.signs box27823_12_gram9_run0 0 0 1 11 (57376448842607) true = box27823_12_gram9_right := by decide +kernel

private def box27823_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram9_left.bind (run row27823Orientation.signs 27 0xa82121b0a18484938193a18284b143b182b1b251b051502121b0b490a19491b3908380b1b051502121b091b881b3b49343b1b251b031))).map Grid.toRows)
private def box27823_12_gram10_run0 : Option (Grid 12) := box27823_12_gram10_run0Rows.map Grid.ofRows
private theorem box27823_12_gram10_run0_eq : (box27823_12_gram9_left.bind (run row27823Orientation.signs 27 0xa82121b0a18484938193a18284b143b182b1b251b051502121b0b490a19491b3908380b1b051502121b091b881b3b49343b1b251b031)) = box27823_12_gram10_run0 := by decide +kernel

private theorem box27823_12_gram10_run : box27823_12_gram9_left.bind (run row27823Orientation.signs 27 0xa82121b0a18484938193a18284b143b182b1b251b051502121b0b490a19491b3908380b1b051502121b091b881b3b49343b1b251b031) = box27823_12_gram10_run0 :=
  box27823_12_gram10_run0_eq

def box27823_12_gram10 : Tree 12 := .close 27 0xa82121b0a18484938193a18284b143b182b1b251b051502121b0b490a19491b3908380b1b051502121b091b881b3b49343b1b251b031
private theorem box27823_12_gram10_checked : box27823_12_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram10_run (by decide +kernel)

private def box27823_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram9_right.bind (run row27823Orientation.signs 5 0xb25191b881b384b143b1))).map Grid.toRows)
private def box27823_12_gram11_run0 : Option (Grid 12) := box27823_12_gram11_run0Rows.map Grid.ofRows
private theorem box27823_12_gram11_run0_eq : (box27823_12_gram9_right.bind (run row27823Orientation.signs 5 0xb25191b881b384b143b1)) = box27823_12_gram11_run0 := by decide +kernel

private theorem box27823_12_gram11_run : box27823_12_gram9_right.bind (run row27823Orientation.signs 5 0xb25191b881b384b143b1) = box27823_12_gram11_run0 :=
  box27823_12_gram11_run0_eq

private def box27823_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram11_run0 0 0 3 11 (-105861264234072) false).map Grid.toRows)
private def box27823_12_gram11_left : Option (Grid 12) := box27823_12_gram11_leftRows.map Grid.ofRows
private theorem box27823_12_gram11_left_eq : splitChild? row27823Orientation.signs box27823_12_gram11_run0 0 0 3 11 (-105861264234072) false = box27823_12_gram11_left := by decide +kernel

private def box27823_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram11_run0 0 0 3 11 (-105861264234072) true).map Grid.toRows)
private def box27823_12_gram11_right : Option (Grid 12) := box27823_12_gram11_rightRows.map Grid.ofRows
private theorem box27823_12_gram11_right_eq : splitChild? row27823Orientation.signs box27823_12_gram11_run0 0 0 3 11 (-105861264234072) true = box27823_12_gram11_right := by decide +kernel

private def box27823_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram11_left.bind (run row27823Orientation.signs 29 0xa08480a2a062a2b182b1a0b180b160b1b2a182a1ba81a0414031a82121b061a861b5a1848493819382b14391b25121b098b391b381b343b1b031))).map Grid.toRows)
private def box27823_12_gram12_run0 : Option (Grid 12) := box27823_12_gram12_run0Rows.map Grid.ofRows
private theorem box27823_12_gram12_run0_eq : (box27823_12_gram11_left.bind (run row27823Orientation.signs 29 0xa08480a2a062a2b182b1a0b180b160b1b2a182a1ba81a0414031a82121b061a861b5a1848493819382b14391b25121b098b391b381b343b1b031)) = box27823_12_gram12_run0 := by decide +kernel

private theorem box27823_12_gram12_run : box27823_12_gram11_left.bind (run row27823Orientation.signs 29 0xa08480a2a062a2b182b1a0b180b160b1b2a182a1ba81a0414031a82121b061a861b5a1848493819382b14391b25121b098b391b381b343b1b031) = box27823_12_gram12_run0 :=
  box27823_12_gram12_run0_eq

def box27823_12_gram12 : Tree 12 := .close 29 0xa08480a2a062a2b182b1a0b180b160b1b2a182a1ba81a0414031a82121b061a861b5a1848493819382b14391b25121b098b391b381b343b1b031
private theorem box27823_12_gram12_checked : box27823_12_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram12_run (by decide +kernel)

private def box27823_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram11_right.bind (run row27823Orientation.signs 25 0xa062a2b160b1b2a1ba81a081ba21a821a02121b061a8a1848493819382b143918091b25161b021b098b391b381b380b3b031))).map Grid.toRows)
private def box27823_12_gram13_run0 : Option (Grid 12) := box27823_12_gram13_run0Rows.map Grid.ofRows
private theorem box27823_12_gram13_run0_eq : (box27823_12_gram11_right.bind (run row27823Orientation.signs 25 0xa062a2b160b1b2a1ba81a081ba21a821a02121b061a8a1848493819382b143918091b25161b021b098b391b381b380b3b031)) = box27823_12_gram13_run0 := by decide +kernel

private theorem box27823_12_gram13_run : box27823_12_gram11_right.bind (run row27823Orientation.signs 25 0xa062a2b160b1b2a1ba81a081ba21a821a02121b061a8a1848493819382b143918091b25161b021b098b391b381b380b3b031) = box27823_12_gram13_run0 :=
  box27823_12_gram13_run0_eq

def box27823_12_gram13 : Tree 12 := .close 25 0xa062a2b160b1b2a1ba81a081ba21a821a02121b061a8a1848493819382b143918091b25161b021b098b391b381b380b3b031
private theorem box27823_12_gram13_checked : box27823_12_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram13_run (by decide +kernel)

def box27823_12_gram11 : Tree 12 := .split 5 0xb25191b881b384b143b1 3 11 (-105861264234072) box27823_12_gram12 box27823_12_gram13
private theorem box27823_12_gram11_checked : box27823_12_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram11_run box27823_12_gram11_left_eq box27823_12_gram11_right_eq box27823_12_gram12_checked box27823_12_gram13_checked

def box27823_12_gram9 : Tree 12 := .split 1 0x98b3 1 11 (57376448842607) box27823_12_gram10 box27823_12_gram11
private theorem box27823_12_gram9_checked : box27823_12_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram9_run box27823_12_gram9_left_eq box27823_12_gram9_right_eq box27823_12_gram10_checked box27823_12_gram11_checked

def box27823_12_gram5 : Tree 12 := .split 2 0x321021b5 3 11 (-114669386761807) box27823_12_gram6 box27823_12_gram9
private theorem box27823_12_gram5_checked : box27823_12_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram5_run box27823_12_gram5_left_eq box27823_12_gram5_right_eq box27823_12_gram6_checked box27823_12_gram9_checked

private def box27823_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041))).map Grid.toRows)
private def box27823_12_gram14_run0 : Option (Grid 12) := box27823_12_gram14_run0Rows.map Grid.ofRows
private theorem box27823_12_gram14_run0_eq : (box27823_12_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041)) = box27823_12_gram14_run0 := by decide +kernel

private theorem box27823_12_gram14_run : box27823_12_gram4_right.bind (run row27823Orientation.signs 6 0xa1b861b884b143b1ba81b041) = box27823_12_gram14_run0 :=
  box27823_12_gram14_run0_eq

private def box27823_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram14_run0 0 0 3 11 (-114669386761807) false).map Grid.toRows)
private def box27823_12_gram14_left : Option (Grid 12) := box27823_12_gram14_leftRows.map Grid.ofRows
private theorem box27823_12_gram14_left_eq : splitChild? row27823Orientation.signs box27823_12_gram14_run0 0 0 3 11 (-114669386761807) false = box27823_12_gram14_left := by decide +kernel

private def box27823_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram14_run0 0 0 3 11 (-114669386761807) true).map Grid.toRows)
private def box27823_12_gram14_right : Option (Grid 12) := box27823_12_gram14_rightRows.map Grid.ofRows
private theorem box27823_12_gram14_right_eq : splitChild? row27823Orientation.signs box27823_12_gram14_run0 0 0 3 11 (-114669386761807) true = box27823_12_gram14_right := by decide +kernel

private def box27823_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram14_left.bind (run row27823Orientation.signs 14 0x312032a721a7a394a2b1a981a184849343b973b871b598b391b3b753))).map Grid.toRows)
private def box27823_12_gram15_run0 : Option (Grid 12) := box27823_12_gram15_run0Rows.map Grid.ofRows
private theorem box27823_12_gram15_run0_eq : (box27823_12_gram14_left.bind (run row27823Orientation.signs 14 0x312032a721a7a394a2b1a981a184849343b973b871b598b391b3b753)) = box27823_12_gram15_run0 := by decide +kernel

private theorem box27823_12_gram15_run : box27823_12_gram14_left.bind (run row27823Orientation.signs 14 0x312032a721a7a394a2b1a981a184849343b973b871b598b391b3b753) = box27823_12_gram15_run0 :=
  box27823_12_gram15_run0_eq

def box27823_12_gram15 : Tree 12 := .close 14 0x312032a721a7a394a2b1a981a184849343b973b871b598b391b3b753
private theorem box27823_12_gram15_checked : box27823_12_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram15_run (by decide +kernel)

private def box27823_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram14_right.bind (run row27823Orientation.signs 3 0x64a8849398b3))).map Grid.toRows)
private def box27823_12_gram16_run0 : Option (Grid 12) := box27823_12_gram16_run0Rows.map Grid.ofRows
private theorem box27823_12_gram16_run0_eq : (box27823_12_gram14_right.bind (run row27823Orientation.signs 3 0x64a8849398b3)) = box27823_12_gram16_run0 := by decide +kernel

private theorem box27823_12_gram16_run : box27823_12_gram14_right.bind (run row27823Orientation.signs 3 0x64a8849398b3) = box27823_12_gram16_run0 :=
  box27823_12_gram16_run0_eq

private def box27823_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram16_run0 0 0 1 11 (88272484700606) false).map Grid.toRows)
private def box27823_12_gram16_left : Option (Grid 12) := box27823_12_gram16_leftRows.map Grid.ofRows
private theorem box27823_12_gram16_left_eq : splitChild? row27823Orientation.signs box27823_12_gram16_run0 0 0 1 11 (88272484700606) false = box27823_12_gram16_left := by decide +kernel

private def box27823_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram16_run0 0 0 1 11 (88272484700606) true).map Grid.toRows)
private def box27823_12_gram16_right : Option (Grid 12) := box27823_12_gram16_rightRows.map Grid.ofRows
private theorem box27823_12_gram16_right_eq : splitChild? row27823Orientation.signs box27823_12_gram16_run0 0 0 1 11 (88272484700606) true = box27823_12_gram16_right := by decide +kernel

private def box27823_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram16_left.bind (run row27823Orientation.signs 2 0x403184b1))).map Grid.toRows)
private def box27823_12_gram17_run0 : Option (Grid 12) := box27823_12_gram17_run0Rows.map Grid.ofRows
private theorem box27823_12_gram17_run0_eq : (box27823_12_gram16_left.bind (run row27823Orientation.signs 2 0x403184b1)) = box27823_12_gram17_run0 := by decide +kernel

private theorem box27823_12_gram17_run : box27823_12_gram16_left.bind (run row27823Orientation.signs 2 0x403184b1) = box27823_12_gram17_run0 :=
  box27823_12_gram17_run0_eq

private def box27823_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram17_run0 0 0 3 11 (-105861264234072) false).map Grid.toRows)
private def box27823_12_gram17_left : Option (Grid 12) := box27823_12_gram17_leftRows.map Grid.ofRows
private theorem box27823_12_gram17_left_eq : splitChild? row27823Orientation.signs box27823_12_gram17_run0 0 0 3 11 (-105861264234072) false = box27823_12_gram17_left := by decide +kernel

private def box27823_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_12_gram17_run0 0 0 3 11 (-105861264234072) true).map Grid.toRows)
private def box27823_12_gram17_right : Option (Grid 12) := box27823_12_gram17_rightRows.map Grid.ofRows
private theorem box27823_12_gram17_right_eq : splitChild? row27823Orientation.signs box27823_12_gram17_run0 0 0 3 11 (-105861264234072) true = box27823_12_gram17_right := by decide +kernel

private def box27823_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram17_left.bind (run row27823Orientation.signs 32 0xa062a2b1b2a1ba212130321032a721a760b4a394a0949083a2b18091a981914064a8a086a184b493849360b2b041403143b973b871b598b391b3b753b25343b1b031))).map Grid.toRows)
private def box27823_12_gram18_run0 : Option (Grid 12) := box27823_12_gram18_run0Rows.map Grid.ofRows
private theorem box27823_12_gram18_run0_eq : (box27823_12_gram17_left.bind (run row27823Orientation.signs 32 0xa062a2b1b2a1ba212130321032a721a760b4a394a0949083a2b18091a981914064a8a086a184b493849360b2b041403143b973b871b598b391b3b753b25343b1b031)) = box27823_12_gram18_run0 := by decide +kernel

private def box27823_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram18_run0.bind (run row27823Orientation.signs 1 0xa062))).map Grid.toRows)
private def box27823_12_gram18_run32 : Option (Grid 12) := box27823_12_gram18_run32Rows.map Grid.ofRows
private theorem box27823_12_gram18_run32_eq : (box27823_12_gram18_run0.bind (run row27823Orientation.signs 1 0xa062)) = box27823_12_gram18_run32 := by decide +kernel

private theorem box27823_12_gram18_run : box27823_12_gram17_left.bind (run row27823Orientation.signs 33 0xa062a2b1b2a1ba212130321032a721a760b4a394a0949083a2b18091a981914064a8a086a184b493849360b2b041403143b973b871b598b391b3b753b25343b1b031) = box27823_12_gram18_run32 :=
  run_from_eq row27823Orientation.signs 32 1 0xa062a2b1b2a1ba212130321032a721a760b4a394a0949083a2b18091a981914064a8a086a184b493849360b2b041403143b973b871b598b391b3b753b25343b1b031 box27823_12_gram18_run0_eq (box27823_12_gram18_run32_eq)

def box27823_12_gram18 : Tree 12 := .close 33 0xa062a2b1b2a1ba212130321032a721a760b4a394a0949083a2b18091a981914064a8a086a184b493849360b2b041403143b973b871b598b391b3b753b25343b1b031
private theorem box27823_12_gram18_checked : box27823_12_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27823_12_gram18_run (by decide +kernel)

private def box27823_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram17_right.bind (run row27823Orientation.signs 28 0xb0a4b0a2a06260b1a2b0ba40ba2061a8a094a18484939083a062a2b160b18091ba81a98121b091b861a8a18498b391b381b380b3b493b031))).map Grid.toRows)
private def box27823_12_gram19_run0 : Option (Grid 12) := box27823_12_gram19_run0Rows.map Grid.ofRows
private theorem box27823_12_gram19_run0_eq : (box27823_12_gram17_right.bind (run row27823Orientation.signs 28 0xb0a4b0a2a06260b1a2b0ba40ba2061a8a094a18484939083a062a2b160b18091ba81a98121b091b861a8a18498b391b381b380b3b493b031)) = box27823_12_gram19_run0 := by decide +kernel

private theorem box27823_12_gram19_run : box27823_12_gram17_right.bind (run row27823Orientation.signs 28 0xb0a4b0a2a06260b1a2b0ba40ba2061a8a094a18484939083a062a2b160b18091ba81a98121b091b861a8a18498b391b381b380b3b493b031) = box27823_12_gram19_run0 :=
  box27823_12_gram19_run0_eq

def box27823_12_gram19 : Tree 12 := .close 28 0xb0a4b0a2a06260b1a2b0ba40ba2061a8a094a18484939083a062a2b160b18091ba81a98121b091b861a8a18498b391b381b380b3b493b031
private theorem box27823_12_gram19_checked : box27823_12_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram19_run (by decide +kernel)

def box27823_12_gram17 : Tree 12 := .split 2 0x403184b1 3 11 (-105861264234072) box27823_12_gram18 box27823_12_gram19
private theorem box27823_12_gram17_checked : box27823_12_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram17_run box27823_12_gram17_left_eq box27823_12_gram17_right_eq box27823_12_gram18_checked box27823_12_gram19_checked

private def box27823_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram16_right.bind (run row27823Orientation.signs 32 0xb04242b0b4a0b2a0ba4042bab253a0625341a2b042a660b4a0949083a06254b1a2b18091a9814031541064a860b4a18491b380b3b493849360b284b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_12_gram20_run0 : Option (Grid 12) := box27823_12_gram20_run0Rows.map Grid.ofRows
private theorem box27823_12_gram20_run0_eq : (box27823_12_gram16_right.bind (run row27823Orientation.signs 32 0xb04242b0b4a0b2a0ba4042bab253a0625341a2b042a660b4a0949083a06254b1a2b18091a9814031541064a860b4a18491b380b3b493849360b284b143b150b1ba81b041b031)) = box27823_12_gram20_run0 := by decide +kernel

private def box27823_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram20_run0.bind (run row27823Orientation.signs 3 0xb04242b0b4a0))).map Grid.toRows)
private def box27823_12_gram20_run32 : Option (Grid 12) := box27823_12_gram20_run32Rows.map Grid.ofRows
private theorem box27823_12_gram20_run32_eq : (box27823_12_gram20_run0.bind (run row27823Orientation.signs 3 0xb04242b0b4a0)) = box27823_12_gram20_run32 := by decide +kernel

private theorem box27823_12_gram20_run : box27823_12_gram16_right.bind (run row27823Orientation.signs 35 0xb04242b0b4a0b2a0ba4042bab253a0625341a2b042a660b4a0949083a06254b1a2b18091a9814031541064a860b4a18491b380b3b493849360b284b143b150b1ba81b041b031) = box27823_12_gram20_run32 :=
  run_from_eq row27823Orientation.signs 32 3 0xb04242b0b4a0b2a0ba4042bab253a0625341a2b042a660b4a0949083a06254b1a2b18091a9814031541064a860b4a18491b380b3b493849360b284b143b150b1ba81b041b031 box27823_12_gram20_run0_eq (box27823_12_gram20_run32_eq)

def box27823_12_gram20 : Tree 12 := .close 35 0xb04242b0b4a0b2a0ba4042bab253a0625341a2b042a660b4a0949083a06254b1a2b18091a9814031541064a860b4a18491b380b3b493849360b284b143b150b1ba81b041b031
private theorem box27823_12_gram20_checked : box27823_12_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram20_run (by decide +kernel)

def box27823_12_gram16 : Tree 12 := .split 3 0x64a8849398b3 1 11 (88272484700606) box27823_12_gram17 box27823_12_gram20
private theorem box27823_12_gram16_checked : box27823_12_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram16_run box27823_12_gram16_left_eq box27823_12_gram16_right_eq box27823_12_gram17_checked box27823_12_gram20_checked

def box27823_12_gram14 : Tree 12 := .split 6 0xa1b861b884b143b1ba81b041 3 11 (-114669386761807) box27823_12_gram15 box27823_12_gram16
private theorem box27823_12_gram14_checked : box27823_12_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram14_run box27823_12_gram14_left_eq box27823_12_gram14_right_eq box27823_12_gram15_checked box27823_12_gram16_checked

def box27823_12_gram4 : Tree 12 := .split 0 0x0 1 11 (72824466771607) box27823_12_gram5 box27823_12_gram14
private theorem box27823_12_gram4_checked : box27823_12_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_12_gram4_run box27823_12_gram4_left_eq box27823_12_gram4_right_eq box27823_12_gram5_checked box27823_12_gram14_checked

def box27823_12_gram2 : Tree 12 := .split 3 0x4210321021b5 3 11 (-132285631817276) box27823_12_gram3 box27823_12_gram4
private theorem box27823_12_gram2_checked : box27823_12_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram2_run box27823_12_gram2_left_eq box27823_12_gram2_right_eq box27823_12_gram3_checked box27823_12_gram4_checked

private def box27823_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_12_gram1_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_12_gram21_run0 : Option (Grid 12) := box27823_12_gram21_run0Rows.map Grid.ofRows
private theorem box27823_12_gram21_run0_eq : (box27823_12_gram1_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_12_gram21_run0 := by decide +kernel

private theorem box27823_12_gram21_run : box27823_12_gram1_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_12_gram21_run0 :=
  box27823_12_gram21_run0_eq

def box27823_12_gram21 : Tree 12 := .close 1 0x43b1
private theorem box27823_12_gram21_checked : box27823_12_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_12_gram21_run (by decide +kernel)

def box27823_12_gram1 : Tree 12 := .split 1 0xb253 1 11 (103720502629606) box27823_12_gram2 box27823_12_gram21
theorem box27823_12_gram1_checked : box27823_12_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_12_gram1_run box27823_12_gram1_left_eq box27823_12_gram1_right_eq box27823_12_gram2_checked box27823_12_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
