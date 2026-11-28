module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.Bounds

/-! # Gram checks for row 27785 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram0_left.bind (run row27785Orientation.signs 3 0xb083b3846481))).map Grid.toRows)
private def box27785_3_gram1_run0 : Option (Grid 12) := box27785_3_gram1_run0Rows.map Grid.ofRows
private theorem box27785_3_gram1_run0_eq : (box27785_3_gram0_left.bind (run row27785Orientation.signs 3 0xb083b3846481)) = box27785_3_gram1_run0 := by decide +kernel

private theorem box27785_3_gram1_run : box27785_3_gram0_left.bind (run row27785Orientation.signs 3 0xb083b3846481) = box27785_3_gram1_run0 :=
  box27785_3_gram1_run0_eq

private def box27785_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram1_run0 0 0 3 4 (92876586337142) false).map Grid.toRows)
private def box27785_3_gram1_left : Option (Grid 12) := box27785_3_gram1_leftRows.map Grid.ofRows
private theorem box27785_3_gram1_left_eq : splitChild? row27785Orientation.signs box27785_3_gram1_run0 0 0 3 4 (92876586337142) false = box27785_3_gram1_left := by decide +kernel

private def box27785_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram1_run0 0 0 3 4 (92876586337142) true).map Grid.toRows)
private def box27785_3_gram1_right : Option (Grid 12) := box27785_3_gram1_rightRows.map Grid.ofRows
private theorem box27785_3_gram1_right_eq : splitChild? row27785Orientation.signs box27785_3_gram1_run0 0 0 3 4 (92876586337142) true = box27785_3_gram1_right := by decide +kernel

private def box27785_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram1_left.bind (run row27785Orientation.signs 10 0xb193b384a0535043b481435154a3b19391435431))).map Grid.toRows)
private def box27785_3_gram2_run0 : Option (Grid 12) := box27785_3_gram2_run0Rows.map Grid.ofRows
private theorem box27785_3_gram2_run0_eq : (box27785_3_gram1_left.bind (run row27785Orientation.signs 10 0xb193b384a0535043b481435154a3b19391435431)) = box27785_3_gram2_run0 := by decide +kernel

private theorem box27785_3_gram2_run : box27785_3_gram1_left.bind (run row27785Orientation.signs 10 0xb193b384a0535043b481435154a3b19391435431) = box27785_3_gram2_run0 :=
  box27785_3_gram2_run0_eq

private def box27785_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram2_run0 0 0 4 8 (-141222019074731) false).map Grid.toRows)
private def box27785_3_gram2_left : Option (Grid 12) := box27785_3_gram2_leftRows.map Grid.ofRows
private theorem box27785_3_gram2_left_eq : splitChild? row27785Orientation.signs box27785_3_gram2_run0 0 0 4 8 (-141222019074731) false = box27785_3_gram2_left := by decide +kernel

private def box27785_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram2_run0 0 0 4 8 (-141222019074731) true).map Grid.toRows)
private def box27785_3_gram2_right : Option (Grid 12) := box27785_3_gram2_rightRows.map Grid.ofRows
private theorem box27785_3_gram2_right_eq : splitChild? row27785Orientation.signs box27785_3_gram2_run0 0 0 4 8 (-141222019074731) true = box27785_3_gram2_right := by decide +kernel

private def box27785_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram2_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_3_gram3_run0 : Option (Grid 12) := box27785_3_gram3_run0Rows.map Grid.ofRows
private theorem box27785_3_gram3_run0_eq : (box27785_3_gram2_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_3_gram3_run0 := by decide +kernel

private theorem box27785_3_gram3_run : box27785_3_gram2_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_3_gram3_run0 :=
  box27785_3_gram3_run0_eq

def box27785_3_gram3 : Tree 12 := .close 1 0xb384
private theorem box27785_3_gram3_checked : box27785_3_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram3_run (by decide +kernel)

private def box27785_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram2_right.bind (run row27785Orientation.signs 3 0x85a4a784b184))).map Grid.toRows)
private def box27785_3_gram4_run0 : Option (Grid 12) := box27785_3_gram4_run0Rows.map Grid.ofRows
private theorem box27785_3_gram4_run0_eq : (box27785_3_gram2_right.bind (run row27785Orientation.signs 3 0x85a4a784b184)) = box27785_3_gram4_run0 := by decide +kernel

private theorem box27785_3_gram4_run : box27785_3_gram2_right.bind (run row27785Orientation.signs 3 0x85a4a784b184) = box27785_3_gram4_run0 :=
  box27785_3_gram4_run0_eq

private def box27785_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram4_run0 0 0 3 4 (73451040290121) false).map Grid.toRows)
private def box27785_3_gram4_left : Option (Grid 12) := box27785_3_gram4_leftRows.map Grid.ofRows
private theorem box27785_3_gram4_left_eq : splitChild? row27785Orientation.signs box27785_3_gram4_run0 0 0 3 4 (73451040290121) false = box27785_3_gram4_left := by decide +kernel

private def box27785_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram4_run0 0 0 3 4 (73451040290121) true).map Grid.toRows)
private def box27785_3_gram4_right : Option (Grid 12) := box27785_3_gram4_rightRows.map Grid.ofRows
private theorem box27785_3_gram4_right_eq : splitChild? row27785Orientation.signs box27785_3_gram4_run0 0 0 3 4 (73451040290121) true = box27785_3_gram4_right := by decide +kernel

private def box27785_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram4_left.bind (run row27785Orientation.signs 32 0xb043b072706276b1b26143512150521060b9b7a8b09852b696a561a5ba85a685b48585a471a480a470a450a4a954a154a05454a3b59398539543b043a04390439541534154314031))).map Grid.toRows)
private def box27785_3_gram5_run0 : Option (Grid 12) := box27785_3_gram5_run0Rows.map Grid.ofRows
private theorem box27785_3_gram5_run0_eq : (box27785_3_gram4_left.bind (run row27785Orientation.signs 32 0xb043b072706276b1b26143512150521060b9b7a8b09852b696a561a5ba85a685b48585a471a480a470a450a4a954a154a05454a3b59398539543b043a04390439541534154314031)) = box27785_3_gram5_run0 := by decide +kernel

private def box27785_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram5_run0.bind (run row27785Orientation.signs 4 0xb043b072706276b1))).map Grid.toRows)
private def box27785_3_gram5_run32 : Option (Grid 12) := box27785_3_gram5_run32Rows.map Grid.ofRows
private theorem box27785_3_gram5_run32_eq : (box27785_3_gram5_run0.bind (run row27785Orientation.signs 4 0xb043b072706276b1)) = box27785_3_gram5_run32 := by decide +kernel

private theorem box27785_3_gram5_run : box27785_3_gram4_left.bind (run row27785Orientation.signs 36 0xb043b072706276b1b26143512150521060b9b7a8b09852b696a561a5ba85a685b48585a471a480a470a450a4a954a154a05454a3b59398539543b043a04390439541534154314031) = box27785_3_gram5_run32 :=
  run_from_eq row27785Orientation.signs 32 4 0xb043b072706276b1b26143512150521060b9b7a8b09852b696a561a5ba85a685b48585a471a480a470a450a4a954a154a05454a3b59398539543b043a04390439541534154314031 box27785_3_gram5_run0_eq (box27785_3_gram5_run32_eq)

def box27785_3_gram5 : Tree 12 := .close 36 0xb043b072706276b1b26143512150521060b9b7a8b09852b696a561a5ba85a685b48585a471a480a470a450a4a954a154a05454a3b59398539543b043a04390439541534154314031
private theorem box27785_3_gram5_checked : box27785_3_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram5_run (by decide +kernel)

private def box27785_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram4_right.bind (run row27785Orientation.signs 32 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8ba74a05454a3a043a3b8b7a85341ba40ba74a05454a3a3b8b7a864b7ba74ba40b490b193b083b0436072b49070a4b384b084a0549143b043a043904380434031))).map Grid.toRows)
private def box27785_3_gram6_run0 : Option (Grid 12) := box27785_3_gram6_run0Rows.map Grid.ofRows
private theorem box27785_3_gram6_run0_eq : (box27785_3_gram4_right.bind (run row27785Orientation.signs 32 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8ba74a05454a3a043a3b8b7a85341ba40ba74a05454a3a3b8b7a864b7ba74ba40b490b193b083b0436072b49070a4b384b084a0549143b043a043904380434031)) = box27785_3_gram6_run0 := by decide +kernel

private def box27785_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8))).map Grid.toRows)
private def box27785_3_gram6_run32 : Option (Grid 12) := box27785_3_gram6_run32Rows.map Grid.ofRows
private theorem box27785_3_gram6_run32_eq : (box27785_3_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8)) = box27785_3_gram6_run32 := by decide +kernel

private def box27785_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram6_run32.bind (run row27785Orientation.signs 7 0xa3b860b4ba74a154a05454a3a043))).map Grid.toRows)
private def box27785_3_gram6_run64 : Option (Grid 12) := box27785_3_gram6_run64Rows.map Grid.ofRows
private theorem box27785_3_gram6_run64_eq : (box27785_3_gram6_run32.bind (run row27785Orientation.signs 7 0xa3b860b4ba74a154a05454a3a043)) = box27785_3_gram6_run64 := by decide +kernel

private theorem box27785_3_gram6_run : box27785_3_gram4_right.bind (run row27785Orientation.signs 71 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8ba74a05454a3a043a3b8b7a85341ba40ba74a05454a3a3b8b7a864b7ba74ba40b490b193b083b0436072b49070a4b384b084a0549143b043a043904380434031) = box27785_3_gram6_run64 :=
  run_from_eq row27785Orientation.signs 32 39 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8ba74a05454a3a043a3b8b7a85341ba40ba74a05454a3a3b8b7a864b7ba74ba40b490b193b083b0436072b49070a4b384b084a0549143b043a043904380434031 box27785_3_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 7 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8 box27785_3_gram6_run32_eq (box27785_3_gram6_run64_eq))

private def box27785_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram6_run64 0 0 4 8 (-123898412514721) false).map Grid.toRows)
private def box27785_3_gram6_left : Option (Grid 12) := box27785_3_gram6_leftRows.map Grid.ofRows
private theorem box27785_3_gram6_left_eq : splitChild? row27785Orientation.signs box27785_3_gram6_run64 0 0 4 8 (-123898412514721) false = box27785_3_gram6_left := by decide +kernel

private def box27785_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram6_run64 0 0 4 8 (-123898412514721) true).map Grid.toRows)
private def box27785_3_gram6_right : Option (Grid 12) := box27785_3_gram6_rightRows.map Grid.ofRows
private theorem box27785_3_gram6_right_eq : splitChild? row27785Orientation.signs box27785_3_gram6_run64 0 0 4 8 (-123898412514721) true = box27785_3_gram6_right := by decide +kernel

private def box27785_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram6_left.bind (run row27785Orientation.signs 32 0xb76575637653b543b781b5717351762121b0b4902160617575b463b481b460b475a471a4a784b384b184a184b08454a3b483b543a1438043b481648161506340))).map Grid.toRows)
private def box27785_3_gram7_run0 : Option (Grid 12) := box27785_3_gram7_run0Rows.map Grid.ofRows
private theorem box27785_3_gram7_run0_eq : (box27785_3_gram6_left.bind (run row27785Orientation.signs 32 0xb76575637653b543b781b5717351762121b0b4902160617575b463b481b460b475a471a4a784b384b184a184b08454a3b483b543a1438043b481648161506340)) = box27785_3_gram7_run0 := by decide +kernel

private theorem box27785_3_gram7_run : box27785_3_gram6_left.bind (run row27785Orientation.signs 32 0xb76575637653b543b781b5717351762121b0b4902160617575b463b481b460b475a471a4a784b384b184a184b08454a3b483b543a1438043b481648161506340) = box27785_3_gram7_run0 :=
  box27785_3_gram7_run0_eq

def box27785_3_gram7 : Tree 12 := .close 32 0xb76575637653b543b781b5717351762121b0b4902160617575b463b481b460b475a471a4a784b384b184a184b08454a3b483b543a1438043b481648161506340
private theorem box27785_3_gram7_checked : box27785_3_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram7_run (by decide +kernel)

private def box27785_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram6_right.bind (run row27785Orientation.signs 23 0x108585a450a4a0748074706276b1b7a8617580b460b475a471a470a4a784b084a154a05454a3a14364506150ba40))).map Grid.toRows)
private def box27785_3_gram8_run0 : Option (Grid 12) := box27785_3_gram8_run0Rows.map Grid.ofRows
private theorem box27785_3_gram8_run0_eq : (box27785_3_gram6_right.bind (run row27785Orientation.signs 23 0x108585a450a4a0748074706276b1b7a8617580b460b475a471a470a4a784b084a154a05454a3a14364506150ba40)) = box27785_3_gram8_run0 := by decide +kernel

private theorem box27785_3_gram8_run : box27785_3_gram6_right.bind (run row27785Orientation.signs 23 0x108585a450a4a0748074706276b1b7a8617580b460b475a471a470a4a784b084a154a05454a3a14364506150ba40) = box27785_3_gram8_run0 :=
  box27785_3_gram8_run0_eq

def box27785_3_gram8 : Tree 12 := .close 23 0x108585a450a4a0748074706276b1b7a8617580b460b475a471a470a4a784b084a154a05454a3a14364506150ba40
private theorem box27785_3_gram8_checked : box27785_3_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram8_run (by decide +kernel)

def box27785_3_gram6 : Tree 12 := .split 71 0xa3b860b4ba74a154a05454a3a04350316450ba40a3b8b7a860b4ba74a05454a3a043607253416450ba40a3b8b7a860b470a4ba74a05454a3a0436450ba40a3b8b7a860b4a05454a35031ba40a3b8ba74a05454a3a043a3b8b7a85341ba40ba74a05454a3a3b8b7a864b7ba74ba40b490b193b083b0436072b49070a4b384b084a0549143b043a043904380434031 4 8 (-123898412514721) box27785_3_gram7 box27785_3_gram8
private theorem box27785_3_gram6_checked : box27785_3_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram6_run box27785_3_gram6_left_eq box27785_3_gram6_right_eq box27785_3_gram7_checked box27785_3_gram8_checked

def box27785_3_gram4 : Tree 12 := .split 3 0x85a4a784b184 3 4 (73451040290121) box27785_3_gram5 box27785_3_gram6
private theorem box27785_3_gram4_checked : box27785_3_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram4_run box27785_3_gram4_left_eq box27785_3_gram4_right_eq box27785_3_gram5_checked box27785_3_gram6_checked

def box27785_3_gram2 : Tree 12 := .split 10 0xb193b384a0535043b481435154a3b19391435431 4 8 (-141222019074731) box27785_3_gram3 box27785_3_gram4
private theorem box27785_3_gram2_checked : box27785_3_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram2_run box27785_3_gram2_left_eq box27785_3_gram2_right_eq box27785_3_gram3_checked box27785_3_gram4_checked

private def box27785_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram1_right.bind (run row27785Orientation.signs 22 0x71b4a784b184b193b0839143804354318430403143b9b49075a4a784b083804354314031843043b9b384b483))).map Grid.toRows)
private def box27785_3_gram9_run0 : Option (Grid 12) := box27785_3_gram9_run0Rows.map Grid.ofRows
private theorem box27785_3_gram9_run0_eq : (box27785_3_gram1_right.bind (run row27785Orientation.signs 22 0x71b4a784b184b193b0839143804354318430403143b9b49075a4a784b083804354314031843043b9b384b483)) = box27785_3_gram9_run0 := by decide +kernel

private theorem box27785_3_gram9_run : box27785_3_gram1_right.bind (run row27785Orientation.signs 22 0x71b4a784b184b193b0839143804354318430403143b9b49075a4a784b083804354314031843043b9b384b483) = box27785_3_gram9_run0 :=
  box27785_3_gram9_run0_eq

private def box27785_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram9_run0 0 0 4 8 (-124366482027098) false).map Grid.toRows)
private def box27785_3_gram9_left : Option (Grid 12) := box27785_3_gram9_leftRows.map Grid.ofRows
private theorem box27785_3_gram9_left_eq : splitChild? row27785Orientation.signs box27785_3_gram9_run0 0 0 4 8 (-124366482027098) false = box27785_3_gram9_left := by decide +kernel

private def box27785_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram9_run0 0 0 4 8 (-124366482027098) true).map Grid.toRows)
private def box27785_3_gram9_right : Option (Grid 12) := box27785_3_gram9_rightRows.map Grid.ofRows
private theorem box27785_3_gram9_right_eq : splitChild? row27785Orientation.signs box27785_3_gram9_run0 0 0 4 8 (-124366482027098) true = box27785_3_gram9_right := by decide +kernel

private def box27785_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram9_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_3_gram10_run0 : Option (Grid 12) := box27785_3_gram10_run0Rows.map Grid.ofRows
private theorem box27785_3_gram10_run0_eq : (box27785_3_gram9_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_3_gram10_run0 := by decide +kernel

private theorem box27785_3_gram10_run : box27785_3_gram9_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_3_gram10_run0 :=
  box27785_3_gram10_run0_eq

def box27785_3_gram10 : Tree 12 := .close 1 0x8043
private theorem box27785_3_gram10_checked : box27785_3_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram10_run (by decide +kernel)

private def box27785_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram9_right.bind (run row27785Orientation.signs 32 0x21b6b276b176617571a475a376b275325371b240324021303210a3b8a1b8b7a873a842b761b721b7a18775b673a471a4ba7475a3a3b8a1b8b7a8ba84a7847384a184ba74b781b541b490))).map Grid.toRows)
private def box27785_3_gram11_run0 : Option (Grid 12) := box27785_3_gram11_run0Rows.map Grid.ofRows
private theorem box27785_3_gram11_run0_eq : (box27785_3_gram9_right.bind (run row27785Orientation.signs 32 0x21b6b276b176617571a475a376b275325371b240324021303210a3b8a1b8b7a873a842b761b721b7a18775b673a471a4ba7475a3a3b8a1b8b7a8ba84a7847384a184ba74b781b541b490)) = box27785_3_gram11_run0 := by decide +kernel

private def box27785_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram11_run0.bind (run row27785Orientation.signs 5 0x21b6b276b176617571a4))).map Grid.toRows)
private def box27785_3_gram11_run32 : Option (Grid 12) := box27785_3_gram11_run32Rows.map Grid.ofRows
private theorem box27785_3_gram11_run32_eq : (box27785_3_gram11_run0.bind (run row27785Orientation.signs 5 0x21b6b276b176617571a4)) = box27785_3_gram11_run32 := by decide +kernel

private theorem box27785_3_gram11_run : box27785_3_gram9_right.bind (run row27785Orientation.signs 37 0x21b6b276b176617571a475a376b275325371b240324021303210a3b8a1b8b7a873a842b761b721b7a18775b673a471a4ba7475a3a3b8a1b8b7a8ba84a7847384a184ba74b781b541b490) = box27785_3_gram11_run32 :=
  run_from_eq row27785Orientation.signs 32 5 0x21b6b276b176617571a475a376b275325371b240324021303210a3b8a1b8b7a873a842b761b721b7a18775b673a471a4ba7475a3a3b8a1b8b7a8ba84a7847384a184ba74b781b541b490 box27785_3_gram11_run0_eq (box27785_3_gram11_run32_eq)

def box27785_3_gram11 : Tree 12 := .close 37 0x21b6b276b176617571a475a376b275325371b240324021303210a3b8a1b8b7a873a842b761b721b7a18775b673a471a4ba7475a3a3b8a1b8b7a8ba84a7847384a184ba74b781b541b490
private theorem box27785_3_gram11_checked : box27785_3_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram11_run (by decide +kernel)

def box27785_3_gram9 : Tree 12 := .split 22 0x71b4a784b184b193b0839143804354318430403143b9b49075a4a784b083804354314031843043b9b384b483 4 8 (-124366482027098) box27785_3_gram10 box27785_3_gram11
private theorem box27785_3_gram9_checked : box27785_3_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram9_run box27785_3_gram9_left_eq box27785_3_gram9_right_eq box27785_3_gram10_checked box27785_3_gram11_checked

def box27785_3_gram1 : Tree 12 := .split 3 0xb083b3846481 3 4 (92876586337142) box27785_3_gram2 box27785_3_gram9
theorem box27785_3_gram1_checked : box27785_3_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram1_run box27785_3_gram1_left_eq box27785_3_gram1_right_eq box27785_3_gram2_checked box27785_3_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
