module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.Bounds

/-! # Gram checks for row 12864 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram0_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_10_gram1_run0 : Option (Grid 12) := box12864_10_gram1_run0Rows.map Grid.ofRows
private theorem box12864_10_gram1_run0_eq : (box12864_10_gram0_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_10_gram1_run0 := by decide +kernel

private theorem box12864_10_gram1_run : box12864_10_gram0_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_10_gram1_run0 :=
  box12864_10_gram1_run0_eq

private def box12864_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram1_run0 0 0 5 6 (76044143755605) false).map Grid.toRows)
private def box12864_10_gram1_left : Option (Grid 12) := box12864_10_gram1_leftRows.map Grid.ofRows
private theorem box12864_10_gram1_left_eq : splitChild? row12864Orientation.signs box12864_10_gram1_run0 0 0 5 6 (76044143755605) false = box12864_10_gram1_left := by decide +kernel

private def box12864_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram1_run0 0 0 5 6 (76044143755605) true).map Grid.toRows)
private def box12864_10_gram1_right : Option (Grid 12) := box12864_10_gram1_rightRows.map Grid.ofRows
private theorem box12864_10_gram1_right_eq : splitChild? row12864Orientation.signs box12864_10_gram1_run0 0 0 5 6 (76044143755605) true = box12864_10_gram1_right := by decide +kernel

private def box12864_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram1_left.bind (run row12864Orientation.signs 9 0x42baa2b5ba42b265426565b2b26565b2b265))).map Grid.toRows)
private def box12864_10_gram2_run0 : Option (Grid 12) := box12864_10_gram2_run0Rows.map Grid.ofRows
private theorem box12864_10_gram2_run0_eq : (box12864_10_gram1_left.bind (run row12864Orientation.signs 9 0x42baa2b5ba42b265426565b2b26565b2b265)) = box12864_10_gram2_run0 := by decide +kernel

private theorem box12864_10_gram2_run : box12864_10_gram1_left.bind (run row12864Orientation.signs 9 0x42baa2b5ba42b265426565b2b26565b2b265) = box12864_10_gram2_run0 :=
  box12864_10_gram2_run0_eq

private def box12864_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram2_run0 0 0 4 6 (-159046776926075) false).map Grid.toRows)
private def box12864_10_gram2_left : Option (Grid 12) := box12864_10_gram2_leftRows.map Grid.ofRows
private theorem box12864_10_gram2_left_eq : splitChild? row12864Orientation.signs box12864_10_gram2_run0 0 0 4 6 (-159046776926075) false = box12864_10_gram2_left := by decide +kernel

private def box12864_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram2_run0 0 0 4 6 (-159046776926075) true).map Grid.toRows)
private def box12864_10_gram2_right : Option (Grid 12) := box12864_10_gram2_rightRows.map Grid.ofRows
private theorem box12864_10_gram2_right_eq : splitChild? row12864Orientation.signs box12864_10_gram2_run0 0 0 4 6 (-159046776926075) true = box12864_10_gram2_right := by decide +kernel

private def box12864_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram2_left.bind (run row12864Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12864_10_gram3_run0 : Option (Grid 12) := box12864_10_gram3_run0Rows.map Grid.ofRows
private theorem box12864_10_gram3_run0_eq : (box12864_10_gram2_left.bind (run row12864Orientation.signs 1 0x6042)) = box12864_10_gram3_run0 := by decide +kernel

private theorem box12864_10_gram3_run : box12864_10_gram2_left.bind (run row12864Orientation.signs 1 0x6042) = box12864_10_gram3_run0 :=
  box12864_10_gram3_run0_eq

def box12864_10_gram3 : Tree 12 := .close 1 0x6042
private theorem box12864_10_gram3_checked : box12864_10_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram3_run (by decide +kernel)

private def box12864_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram2_right.bind (run row12864Orientation.signs 32 0xb43243212130321042ba21b6ba7561b475a4b164b1a22130321021b6a2b5b4a574a5ba7561b475a46194b164b1a291a22130321021a9a2b5b4a574656194a964b364a65465b291a2ba42))).map Grid.toRows)
private def box12864_10_gram4_run0 : Option (Grid 12) := box12864_10_gram4_run0Rows.map Grid.ofRows
private theorem box12864_10_gram4_run0_eq : (box12864_10_gram2_right.bind (run row12864Orientation.signs 32 0xb43243212130321042ba21b6ba7561b475a4b164b1a22130321021b6a2b5b4a574a5ba7561b475a46194b164b1a291a22130321021a9a2b5b4a574656194a964b364a65465b291a2ba42)) = box12864_10_gram4_run0 := by decide +kernel

private def box12864_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram4_run0.bind (run row12864Orientation.signs 5 0xb43243212130321042ba))).map Grid.toRows)
private def box12864_10_gram4_run32 : Option (Grid 12) := box12864_10_gram4_run32Rows.map Grid.ofRows
private theorem box12864_10_gram4_run32_eq : (box12864_10_gram4_run0.bind (run row12864Orientation.signs 5 0xb43243212130321042ba)) = box12864_10_gram4_run32 := by decide +kernel

private theorem box12864_10_gram4_run : box12864_10_gram2_right.bind (run row12864Orientation.signs 37 0xb43243212130321042ba21b6ba7561b475a4b164b1a22130321021b6a2b5b4a574a5ba7561b475a46194b164b1a291a22130321021a9a2b5b4a574656194a964b364a65465b291a2ba42) = box12864_10_gram4_run32 :=
  run_from_eq row12864Orientation.signs 32 5 0xb43243212130321042ba21b6ba7561b475a4b164b1a22130321021b6a2b5b4a574a5ba7561b475a46194b164b1a291a22130321021a9a2b5b4a574656194a964b364a65465b291a2ba42 box12864_10_gram4_run0_eq (box12864_10_gram4_run32_eq)

def box12864_10_gram4 : Tree 12 := .close 37 0xb43243212130321042ba21b6ba7561b475a4b164b1a22130321021b6a2b5b4a574a5ba7561b475a46194b164b1a291a22130321021a9a2b5b4a574656194a964b364a65465b291a2ba42
private theorem box12864_10_gram4_checked : box12864_10_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram4_run (by decide +kernel)

def box12864_10_gram2 : Tree 12 := .split 9 0x42baa2b5ba42b265426565b2b26565b2b265 4 6 (-159046776926075) box12864_10_gram3 box12864_10_gram4
private theorem box12864_10_gram2_checked : box12864_10_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram2_run box12864_10_gram2_left_eq box12864_10_gram2_right_eq box12864_10_gram3_checked box12864_10_gram4_checked

private def box12864_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram1_right.bind (run row12864Orientation.signs 16 0x321021a9326591a4a9645364a654645365435362324043b77465426565a45364))).map Grid.toRows)
private def box12864_10_gram5_run0 : Option (Grid 12) := box12864_10_gram5_run0Rows.map Grid.ofRows
private theorem box12864_10_gram5_run0_eq : (box12864_10_gram1_right.bind (run row12864Orientation.signs 16 0x321021a9326591a4a9645364a654645365435362324043b77465426565a45364)) = box12864_10_gram5_run0 := by decide +kernel

private theorem box12864_10_gram5_run : box12864_10_gram1_right.bind (run row12864Orientation.signs 16 0x321021a9326591a4a9645364a654645365435362324043b77465426565a45364) = box12864_10_gram5_run0 :=
  box12864_10_gram5_run0_eq

def box12864_10_gram5 : Tree 12 := .close 16 0x321021a9326591a4a9645364a654645365435362324043b77465426565a45364
private theorem box12864_10_gram5_checked : box12864_10_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram5_run (by decide +kernel)

def box12864_10_gram1 : Tree 12 := .split 1 0x63b4 5 6 (76044143755605) box12864_10_gram2 box12864_10_gram5
theorem box12864_10_gram1_checked : box12864_10_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram1_run box12864_10_gram1_left_eq box12864_10_gram1_right_eq box12864_10_gram2_checked box12864_10_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
