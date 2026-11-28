module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram0_left.bind (run row27785Orientation.signs 3 0x61b74287b184))).map Grid.toRows)
private def box27785_14_gram1_run0 : Option (Grid 12) := box27785_14_gram1_run0Rows.map Grid.ofRows
private theorem box27785_14_gram1_run0_eq : (box27785_14_gram0_left.bind (run row27785Orientation.signs 3 0x61b74287b184)) = box27785_14_gram1_run0 := by decide +kernel

private theorem box27785_14_gram1_run : box27785_14_gram0_left.bind (run row27785Orientation.signs 3 0x61b74287b184) = box27785_14_gram1_run0 :=
  box27785_14_gram1_run0_eq

private def box27785_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram1_run0 0 0 3 4 (93079763092964) false).map Grid.toRows)
private def box27785_14_gram1_left : Option (Grid 12) := box27785_14_gram1_leftRows.map Grid.ofRows
private theorem box27785_14_gram1_left_eq : splitChild? row27785Orientation.signs box27785_14_gram1_run0 0 0 3 4 (93079763092964) false = box27785_14_gram1_left := by decide +kernel

private def box27785_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram1_run0 0 0 3 4 (93079763092964) true).map Grid.toRows)
private def box27785_14_gram1_right : Option (Grid 12) := box27785_14_gram1_rightRows.map Grid.ofRows
private theorem box27785_14_gram1_right_eq : splitChild? row27785Orientation.signs box27785_14_gram1_run0 0 0 3 4 (93079763092964) true = box27785_14_gram1_right := by decide +kernel

private def box27785_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram1_left.bind (run row27785Orientation.signs 11 0x95414390b19340314390b38454a39143904354314031))).map Grid.toRows)
private def box27785_14_gram2_run0 : Option (Grid 12) := box27785_14_gram2_run0Rows.map Grid.ofRows
private theorem box27785_14_gram2_run0_eq : (box27785_14_gram1_left.bind (run row27785Orientation.signs 11 0x95414390b19340314390b38454a39143904354314031)) = box27785_14_gram2_run0 := by decide +kernel

private theorem box27785_14_gram2_run : box27785_14_gram1_left.bind (run row27785Orientation.signs 11 0x95414390b19340314390b38454a39143904354314031) = box27785_14_gram2_run0 :=
  box27785_14_gram2_run0_eq

private def box27785_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram2_run0 0 0 4 8 (-129675692752383) false).map Grid.toRows)
private def box27785_14_gram2_left : Option (Grid 12) := box27785_14_gram2_leftRows.map Grid.ofRows
private theorem box27785_14_gram2_left_eq : splitChild? row27785Orientation.signs box27785_14_gram2_run0 0 0 4 8 (-129675692752383) false = box27785_14_gram2_left := by decide +kernel

private def box27785_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram2_run0 0 0 4 8 (-129675692752383) true).map Grid.toRows)
private def box27785_14_gram2_right : Option (Grid 12) := box27785_14_gram2_rightRows.map Grid.ofRows
private theorem box27785_14_gram2_right_eq : splitChild? row27785Orientation.signs box27785_14_gram2_run0 0 0 4 8 (-129675692752383) true = box27785_14_gram2_right := by decide +kernel

private def box27785_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram2_left.bind (run row27785Orientation.signs 4 0xb931b384b1849184))).map Grid.toRows)
private def box27785_14_gram3_run0 : Option (Grid 12) := box27785_14_gram3_run0Rows.map Grid.ofRows
private theorem box27785_14_gram3_run0_eq : (box27785_14_gram2_left.bind (run row27785Orientation.signs 4 0xb931b384b1849184)) = box27785_14_gram3_run0 := by decide +kernel

private theorem box27785_14_gram3_run : box27785_14_gram2_left.bind (run row27785Orientation.signs 4 0xb931b384b1849184) = box27785_14_gram3_run0 :=
  box27785_14_gram3_run0_eq

def box27785_14_gram3 : Tree 12 := .close 4 0xb931b384b1849184
private theorem box27785_14_gram3_checked : box27785_14_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram3_run (by decide +kernel)

private def box27785_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram2_right.bind (run row27785Orientation.signs 3 0xa784a184b481))).map Grid.toRows)
private def box27785_14_gram4_run0 : Option (Grid 12) := box27785_14_gram4_run0Rows.map Grid.ofRows
private theorem box27785_14_gram4_run0_eq : (box27785_14_gram2_right.bind (run row27785Orientation.signs 3 0xa784a184b481)) = box27785_14_gram4_run0 := by decide +kernel

private theorem box27785_14_gram4_run : box27785_14_gram2_right.bind (run row27785Orientation.signs 3 0xa784a184b481) = box27785_14_gram4_run0 :=
  box27785_14_gram4_run0_eq

private def box27785_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram4_run0 0 0 3 4 (74005709382126) false).map Grid.toRows)
private def box27785_14_gram4_left : Option (Grid 12) := box27785_14_gram4_leftRows.map Grid.ofRows
private theorem box27785_14_gram4_left_eq : splitChild? row27785Orientation.signs box27785_14_gram4_run0 0 0 3 4 (74005709382126) false = box27785_14_gram4_left := by decide +kernel

private def box27785_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram4_run0 0 0 3 4 (74005709382126) true).map Grid.toRows)
private def box27785_14_gram4_right : Option (Grid 12) := box27785_14_gram4_rightRows.map Grid.ofRows
private theorem box27785_14_gram4_right_eq : splitChild? row27785Orientation.signs box27785_14_gram4_run0 0 0 3 4 (74005709382126) true = box27785_14_gram4_right := by decide +kernel

private def box27785_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram4_left.bind (run row27785Orientation.signs 26 0x72517521215052b671a4b5935273a1435043735195415341b2403240431075a4b084a15454a38093409398439143b04354314031))).map Grid.toRows)
private def box27785_14_gram5_run0 : Option (Grid 12) := box27785_14_gram5_run0Rows.map Grid.ofRows
private theorem box27785_14_gram5_run0_eq : (box27785_14_gram4_left.bind (run row27785Orientation.signs 26 0x72517521215052b671a4b5935273a1435043735195415341b2403240431075a4b084a15454a38093409398439143b04354314031)) = box27785_14_gram5_run0 := by decide +kernel

private theorem box27785_14_gram5_run : box27785_14_gram4_left.bind (run row27785Orientation.signs 26 0x72517521215052b671a4b5935273a1435043735195415341b2403240431075a4b084a15454a38093409398439143b04354314031) = box27785_14_gram5_run0 :=
  box27785_14_gram5_run0_eq

def box27785_14_gram5 : Tree 12 := .close 26 0x72517521215052b671a4b5935273a1435043735195415341b2403240431075a4b084a15454a38093409398439143b04354314031
private theorem box27785_14_gram5_checked : box27785_14_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram5_run (by decide +kernel)

private def box27785_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a842b7ba74a143b04376b27581b490ba40b240a3b8a1b8b7a842b7a084b043b490ba402130b193b043a043b4903240a09580b4b384b084b0439043804350434031))).map Grid.toRows)
private def box27785_14_gram6_run0 : Option (Grid 12) := box27785_14_gram6_run0Rows.map Grid.ofRows
private theorem box27785_14_gram6_run0_eq : (box27785_14_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a842b7ba74a143b04376b27581b490ba40b240a3b8a1b8b7a842b7a084b043b490ba402130b193b043a043b4903240a09580b4b384b084b0439043804350434031)) = box27785_14_gram6_run0 := by decide +kernel

private def box27785_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a8))).map Grid.toRows)
private def box27785_14_gram6_run32 : Option (Grid 12) := box27785_14_gram6_run32Rows.map Grid.ofRows
private theorem box27785_14_gram6_run32_eq : (box27785_14_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a8)) = box27785_14_gram6_run32 := by decide +kernel

private def box27785_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_run32.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4))).map Grid.toRows)
private def box27785_14_gram6_run64 : Option (Grid 12) := box27785_14_gram6_run64Rows.map Grid.ofRows
private theorem box27785_14_gram6_run64_eq : (box27785_14_gram6_run32.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4)) = box27785_14_gram6_run64 := by decide +kernel

private def box27785_14_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_run64.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341))).map Grid.toRows)
private def box27785_14_gram6_run96 : Option (Grid 12) := box27785_14_gram6_run96Rows.map Grid.ofRows
private theorem box27785_14_gram6_run96_eq : (box27785_14_gram6_run64.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341)) = box27785_14_gram6_run96 := by decide +kernel

private def box27785_14_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_run96.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6))).map Grid.toRows)
private def box27785_14_gram6_run128 : Option (Grid 12) := box27785_14_gram6_run128Rows.map Grid.ofRows
private theorem box27785_14_gram6_run128_eq : (box27785_14_gram6_run96.bind (run row27785Orientation.signs 32 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6)) = box27785_14_gram6_run128 := by decide +kernel

private def box27785_14_gram6_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_run128.bind (run row27785Orientation.signs 18 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341))).map Grid.toRows)
private def box27785_14_gram6_run160 : Option (Grid 12) := box27785_14_gram6_run160Rows.map Grid.ofRows
private theorem box27785_14_gram6_run160_eq : (box27785_14_gram6_run128.bind (run row27785Orientation.signs 18 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341)) = box27785_14_gram6_run160 := by decide +kernel

private theorem box27785_14_gram6_run : box27785_14_gram4_right.bind (run row27785Orientation.signs 178 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a842b7ba74a143b04376b27581b490ba40b240a3b8a1b8b7a842b7a084b043b490ba402130b193b043a043b4903240a09580b4b384b084b0439043804350434031) = box27785_14_gram6_run160 :=
  run_from_eq row27785Orientation.signs 32 146 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a842b7ba74a143b04376b27581b490ba40b240a3b8a1b8b7a842b7a084b043b490ba402130b193b043a043b4903240a09580b4b384b084b0439043804350434031 box27785_14_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 114 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a8 box27785_14_gram6_run32_eq (run_from_eq row27785Orientation.signs 32 82 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4 box27785_14_gram6_run64_eq (run_from_eq row27785Orientation.signs 32 50 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341 box27785_14_gram6_run96_eq (run_from_eq row27785Orientation.signs 32 18 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6 box27785_14_gram6_run128_eq (box27785_14_gram6_run160_eq)))))

private def box27785_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram6_run160 0 0 4 8 (-119540203311740) false).map Grid.toRows)
private def box27785_14_gram6_left : Option (Grid 12) := box27785_14_gram6_leftRows.map Grid.ofRows
private theorem box27785_14_gram6_left_eq : splitChild? row27785Orientation.signs box27785_14_gram6_run160 0 0 4 8 (-119540203311740) false = box27785_14_gram6_left := by decide +kernel

private def box27785_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram6_run160 0 0 4 8 (-119540203311740) true).map Grid.toRows)
private def box27785_14_gram6_right : Option (Grid 12) := box27785_14_gram6_rightRows.map Grid.ofRows
private theorem box27785_14_gram6_right_eq : splitChild? row27785Orientation.signs box27785_14_gram6_run160 0 0 4 8 (-119540203311740) true = box27785_14_gram6_right := by decide +kernel

private def box27785_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_14_gram7_run0 : Option (Grid 12) := box27785_14_gram7_run0Rows.map Grid.ofRows
private theorem box27785_14_gram7_run0_eq : (box27785_14_gram6_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_14_gram7_run0 := by decide +kernel

private theorem box27785_14_gram7_run : box27785_14_gram6_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_14_gram7_run0 :=
  box27785_14_gram7_run0_eq

def box27785_14_gram7 : Tree 12 := .close 1 0xb384
private theorem box27785_14_gram7_checked : box27785_14_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram7_run (by decide +kernel)

private def box27785_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram6_right.bind (run row27785Orientation.signs 32 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072753276b164b1648152717351762121b0b2403240a3b8b7a842b752b6617581b475a471a470a4a784a184ba7454a3a143753273515341762121b0ba40b2403240))).map Grid.toRows)
private def box27785_14_gram8_run0 : Option (Grid 12) := box27785_14_gram8_run0Rows.map Grid.ofRows
private theorem box27785_14_gram8_run0_eq : (box27785_14_gram6_right.bind (run row27785Orientation.signs 32 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072753276b164b1648152717351762121b0b2403240a3b8b7a842b752b6617581b475a471a470a4a784a184ba7454a3a143753273515341762121b0ba40b2403240)) = box27785_14_gram8_run0 := by decide +kernel

private def box27785_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram8_run0.bind (run row27785Orientation.signs 18 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072))).map Grid.toRows)
private def box27785_14_gram8_run32 : Option (Grid 12) := box27785_14_gram8_run32Rows.map Grid.ofRows
private theorem box27785_14_gram8_run32_eq : (box27785_14_gram8_run0.bind (run row27785Orientation.signs 18 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072)) = box27785_14_gram8_run32 := by decide +kernel

private theorem box27785_14_gram8_run : box27785_14_gram6_right.bind (run row27785Orientation.signs 50 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072753276b164b1648152717351762121b0b2403240a3b8b7a842b752b6617581b475a471a470a4a784a184ba7454a3a143753273515341762121b0ba40b2403240) = box27785_14_gram8_run32 :=
  run_from_eq row27785Orientation.signs 32 18 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072753276b164b1648152717351762121b0b2403240a3b8b7a842b752b6617581b475a471a470a4a784a184ba7454a3a143753273515341762121b0ba40b2403240 box27785_14_gram8_run0_eq (box27785_14_gram8_run32_eq)

def box27785_14_gram8 : Tree 12 := .close 50 0x10a550a4a07454a3a143706276b1a051a3b8b7a8617560b475a471a4ba7454a3a1436072753276b164b1648152717351762121b0b2403240a3b8b7a842b752b6617581b475a471a470a4a784a184ba7454a3a143753273515341762121b0ba40b2403240
private theorem box27785_14_gram8_checked : box27785_14_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram8_run (by decide +kernel)

def box27785_14_gram6 : Tree 12 := .split 178 0xa3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b240a3b8b7a842b752b6b2766175ba7454a35273a14375327351a0515341762121b0ba40b2403240a3b8b7a842b752b6b276617573b475a471a4ba7454a35273a143a04375327351a0515341762121b0b490ba40b2403240a3b8b7a871a4ba7454a35273a143b043a043b490ba40a3b8b7a8a0515341ba4042b752b6b276617573b475a473a471a4ba7454a3a143b043a043a051b541b490b240a3b8b7a842b7ba74a143b04376b27581b490ba40b240a3b8a1b8b7a842b7a084b043b490ba402130b193b043a043b4903240a09580b4b384b084b0439043804350434031 4 8 (-119540203311740) box27785_14_gram7 box27785_14_gram8
private theorem box27785_14_gram6_checked : box27785_14_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram6_run box27785_14_gram6_left_eq box27785_14_gram6_right_eq box27785_14_gram7_checked box27785_14_gram8_checked

def box27785_14_gram4 : Tree 12 := .split 3 0xa784a184b481 3 4 (74005709382126) box27785_14_gram5 box27785_14_gram6
private theorem box27785_14_gram4_checked : box27785_14_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram4_run box27785_14_gram4_left_eq box27785_14_gram4_right_eq box27785_14_gram5_checked box27785_14_gram6_checked

def box27785_14_gram2 : Tree 12 := .split 11 0x95414390b19340314390b38454a39143904354314031 4 8 (-129675692752383) box27785_14_gram3 box27785_14_gram4
private theorem box27785_14_gram2_checked : box27785_14_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram2_run box27785_14_gram2_left_eq box27785_14_gram2_right_eq box27785_14_gram3_checked box27785_14_gram4_checked

private def box27785_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram1_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_14_gram9_run0 : Option (Grid 12) := box27785_14_gram9_run0Rows.map Grid.ofRows
private theorem box27785_14_gram9_run0_eq : (box27785_14_gram1_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_14_gram9_run0 := by decide +kernel

private theorem box27785_14_gram9_run : box27785_14_gram1_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_14_gram9_run0 :=
  box27785_14_gram9_run0_eq

def box27785_14_gram9 : Tree 12 := .close 1 0x8043
private theorem box27785_14_gram9_checked : box27785_14_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram9_run (by decide +kernel)

def box27785_14_gram1 : Tree 12 := .split 3 0x61b74287b184 3 4 (93079763092964) box27785_14_gram2 box27785_14_gram9
theorem box27785_14_gram1_checked : box27785_14_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram1_run box27785_14_gram1_left_eq box27785_14_gram1_right_eq box27785_14_gram2_checked box27785_14_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
