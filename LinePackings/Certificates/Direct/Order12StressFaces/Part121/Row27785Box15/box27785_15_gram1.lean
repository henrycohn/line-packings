module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram0_left.bind (run row27785Orientation.signs 5 0x321061b721b74287b184))).map Grid.toRows)
private def box27785_15_gram1_run0 : Option (Grid 12) := box27785_15_gram1_run0Rows.map Grid.ofRows
private theorem box27785_15_gram1_run0_eq : (box27785_15_gram0_left.bind (run row27785Orientation.signs 5 0x321061b721b74287b184)) = box27785_15_gram1_run0 := by decide +kernel

private theorem box27785_15_gram1_run : box27785_15_gram0_left.bind (run row27785Orientation.signs 5 0x321061b721b74287b184) = box27785_15_gram1_run0 :=
  box27785_15_gram1_run0_eq

private def box27785_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram1_run0 0 0 3 4 (91542549900005) false).map Grid.toRows)
private def box27785_15_gram1_left : Option (Grid 12) := box27785_15_gram1_leftRows.map Grid.ofRows
private theorem box27785_15_gram1_left_eq : splitChild? row27785Orientation.signs box27785_15_gram1_run0 0 0 3 4 (91542549900005) false = box27785_15_gram1_left := by decide +kernel

private def box27785_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram1_run0 0 0 3 4 (91542549900005) true).map Grid.toRows)
private def box27785_15_gram1_right : Option (Grid 12) := box27785_15_gram1_rightRows.map Grid.ofRows
private theorem box27785_15_gram1_right_eq : splitChild? row27785Orientation.signs box27785_15_gram1_run0 0 0 3 4 (91542549900005) true = box27785_15_gram1_right := by decide +kernel

private def box27785_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram1_left.bind (run row27785Orientation.signs 11 0xa095b19350439541b384439054a39143904354314031))).map Grid.toRows)
private def box27785_15_gram2_run0 : Option (Grid 12) := box27785_15_gram2_run0Rows.map Grid.ofRows
private theorem box27785_15_gram2_run0_eq : (box27785_15_gram1_left.bind (run row27785Orientation.signs 11 0xa095b19350439541b384439054a39143904354314031)) = box27785_15_gram2_run0 := by decide +kernel

private theorem box27785_15_gram2_run : box27785_15_gram1_left.bind (run row27785Orientation.signs 11 0xa095b19350439541b384439054a39143904354314031) = box27785_15_gram2_run0 :=
  box27785_15_gram2_run0_eq

private def box27785_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram2_run0 0 0 4 8 (-127989149742817) false).map Grid.toRows)
private def box27785_15_gram2_left : Option (Grid 12) := box27785_15_gram2_leftRows.map Grid.ofRows
private theorem box27785_15_gram2_left_eq : splitChild? row27785Orientation.signs box27785_15_gram2_run0 0 0 4 8 (-127989149742817) false = box27785_15_gram2_left := by decide +kernel

private def box27785_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram2_run0 0 0 4 8 (-127989149742817) true).map Grid.toRows)
private def box27785_15_gram2_right : Option (Grid 12) := box27785_15_gram2_rightRows.map Grid.ofRows
private theorem box27785_15_gram2_right_eq : splitChild? row27785Orientation.signs box27785_15_gram2_run0 0 0 4 8 (-127989149742817) true = box27785_15_gram2_right := by decide +kernel

private def box27785_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram2_left.bind (run row27785Orientation.signs 3 0xb931b384b184))).map Grid.toRows)
private def box27785_15_gram3_run0 : Option (Grid 12) := box27785_15_gram3_run0Rows.map Grid.ofRows
private theorem box27785_15_gram3_run0_eq : (box27785_15_gram2_left.bind (run row27785Orientation.signs 3 0xb931b384b184)) = box27785_15_gram3_run0 := by decide +kernel

private theorem box27785_15_gram3_run : box27785_15_gram2_left.bind (run row27785Orientation.signs 3 0xb931b384b184) = box27785_15_gram3_run0 :=
  box27785_15_gram3_run0_eq

def box27785_15_gram3 : Tree 12 := .close 3 0xb931b384b184
private theorem box27785_15_gram3_checked : box27785_15_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram3_run (by decide +kernel)

private def box27785_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram2_right.bind (run row27785Orientation.signs 4 0x75a4a784a184b481))).map Grid.toRows)
private def box27785_15_gram4_run0 : Option (Grid 12) := box27785_15_gram4_run0Rows.map Grid.ofRows
private theorem box27785_15_gram4_run0_eq : (box27785_15_gram2_right.bind (run row27785Orientation.signs 4 0x75a4a784a184b481)) = box27785_15_gram4_run0 := by decide +kernel

private theorem box27785_15_gram4_run : box27785_15_gram2_right.bind (run row27785Orientation.signs 4 0x75a4a784a184b481) = box27785_15_gram4_run0 :=
  box27785_15_gram4_run0_eq

private def box27785_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram4_run0 0 0 3 4 (74178988396671) false).map Grid.toRows)
private def box27785_15_gram4_left : Option (Grid 12) := box27785_15_gram4_leftRows.map Grid.ofRows
private theorem box27785_15_gram4_left_eq : splitChild? row27785Orientation.signs box27785_15_gram4_run0 0 0 3 4 (74178988396671) false = box27785_15_gram4_left := by decide +kernel

private def box27785_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram4_run0 0 0 3 4 (74178988396671) true).map Grid.toRows)
private def box27785_15_gram4_right : Option (Grid 12) := box27785_15_gram4_rightRows.map Grid.ofRows
private theorem box27785_15_gram4_right_eq : splitChild? row27785Orientation.signs box27785_15_gram4_run0 0 0 3 4 (74178988396671) true = box27785_15_gram4_right := by decide +kernel

private def box27785_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram4_left.bind (run row27785Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27785_15_gram5_run0 : Option (Grid 12) := box27785_15_gram5_run0Rows.map Grid.ofRows
private theorem box27785_15_gram5_run0_eq : (box27785_15_gram4_left.bind (run row27785Orientation.signs 2 0x43104093)) = box27785_15_gram5_run0 := by decide +kernel

private theorem box27785_15_gram5_run : box27785_15_gram4_left.bind (run row27785Orientation.signs 2 0x43104093) = box27785_15_gram5_run0 :=
  box27785_15_gram5_run0_eq

def box27785_15_gram5 : Tree 12 := .close 2 0x43104093
private theorem box27785_15_gram5_checked : box27785_15_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram5_run (by decide +kernel)

private def box27785_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram4_right.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b04376b2b541b490ba40b2403240a3b8a1b8b7a842b7b27673b480b4a084b193b04376b2b49021808270ba40b24080b473a470a4b384b084b043a043904380434031))).map Grid.toRows)
private def box27785_15_gram6_run0 : Option (Grid 12) := box27785_15_gram6_run0Rows.map Grid.ofRows
private theorem box27785_15_gram6_run0_eq : (box27785_15_gram4_right.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b04376b2b541b490ba40b2403240a3b8a1b8b7a842b7b27673b480b4a084b193b04376b2b49021808270ba40b24080b473a470a4b384b084b043a043904380434031)) = box27785_15_gram6_run0 := by decide +kernel

private def box27785_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram6_run0.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b043))).map Grid.toRows)
private def box27785_15_gram6_run32 : Option (Grid 12) := box27785_15_gram6_run32Rows.map Grid.ofRows
private theorem box27785_15_gram6_run32_eq : (box27785_15_gram6_run0.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b043)) = box27785_15_gram6_run32 := by decide +kernel

private def box27785_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram6_run32.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b2766175))).map Grid.toRows)
private def box27785_15_gram6_run64 : Option (Grid 12) := box27785_15_gram6_run64Rows.map Grid.ofRows
private theorem box27785_15_gram6_run64_eq : (box27785_15_gram6_run32.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b2766175)) = box27785_15_gram6_run64 := by decide +kernel

private def box27785_15_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram6_run64.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40))).map Grid.toRows)
private def box27785_15_gram6_run96 : Option (Grid 12) := box27785_15_gram6_run96Rows.map Grid.ofRows
private theorem box27785_15_gram6_run96_eq : (box27785_15_gram6_run64.bind (run row27785Orientation.signs 32 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40)) = box27785_15_gram6_run96 := by decide +kernel

private def box27785_15_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram6_run96.bind (run row27785Orientation.signs 12 0x706276b0b0646072706276b164b1b7a864b7617560b475a4))).map Grid.toRows)
private def box27785_15_gram6_run128 : Option (Grid 12) := box27785_15_gram6_run128Rows.map Grid.ofRows
private theorem box27785_15_gram6_run128_eq : (box27785_15_gram6_run96.bind (run row27785Orientation.signs 12 0x706276b0b0646072706276b164b1b7a864b7617560b475a4)) = box27785_15_gram6_run128 := by decide +kernel

private theorem box27785_15_gram6_run : box27785_15_gram4_right.bind (run row27785Orientation.signs 140 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b04376b2b541b490ba40b2403240a3b8a1b8b7a842b7b27673b480b4a084b193b04376b2b49021808270ba40b24080b473a470a4b384b084b043a043904380434031) = box27785_15_gram6_run128 :=
  run_from_eq row27785Orientation.signs 32 108 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b04376b2b541b490ba40b2403240a3b8a1b8b7a842b7b27673b480b4a084b193b04376b2b49021808270ba40b24080b473a470a4b384b084b043a043904380434031 box27785_15_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 76 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b043 box27785_15_gram6_run32_eq (run_from_eq row27785Orientation.signs 32 44 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b2766175 box27785_15_gram6_run64_eq (run_from_eq row27785Orientation.signs 32 12 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40 box27785_15_gram6_run96_eq (box27785_15_gram6_run128_eq))))

def box27785_15_gram6 : Tree 12 := .close 140 0x706276b0b0646072706276b164b1b7a864b7617560b475a471a470a454a3a14360727532762121b0ba403240a3b8b7a852b6617575a471a4ba7454a35273a143a043753264b16481b2617351a0515341762121b0b490ba40b240a3b8b7a842b752b6b276617573b481b475a471a4ba7454a35273a143a04375327351a0515341762121b0ba40b2403240a3b8b7a864b742b752b6b276617575a471a4ba7454a35273a143b043a0437532762121b0b490ba40b2403240a3b8b7a842b752b6b276617575b473b475a473a471a4a084ba7454a35273a143b04376b2b541b490ba40b2403240a3b8a1b8b7a842b7b27673b480b4a084b193b04376b2b49021808270ba40b24080b473a470a4b384b084b043a043904380434031
private theorem box27785_15_gram6_checked : box27785_15_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram6_run (by decide +kernel)

def box27785_15_gram4 : Tree 12 := .split 4 0x75a4a784a184b481 3 4 (74178988396671) box27785_15_gram5 box27785_15_gram6
private theorem box27785_15_gram4_checked : box27785_15_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram4_run box27785_15_gram4_left_eq box27785_15_gram4_right_eq box27785_15_gram5_checked box27785_15_gram6_checked

def box27785_15_gram2 : Tree 12 := .split 11 0xa095b19350439541b384439054a39143904354314031 4 8 (-127989149742817) box27785_15_gram3 box27785_15_gram4
private theorem box27785_15_gram2_checked : box27785_15_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram2_run box27785_15_gram2_left_eq box27785_15_gram2_right_eq box27785_15_gram3_checked box27785_15_gram4_checked

private def box27785_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram1_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_15_gram7_run0 : Option (Grid 12) := box27785_15_gram7_run0Rows.map Grid.ofRows
private theorem box27785_15_gram7_run0_eq : (box27785_15_gram1_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_15_gram7_run0 := by decide +kernel

private theorem box27785_15_gram7_run : box27785_15_gram1_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_15_gram7_run0 :=
  box27785_15_gram7_run0_eq

def box27785_15_gram7 : Tree 12 := .close 1 0xb384
private theorem box27785_15_gram7_checked : box27785_15_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram7_run (by decide +kernel)

def box27785_15_gram1 : Tree 12 := .split 5 0x321061b721b74287b184 3 4 (91542549900005) box27785_15_gram2 box27785_15_gram7
theorem box27785_15_gram1_checked : box27785_15_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram1_run box27785_15_gram1_left_eq box27785_15_gram1_right_eq box27785_15_gram2_checked box27785_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
