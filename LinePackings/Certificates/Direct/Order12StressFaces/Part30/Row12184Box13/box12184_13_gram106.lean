module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram82_right.bind (run row12184Orientation.signs 32 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a2507130652070bab6a7b0a7b0a570a5a675a075b1a250a2a0526052b13240a1a8b0a6b0b2a032a021a0b360a250a1306520b0a7b0a570a5a0755062a05263706075))).map Grid.toRows)
private def box12184_13_gram106_run0 : Option (Grid 12) := box12184_13_gram106_run0Rows.map Grid.ofRows
private theorem box12184_13_gram106_run0_eq : (box12184_13_gram82_right.bind (run row12184Orientation.signs 32 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a2507130652070bab6a7b0a7b0a570a5a675a075b1a250a2a0526052b13240a1a8b0a6b0b2a032a021a0b360a250a1306520b0a7b0a570a5a0755062a05263706075)) = box12184_13_gram106_run0 := by decide +kernel

private def box12184_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram106_run0.bind (run row12184Orientation.signs 20 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a250))).map Grid.toRows)
private def box12184_13_gram106_run32 : Option (Grid 12) := box12184_13_gram106_run32Rows.map Grid.ofRows
private theorem box12184_13_gram106_run32_eq : (box12184_13_gram106_run0.bind (run row12184Orientation.signs 20 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a250)) = box12184_13_gram106_run32 := by decide +kernel

private theorem box12184_13_gram106_run : box12184_13_gram82_right.bind (run row12184Orientation.signs 52 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a2507130652070bab6a7b0a7b0a570a5a675a075b1a250a2a0526052b13240a1a8b0a6b0b2a032a021a0b360a250a1306520b0a7b0a570a5a0755062a05263706075) = box12184_13_gram106_run32 :=
  run_from_eq row12184Orientation.signs 32 20 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a2507130652070bab6a7b0a7b0a570a5a675a075b1a250a2a0526052b13240a1a8b0a6b0b2a032a021a0b360a250a1306520b0a7b0a570a5a0755062a05263706075 box12184_13_gram106_run0_eq (box12184_13_gram106_run32_eq)

def box12184_13_gram106 : Tree 12 := .close 52 0x409890b6b986b0a5a07590b4869480a350a2a052605264b140b186b061b0b4a084a0a370b170a2507130652070bab6a7b0a7b0a570a5a675a075b1a250a2a0526052b13240a1a8b0a6b0b2a032a021a0b360a250a1306520b0a7b0a570a5a0755062a05263706075
theorem box12184_13_gram106_checked : box12184_13_gram106.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram106_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
