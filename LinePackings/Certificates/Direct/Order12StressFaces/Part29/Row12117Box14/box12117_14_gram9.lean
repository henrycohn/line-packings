module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.Bounds

/-! # Gram checks for row 12117 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12117_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram8_left.bind (run row12117Orientation.signs 32 0xa7b8b5a8a8b582b5b5a8a8b5b1322130b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b57285328587b3b18375b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_14_gram9_run0 : Option (Grid 12) := box12117_14_gram9_run0Rows.map Grid.ofRows
private theorem box12117_14_gram9_run0_eq : (box12117_14_gram8_left.bind (run row12117Orientation.signs 32 0xa7b8b5a8a8b582b5b5a8a8b5b1322130b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b57285328587b3b18375b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495)) = box12117_14_gram9_run0 := by decide +kernel

private def box12117_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram9_run0.bind (run row12117Orientation.signs 3 0xa7b8b5a8a8b5))).map Grid.toRows)
private def box12117_14_gram9_run32 : Option (Grid 12) := box12117_14_gram9_run32Rows.map Grid.ofRows
private theorem box12117_14_gram9_run32_eq : (box12117_14_gram9_run0.bind (run row12117Orientation.signs 3 0xa7b8b5a8a8b5)) = box12117_14_gram9_run32 := by decide +kernel

private theorem box12117_14_gram9_run : box12117_14_gram8_left.bind (run row12117Orientation.signs 35 0xa7b8b5a8a8b582b5b5a8a8b5b1322130b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b57285328587b3b18375b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495) = box12117_14_gram9_run32 :=
  run_from_eq row12117Orientation.signs 32 3 0xa7b8b5a8a8b582b5b5a8a8b5b1322130b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b57285328587b3b18375b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495 box12117_14_gram9_run0_eq (box12117_14_gram9_run32_eq)

private def box12117_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram9_run32 0 0 5 9 (-60537757710207) false).map Grid.toRows)
private def box12117_14_gram9_left : Option (Grid 12) := box12117_14_gram9_leftRows.map Grid.ofRows
private theorem box12117_14_gram9_left_eq : splitChild? row12117Orientation.signs box12117_14_gram9_run32 0 0 5 9 (-60537757710207) false = box12117_14_gram9_left := by decide +kernel

private def box12117_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram9_run32 0 0 5 9 (-60537757710207) true).map Grid.toRows)
private def box12117_14_gram9_right : Option (Grid 12) := box12117_14_gram9_rightRows.map Grid.ofRows
private theorem box12117_14_gram9_right_eq : splitChild? row12117Orientation.signs box12117_14_gram9_run32 0 0 5 9 (-60537757710207) true = box12117_14_gram9_right := by decide +kernel

private def box12117_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram9_left.bind (run row12117Orientation.signs 24 0x4263425343624352634242712130431063b742b542a54065605453b2b372503254ba65b974b9a2b8729692b5b4953285))).map Grid.toRows)
private def box12117_14_gram10_run0 : Option (Grid 12) := box12117_14_gram10_run0Rows.map Grid.ofRows
private theorem box12117_14_gram10_run0_eq : (box12117_14_gram9_left.bind (run row12117Orientation.signs 24 0x4263425343624352634242712130431063b742b542a54065605453b2b372503254ba65b974b9a2b8729692b5b4953285)) = box12117_14_gram10_run0 := by decide +kernel

private theorem box12117_14_gram10_run : box12117_14_gram9_left.bind (run row12117Orientation.signs 24 0x4263425343624352634242712130431063b742b542a54065605453b2b372503254ba65b974b9a2b8729692b5b4953285) = box12117_14_gram10_run0 :=
  box12117_14_gram10_run0_eq

def box12117_14_gram10 : Tree 12 := .close 24 0x4263425343624352634242712130431063b742b542a54065605453b2b372503254ba65b974b9a2b8729692b5b4953285
private theorem box12117_14_gram10_checked : box12117_14_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram10_run (by decide +kernel)

private def box12117_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram9_right.bind (run row12117Orientation.signs 17 0x917551949154754151977495917591a451b251322130a1877596a9b5a8b5a9853285))).map Grid.toRows)
private def box12117_14_gram11_run0 : Option (Grid 12) := box12117_14_gram11_run0Rows.map Grid.ofRows
private theorem box12117_14_gram11_run0_eq : (box12117_14_gram9_right.bind (run row12117Orientation.signs 17 0x917551949154754151977495917591a451b251322130a1877596a9b5a8b5a9853285)) = box12117_14_gram11_run0 := by decide +kernel

private theorem box12117_14_gram11_run : box12117_14_gram9_right.bind (run row12117Orientation.signs 17 0x917551949154754151977495917591a451b251322130a1877596a9b5a8b5a9853285) = box12117_14_gram11_run0 :=
  box12117_14_gram11_run0_eq

def box12117_14_gram11 : Tree 12 := .close 17 0x917551949154754151977495917591a451b251322130a1877596a9b5a8b5a9853285
private theorem box12117_14_gram11_checked : box12117_14_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram11_run (by decide +kernel)

def box12117_14_gram9 : Tree 12 := .split 35 0xa7b8b5a8a8b582b5b5a8a8b5b1322130b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b57285328587b3b18375b8b5a8b387a8b582b554ba87b995b853b8b5a8a8b5b8a5b495 5 9 (-60537757710207) box12117_14_gram10 box12117_14_gram11
theorem box12117_14_gram9_checked : box12117_14_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram9_run box12117_14_gram9_left_eq box12117_14_gram9_right_eq box12117_14_gram10_checked box12117_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
