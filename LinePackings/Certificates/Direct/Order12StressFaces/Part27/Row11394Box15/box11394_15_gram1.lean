module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.Bounds

/-! # Gram checks for row 11394 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11394_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram0_left.bind (run row11394Orientation.signs 4 0x425353b853b7b085))).map Grid.toRows)
private def box11394_15_gram1_run0 : Option (Grid 12) := box11394_15_gram1_run0Rows.map Grid.ofRows
private theorem box11394_15_gram1_run0_eq : (box11394_15_gram0_left.bind (run row11394Orientation.signs 4 0x425353b853b7b085)) = box11394_15_gram1_run0 := by decide +kernel

private theorem box11394_15_gram1_run : box11394_15_gram0_left.bind (run row11394Orientation.signs 4 0x425353b853b7b085) = box11394_15_gram1_run0 :=
  box11394_15_gram1_run0_eq

private def box11394_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram1_run0 0 0 5 10 (88079660491732) false).map Grid.toRows)
private def box11394_15_gram1_left : Option (Grid 12) := box11394_15_gram1_leftRows.map Grid.ofRows
private theorem box11394_15_gram1_left_eq : splitChild? row11394Orientation.signs box11394_15_gram1_run0 0 0 5 10 (88079660491732) false = box11394_15_gram1_left := by decide +kernel

private def box11394_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram1_run0 0 0 5 10 (88079660491732) true).map Grid.toRows)
private def box11394_15_gram1_right : Option (Grid 12) := box11394_15_gram1_rightRows.map Grid.ofRows
private theorem box11394_15_gram1_right_eq : splitChild? row11394Orientation.signs box11394_15_gram1_run0 0 0 5 10 (88079660491732) true = box11394_15_gram1_right := by decide +kernel

private def box11394_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram1_left.bind (run row11394Orientation.signs 32 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320a4b932414031b4802130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032412130))).map Grid.toRows)
private def box11394_15_gram2_run0 : Option (Grid 12) := box11394_15_gram2_run0Rows.map Grid.ofRows
private theorem box11394_15_gram2_run0_eq : (box11394_15_gram1_left.bind (run row11394Orientation.signs 32 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320a4b932414031b4802130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032412130)) = box11394_15_gram2_run0 := by decide +kernel

private def box11394_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram2_run0.bind (run row11394Orientation.signs 15 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320))).map Grid.toRows)
private def box11394_15_gram2_run32 : Option (Grid 12) := box11394_15_gram2_run32Rows.map Grid.ofRows
private theorem box11394_15_gram2_run32_eq : (box11394_15_gram2_run0.bind (run row11394Orientation.signs 15 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320)) = box11394_15_gram2_run32 := by decide +kernel

private theorem box11394_15_gram2_run : box11394_15_gram1_left.bind (run row11394Orientation.signs 47 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320a4b932414031b4802130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032412130) = box11394_15_gram2_run32 :=
  run_from_eq row11394Orientation.signs 32 15 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320a4b932414031b4802130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032412130 box11394_15_gram2_run0_eq (box11394_15_gram2_run32_eq)

private def box11394_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram2_run32 0 0 5 10 (58978016222667) false).map Grid.toRows)
private def box11394_15_gram2_left : Option (Grid 12) := box11394_15_gram2_leftRows.map Grid.ofRows
private theorem box11394_15_gram2_left_eq : splitChild? row11394Orientation.signs box11394_15_gram2_run32 0 0 5 10 (58978016222667) false = box11394_15_gram2_left := by decide +kernel

private def box11394_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram2_run32 0 0 5 10 (58978016222667) true).map Grid.toRows)
private def box11394_15_gram2_right : Option (Grid 12) := box11394_15_gram2_rightRows.map Grid.ofRows
private theorem box11394_15_gram2_right_eq : splitChild? row11394Orientation.signs box11394_15_gram2_run32 0 0 5 10 (58978016222667) true = box11394_15_gram2_right := by decide +kernel

private def box11394_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram2_left.bind (run row11394Orientation.signs 32 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5a0858143a04370327081324140314021b580b48081702140213043208710a4b9b4a950b8a0b587a5a385b084814370327081324140314021b580b48021304320))).map Grid.toRows)
private def box11394_15_gram3_run0 : Option (Grid 12) := box11394_15_gram3_run0Rows.map Grid.ofRows
private theorem box11394_15_gram3_run0_eq : (box11394_15_gram2_left.bind (run row11394Orientation.signs 32 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5a0858143a04370327081324140314021b580b48081702140213043208710a4b9b4a950b8a0b587a5a385b084814370327081324140314021b580b48021304320)) = box11394_15_gram3_run0 := by decide +kernel

private def box11394_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram3_run0.bind (run row11394Orientation.signs 27 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5))).map Grid.toRows)
private def box11394_15_gram3_run32 : Option (Grid 12) := box11394_15_gram3_run32Rows.map Grid.ofRows
private theorem box11394_15_gram3_run32_eq : (box11394_15_gram3_run0.bind (run row11394Orientation.signs 27 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5)) = box11394_15_gram3_run32 := by decide +kernel

private theorem box11394_15_gram3_run : box11394_15_gram2_left.bind (run row11394Orientation.signs 59 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5a0858143a04370327081324140314021b580b48081702140213043208710a4b9b4a950b8a0b587a5a385b084814370327081324140314021b580b48021304320) = box11394_15_gram3_run32 :=
  run_from_eq row11394Orientation.signs 32 27 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5a0858143a04370327081324140314021b580b48081702140213043208710a4b9b4a950b8a0b587a5a385b084814370327081324140314021b580b48021304320 box11394_15_gram3_run0_eq (box11394_15_gram3_run32_eq)

def box11394_15_gram3 : Tree 12 := .close 59 0xa540a4b940a5a085b47550a4a054a043a3724031402174a0214021304320a4b9b4a950b87285b475b084827374a08710a4b9b4a982b5a0858143a04370327081324140314021b580b48081702140213043208710a4b9b4a950b8a0b587a5a385b084814370327081324140314021b580b48021304320
private theorem box11394_15_gram3_checked : box11394_15_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram3_run (by decide +kernel)

private def box11394_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram2_right.bind (run row11394Orientation.signs 14 0xba94a452b43232414320421042baa4b9a2b6b2a6a2b5b4a5b375b580))).map Grid.toRows)
private def box11394_15_gram4_run0 : Option (Grid 12) := box11394_15_gram4_run0Rows.map Grid.ofRows
private theorem box11394_15_gram4_run0_eq : (box11394_15_gram2_right.bind (run row11394Orientation.signs 14 0xba94a452b43232414320421042baa4b9a2b6b2a6a2b5b4a5b375b580)) = box11394_15_gram4_run0 := by decide +kernel

private theorem box11394_15_gram4_run : box11394_15_gram2_right.bind (run row11394Orientation.signs 14 0xba94a452b43232414320421042baa4b9a2b6b2a6a2b5b4a5b375b580) = box11394_15_gram4_run0 :=
  box11394_15_gram4_run0_eq

def box11394_15_gram4 : Tree 12 := .close 14 0xba94a452b43232414320421042baa4b9a2b6b2a6a2b5b4a5b375b580
private theorem box11394_15_gram4_checked : box11394_15_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram4_run (by decide +kernel)

def box11394_15_gram2 : Tree 12 := .split 47 0xa4b9b4a9b08432414031b48021304320a4b9b4a932414031b48021304320a4b932414031b4802130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032412130 5 10 (58978016222667) box11394_15_gram3 box11394_15_gram4
private theorem box11394_15_gram2_checked : box11394_15_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram2_run box11394_15_gram2_left_eq box11394_15_gram2_right_eq box11394_15_gram3_checked box11394_15_gram4_checked

private def box11394_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5))).map Grid.toRows)
private def box11394_15_gram5_run0 : Option (Grid 12) := box11394_15_gram5_run0Rows.map Grid.ofRows
private theorem box11394_15_gram5_run0_eq : (box11394_15_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5)) = box11394_15_gram5_run0 := by decide +kernel

private theorem box11394_15_gram5_run : box11394_15_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5) = box11394_15_gram5_run0 :=
  box11394_15_gram5_run0_eq

def box11394_15_gram5 : Tree 12 := .close 3 0xa2b6b2a6a2b5
private theorem box11394_15_gram5_checked : box11394_15_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram5_run (by decide +kernel)

def box11394_15_gram1 : Tree 12 := .split 4 0x425353b853b7b085 5 10 (88079660491732) box11394_15_gram2 box11394_15_gram5
theorem box11394_15_gram1_checked : box11394_15_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram1_run box11394_15_gram1_left_eq box11394_15_gram1_right_eq box11394_15_gram2_checked box11394_15_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
