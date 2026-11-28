module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11387_6_start : Option (Grid 12) := box11387_6_startRows.map Grid.ofRows
private theorem box11387_6_start_eq : (some (angleStart row11387Pattern row11387Cuts (206004498580110, 206373934487043))) = box11387_6_start := by decide +kernel

private def box11387_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_start.bind (run row11387Orientation.signs 10 0x213032767632438164a83276a184a76276323270))).map Grid.toRows)
private def box11387_6_gram0_run0 : Option (Grid 12) := box11387_6_gram0_run0Rows.map Grid.ofRows
private theorem box11387_6_gram0_run0_eq : (box11387_6_start.bind (run row11387Orientation.signs 10 0x213032767632438164a83276a184a76276323270)) = box11387_6_gram0_run0 := by decide +kernel

private theorem box11387_6_gram0_run : box11387_6_start.bind (run row11387Orientation.signs 10 0x213032767632438164a83276a184a76276323270) = box11387_6_gram0_run0 :=
  box11387_6_gram0_run0_eq

private def box11387_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram0_run0 0 0 0 5 (110838721324668) false).map Grid.toRows)
private def box11387_6_gram0_left : Option (Grid 12) := box11387_6_gram0_leftRows.map Grid.ofRows
private theorem box11387_6_gram0_left_eq : splitChild? row11387Orientation.signs box11387_6_gram0_run0 0 0 0 5 (110838721324668) false = box11387_6_gram0_left := by decide +kernel

private def box11387_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram0_run0 0 0 0 5 (110838721324668) true).map Grid.toRows)
private def box11387_6_gram0_right : Option (Grid 12) := box11387_6_gram0_rightRows.map Grid.ofRows
private theorem box11387_6_gram0_right_eq : splitChild? row11387Orientation.signs box11387_6_gram0_run0 0 0 0 5 (110838721324668) true = box11387_6_gram0_right := by decide +kernel

private theorem box11387_6_gram1_run : box11387_6_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_6_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_6_gram0_left

private def box11387_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram0_left 0 0 3 5 (-111856259084162) false).map Grid.toRows)
private def box11387_6_gram1_left : Option (Grid 12) := box11387_6_gram1_leftRows.map Grid.ofRows
private theorem box11387_6_gram1_left_eq : splitChild? row11387Orientation.signs box11387_6_gram0_left 0 0 3 5 (-111856259084162) false = box11387_6_gram1_left := by decide +kernel

private def box11387_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram0_left 0 0 3 5 (-111856259084162) true).map Grid.toRows)
private def box11387_6_gram1_right : Option (Grid 12) := box11387_6_gram1_rightRows.map Grid.ofRows
private theorem box11387_6_gram1_right_eq : splitChild? row11387Orientation.signs box11387_6_gram0_left 0 0 3 5 (-111856259084162) true = box11387_6_gram1_right := by decide +kernel

private def box11387_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram1_left.bind (run row11387Orientation.signs 22 0xa152513232414031214021304320403143203241403143204031213043206452653232414031432040314253))).map Grid.toRows)
private def box11387_6_gram2_run0 : Option (Grid 12) := box11387_6_gram2_run0Rows.map Grid.ofRows
private theorem box11387_6_gram2_run0_eq : (box11387_6_gram1_left.bind (run row11387Orientation.signs 22 0xa152513232414031214021304320403143203241403143204031213043206452653232414031432040314253)) = box11387_6_gram2_run0 := by decide +kernel

private theorem box11387_6_gram2_run : box11387_6_gram1_left.bind (run row11387Orientation.signs 22 0xa152513232414031214021304320403143203241403143204031213043206452653232414031432040314253) = box11387_6_gram2_run0 :=
  box11387_6_gram2_run0_eq

private def box11387_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram2_run0 0 0 0 5 (65451414705323) false).map Grid.toRows)
private def box11387_6_gram2_left : Option (Grid 12) := box11387_6_gram2_leftRows.map Grid.ofRows
private theorem box11387_6_gram2_left_eq : splitChild? row11387Orientation.signs box11387_6_gram2_run0 0 0 0 5 (65451414705323) false = box11387_6_gram2_left := by decide +kernel

private def box11387_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram2_run0 0 0 0 5 (65451414705323) true).map Grid.toRows)
private def box11387_6_gram2_right : Option (Grid 12) := box11387_6_gram2_rightRows.map Grid.ofRows
private theorem box11387_6_gram2_right_eq : splitChild? row11387Orientation.signs box11387_6_gram2_run0 0 0 0 5 (65451414705323) true = box11387_6_gram2_right := by decide +kernel

private def box11387_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram2_left.bind (run row11387Orientation.signs 32 0x4361403121305120321061a881638143a152643261327032436121304210321061a8816381436432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310))).map Grid.toRows)
private def box11387_6_gram3_run0 : Option (Grid 12) := box11387_6_gram3_run0Rows.map Grid.ofRows
private theorem box11387_6_gram3_run0_eq : (box11387_6_gram2_left.bind (run row11387Orientation.signs 32 0x4361403121305120321061a881638143a152643261327032436121304210321061a8816381436432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310)) = box11387_6_gram3_run0 := by decide +kernel

private def box11387_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram3_run0.bind (run row11387Orientation.signs 14 0x4361403121305120321061a881638143a15264326132703243612130))).map Grid.toRows)
private def box11387_6_gram3_run32 : Option (Grid 12) := box11387_6_gram3_run32Rows.map Grid.ofRows
private theorem box11387_6_gram3_run32_eq : (box11387_6_gram3_run0.bind (run row11387Orientation.signs 14 0x4361403121305120321061a881638143a15264326132703243612130)) = box11387_6_gram3_run32 := by decide +kernel

private theorem box11387_6_gram3_run : box11387_6_gram2_left.bind (run row11387Orientation.signs 46 0x4361403121305120321061a881638143a152643261327032436121304210321061a8816381436432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310) = box11387_6_gram3_run32 :=
  run_from_eq row11387Orientation.signs 32 14 0x4361403121305120321061a881638143a152643261327032436121304210321061a8816381436432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310 box11387_6_gram3_run0_eq (box11387_6_gram3_run32_eq)

private def box11387_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram3_run32 0 0 3 5 (-141793833896644) false).map Grid.toRows)
private def box11387_6_gram3_left : Option (Grid 12) := box11387_6_gram3_leftRows.map Grid.ofRows
private theorem box11387_6_gram3_left_eq : splitChild? row11387Orientation.signs box11387_6_gram3_run32 0 0 3 5 (-141793833896644) false = box11387_6_gram3_left := by decide +kernel

private def box11387_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram3_run32 0 0 3 5 (-141793833896644) true).map Grid.toRows)
private def box11387_6_gram3_right : Option (Grid 12) := box11387_6_gram3_rightRows.map Grid.ofRows
private theorem box11387_6_gram3_right_eq : splitChild? row11387Orientation.signs box11387_6_gram3_run32 0 0 3 5 (-141793833896644) true = box11387_6_gram3_right := by decide +kernel

private def box11387_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram3_left.bind (run row11387Orientation.signs 8 0x851081a681434352a152615265325132))).map Grid.toRows)
private def box11387_6_gram4_run0 : Option (Grid 12) := box11387_6_gram4_run0Rows.map Grid.ofRows
private theorem box11387_6_gram4_run0_eq : (box11387_6_gram3_left.bind (run row11387Orientation.signs 8 0x851081a681434352a152615265325132)) = box11387_6_gram4_run0 := by decide +kernel

private theorem box11387_6_gram4_run : box11387_6_gram3_left.bind (run row11387Orientation.signs 8 0x851081a681434352a152615265325132) = box11387_6_gram4_run0 :=
  box11387_6_gram4_run0_eq

def box11387_6_gram4 : Tree 12 := .close 8 0x851081a681434352a152615265325132
private theorem box11387_6_gram4_checked : box11387_6_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11387_6_gram4_run (by decide +kernel)

private def box11387_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram3_right.bind (run row11387Orientation.signs 32 0x81a6a183a32121303210a28682732163a372a1528271a7212130321061a8a2867285827321638143713282714361817061a872858143643270818271436181704210a7838273875381436432a381708140314210))).map Grid.toRows)
private def box11387_6_gram5_run0 : Option (Grid 12) := box11387_6_gram5_run0Rows.map Grid.ofRows
private theorem box11387_6_gram5_run0_eq : (box11387_6_gram3_right.bind (run row11387Orientation.signs 32 0x81a6a183a32121303210a28682732163a372a1528271a7212130321061a8a2867285827321638143713282714361817061a872858143643270818271436181704210a7838273875381436432a381708140314210)) = box11387_6_gram5_run0 := by decide +kernel

private def box11387_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram5_run0.bind (run row11387Orientation.signs 10 0x81a6a183a32121303210a28682732163a372a152))).map Grid.toRows)
private def box11387_6_gram5_run32 : Option (Grid 12) := box11387_6_gram5_run32Rows.map Grid.ofRows
private theorem box11387_6_gram5_run32_eq : (box11387_6_gram5_run0.bind (run row11387Orientation.signs 10 0x81a6a183a32121303210a28682732163a372a152)) = box11387_6_gram5_run32 := by decide +kernel

private theorem box11387_6_gram5_run : box11387_6_gram3_right.bind (run row11387Orientation.signs 42 0x81a6a183a32121303210a28682732163a372a1528271a7212130321061a8a2867285827321638143713282714361817061a872858143643270818271436181704210a7838273875381436432a381708140314210) = box11387_6_gram5_run32 :=
  run_from_eq row11387Orientation.signs 32 10 0x81a6a183a32121303210a28682732163a372a1528271a7212130321061a8a2867285827321638143713282714361817061a872858143643270818271436181704210a7838273875381436432a381708140314210 box11387_6_gram5_run0_eq (box11387_6_gram5_run32_eq)

def box11387_6_gram5 : Tree 12 := .close 42 0x81a6a183a32121303210a28682732163a372a1528271a7212130321061a8a2867285827321638143713282714361817061a872858143643270818271436181704210a7838273875381436432a381708140314210
private theorem box11387_6_gram5_checked : box11387_6_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11387_6_gram5_run (by decide +kernel)

def box11387_6_gram3 : Tree 12 := .split 46 0x4361403121305120321061a881638143a152643261327032436121304210321061a8816381436432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310 3 5 (-141793833896644) box11387_6_gram4 box11387_6_gram5
private theorem box11387_6_gram3_checked : box11387_6_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11387_6_gram3_run box11387_6_gram3_left_eq box11387_6_gram3_right_eq box11387_6_gram4_checked box11387_6_gram5_checked

private def box11387_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram2_right.bind (run row11387Orientation.signs 32 0xa540a520a410a286a4838273875382435043a152a051a0414031425032405140214051302130431040535043a452a152a05240523241a031403143504250513021305310))).map Grid.toRows)
private def box11387_6_gram6_run0 : Option (Grid 12) := box11387_6_gram6_run0Rows.map Grid.ofRows
private theorem box11387_6_gram6_run0_eq : (box11387_6_gram2_right.bind (run row11387Orientation.signs 32 0xa540a520a410a286a4838273875382435043a152a051a0414031425032405140214051302130431040535043a452a152a05240523241a031403143504250513021305310)) = box11387_6_gram6_run0 := by decide +kernel

private def box11387_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram6_run0.bind (run row11387Orientation.signs 2 0xa540a520))).map Grid.toRows)
private def box11387_6_gram6_run32 : Option (Grid 12) := box11387_6_gram6_run32Rows.map Grid.ofRows
private theorem box11387_6_gram6_run32_eq : (box11387_6_gram6_run0.bind (run row11387Orientation.signs 2 0xa540a520)) = box11387_6_gram6_run32 := by decide +kernel

private theorem box11387_6_gram6_run : box11387_6_gram2_right.bind (run row11387Orientation.signs 34 0xa540a520a410a286a4838273875382435043a152a051a0414031425032405140214051302130431040535043a452a152a05240523241a031403143504250513021305310) = box11387_6_gram6_run32 :=
  run_from_eq row11387Orientation.signs 32 2 0xa540a520a410a286a4838273875382435043a152a051a0414031425032405140214051302130431040535043a452a152a05240523241a031403143504250513021305310 box11387_6_gram6_run0_eq (box11387_6_gram6_run32_eq)

def box11387_6_gram6 : Tree 12 := .close 34 0xa540a520a410a286a4838273875382435043a152a051a0414031425032405140214051302130431040535043a452a152a05240523241a031403143504250513021305310
private theorem box11387_6_gram6_checked : box11387_6_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_6_gram6_run (by decide +kernel)

def box11387_6_gram2 : Tree 12 := .split 22 0xa152513232414031214021304320403143203241403143204031213043206452653232414031432040314253 0 5 (65451414705323) box11387_6_gram3 box11387_6_gram6
private theorem box11387_6_gram2_checked : box11387_6_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_6_gram2_run box11387_6_gram2_left_eq box11387_6_gram2_right_eq box11387_6_gram3_checked box11387_6_gram6_checked

private def box11387_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram1_right.bind (run row11387Orientation.signs 1 0x6583))).map Grid.toRows)
private def box11387_6_gram7_run0 : Option (Grid 12) := box11387_6_gram7_run0Rows.map Grid.ofRows
private theorem box11387_6_gram7_run0_eq : (box11387_6_gram1_right.bind (run row11387Orientation.signs 1 0x6583)) = box11387_6_gram7_run0 := by decide +kernel

private theorem box11387_6_gram7_run : box11387_6_gram1_right.bind (run row11387Orientation.signs 1 0x6583) = box11387_6_gram7_run0 :=
  box11387_6_gram7_run0_eq

private def box11387_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram7_run0 0 0 0 5 (65451414705323) false).map Grid.toRows)
private def box11387_6_gram7_left : Option (Grid 12) := box11387_6_gram7_leftRows.map Grid.ofRows
private theorem box11387_6_gram7_left_eq : splitChild? row11387Orientation.signs box11387_6_gram7_run0 0 0 0 5 (65451414705323) false = box11387_6_gram7_left := by decide +kernel

private def box11387_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram7_run0 0 0 0 5 (65451414705323) true).map Grid.toRows)
private def box11387_6_gram7_right : Option (Grid 12) := box11387_6_gram7_rightRows.map Grid.ofRows
private theorem box11387_6_gram7_right_eq : splitChild? row11387Orientation.signs box11387_6_gram7_run0 0 0 0 5 (65451414705323) true = box11387_6_gram7_right := by decide +kernel

private def box11387_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram7_left.bind (run row11387Orientation.signs 32 0x632161a881a681638143a1526132a2314321213051204210321061a8816342538143a352a1524031432121305320512032106132213032106152215051305120))).map Grid.toRows)
private def box11387_6_gram8_run0 : Option (Grid 12) := box11387_6_gram8_run0Rows.map Grid.ofRows
private theorem box11387_6_gram8_run0_eq : (box11387_6_gram7_left.bind (run row11387Orientation.signs 32 0x632161a881a681638143a1526132a2314321213051204210321061a8816342538143a352a1524031432121305320512032106132213032106152215051305120)) = box11387_6_gram8_run0 := by decide +kernel

private theorem box11387_6_gram8_run : box11387_6_gram7_left.bind (run row11387Orientation.signs 32 0x632161a881a681638143a1526132a2314321213051204210321061a8816342538143a352a1524031432121305320512032106132213032106152215051305120) = box11387_6_gram8_run0 :=
  box11387_6_gram8_run0_eq

def box11387_6_gram8 : Tree 12 := .close 32 0x632161a881a681638143a1526132a2314321213051204210321061a8816342538143a352a1524031432121305320512032106132213032106152215051305120
private theorem box11387_6_gram8_checked : box11387_6_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_6_gram8_run (by decide +kernel)

private def box11387_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085))).map Grid.toRows)
private def box11387_6_gram9_run0 : Option (Grid 12) := box11387_6_gram9_run0Rows.map Grid.ofRows
private theorem box11387_6_gram9_run0_eq : (box11387_6_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085)) = box11387_6_gram9_run0 := by decide +kernel

private theorem box11387_6_gram9_run : box11387_6_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085) = box11387_6_gram9_run0 :=
  box11387_6_gram9_run0_eq

private def box11387_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram9_run0 0 0 3 5 (-75741661511338) false).map Grid.toRows)
private def box11387_6_gram9_left : Option (Grid 12) := box11387_6_gram9_leftRows.map Grid.ofRows
private theorem box11387_6_gram9_left_eq : splitChild? row11387Orientation.signs box11387_6_gram9_run0 0 0 3 5 (-75741661511338) false = box11387_6_gram9_left := by decide +kernel

private def box11387_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram9_run0 0 0 3 5 (-75741661511338) true).map Grid.toRows)
private def box11387_6_gram9_right : Option (Grid 12) := box11387_6_gram9_rightRows.map Grid.ofRows
private theorem box11387_6_gram9_right_eq : splitChild? row11387Orientation.signs box11387_6_gram9_run0 0 0 3 5 (-75741661511338) true = box11387_6_gram9_right := by decide +kernel

private def box11387_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram9_left.bind (run row11387Orientation.signs 8 0xa172a783a380a031a172a783a3808753))).map Grid.toRows)
private def box11387_6_gram10_run0 : Option (Grid 12) := box11387_6_gram10_run0Rows.map Grid.ofRows
private theorem box11387_6_gram10_run0_eq : (box11387_6_gram9_left.bind (run row11387Orientation.signs 8 0xa172a783a380a031a172a783a3808753)) = box11387_6_gram10_run0 := by decide +kernel

private theorem box11387_6_gram10_run : box11387_6_gram9_left.bind (run row11387Orientation.signs 8 0xa172a783a380a031a172a783a3808753) = box11387_6_gram10_run0 :=
  box11387_6_gram10_run0_eq

private def box11387_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram10_run0 0 0 0 5 (88145068014995) false).map Grid.toRows)
private def box11387_6_gram10_left : Option (Grid 12) := box11387_6_gram10_leftRows.map Grid.ofRows
private theorem box11387_6_gram10_left_eq : splitChild? row11387Orientation.signs box11387_6_gram10_run0 0 0 0 5 (88145068014995) false = box11387_6_gram10_left := by decide +kernel

private def box11387_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram10_run0 0 0 0 5 (88145068014995) true).map Grid.toRows)
private def box11387_6_gram10_right : Option (Grid 12) := box11387_6_gram10_rightRows.map Grid.ofRows
private theorem box11387_6_gram10_right_eq : splitChild? row11387Orientation.signs box11387_6_gram10_run0 0 0 0 5 (88145068014995) true = box11387_6_gram10_right := by decide +kernel

private def box11387_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram10_left.bind (run row11387Orientation.signs 6 0x8276a031a172213032102150))).map Grid.toRows)
private def box11387_6_gram11_run0 : Option (Grid 12) := box11387_6_gram11_run0Rows.map Grid.ofRows
private theorem box11387_6_gram11_run0_eq : (box11387_6_gram10_left.bind (run row11387Orientation.signs 6 0x8276a031a172213032102150)) = box11387_6_gram11_run0 := by decide +kernel

private theorem box11387_6_gram11_run : box11387_6_gram10_left.bind (run row11387Orientation.signs 6 0x8276a031a172213032102150) = box11387_6_gram11_run0 :=
  box11387_6_gram11_run0_eq

private def box11387_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram11_run0 0 0 3 5 (-93798960297750) false).map Grid.toRows)
private def box11387_6_gram11_left : Option (Grid 12) := box11387_6_gram11_leftRows.map Grid.ofRows
private theorem box11387_6_gram11_left_eq : splitChild? row11387Orientation.signs box11387_6_gram11_run0 0 0 3 5 (-93798960297750) false = box11387_6_gram11_left := by decide +kernel

private def box11387_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_6_gram11_run0 0 0 3 5 (-93798960297750) true).map Grid.toRows)
private def box11387_6_gram11_right : Option (Grid 12) := box11387_6_gram11_rightRows.map Grid.ofRows
private theorem box11387_6_gram11_right_eq : splitChild? row11387Orientation.signs box11387_6_gram11_run0 0 0 3 5 (-93798960297750) true = box11387_6_gram11_right := by decide +kernel

private def box11387_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram11_left.bind (run row11387Orientation.signs 23 0x21a02130321021a7a286a7838273a052a031a130a310a28672858273a0318250a150827672858753a031a1505130))).map Grid.toRows)
private def box11387_6_gram12_run0 : Option (Grid 12) := box11387_6_gram12_run0Rows.map Grid.ofRows
private theorem box11387_6_gram12_run0_eq : (box11387_6_gram11_left.bind (run row11387Orientation.signs 23 0x21a02130321021a7a286a7838273a052a031a130a310a28672858273a0318250a150827672858753a031a1505130)) = box11387_6_gram12_run0 := by decide +kernel

private theorem box11387_6_gram12_run : box11387_6_gram11_left.bind (run row11387Orientation.signs 23 0x21a02130321021a7a286a7838273a052a031a130a310a28672858273a0318250a150827672858753a031a1505130) = box11387_6_gram12_run0 :=
  box11387_6_gram12_run0_eq

def box11387_6_gram12 : Tree 12 := .close 23 0x21a02130321021a7a286a7838273a052a031a130a310a28672858273a0318250a150827672858753a031a1505130
private theorem box11387_6_gram12_checked : box11387_6_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box11387_6_gram12_run (by decide +kernel)

private def box11387_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram11_right.bind (run row11387Orientation.signs 15 0xa72171302130a710a7837053a3527032a031321070858753a15221505130))).map Grid.toRows)
private def box11387_6_gram13_run0 : Option (Grid 12) := box11387_6_gram13_run0Rows.map Grid.ofRows
private theorem box11387_6_gram13_run0_eq : (box11387_6_gram11_right.bind (run row11387Orientation.signs 15 0xa72171302130a710a7837053a3527032a031321070858753a15221505130)) = box11387_6_gram13_run0 := by decide +kernel

private theorem box11387_6_gram13_run : box11387_6_gram11_right.bind (run row11387Orientation.signs 15 0xa72171302130a710a7837053a3527032a031321070858753a15221505130) = box11387_6_gram13_run0 :=
  box11387_6_gram13_run0_eq

def box11387_6_gram13 : Tree 12 := .close 15 0xa72171302130a710a7837053a3527032a031321070858753a15221505130
private theorem box11387_6_gram13_checked : box11387_6_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box11387_6_gram13_run (by decide +kernel)

def box11387_6_gram11 : Tree 12 := .split 6 0x8276a031a172213032102150 3 5 (-93798960297750) box11387_6_gram12 box11387_6_gram13
private theorem box11387_6_gram11_checked : box11387_6_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box11387_6_gram11_run box11387_6_gram11_left_eq box11387_6_gram11_right_eq box11387_6_gram12_checked box11387_6_gram13_checked

private def box11387_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram10_right.bind (run row11387Orientation.signs 7 0xa130a310a031a150a052a0315130))).map Grid.toRows)
private def box11387_6_gram14_run0 : Option (Grid 12) := box11387_6_gram14_run0Rows.map Grid.ofRows
private theorem box11387_6_gram14_run0_eq : (box11387_6_gram10_right.bind (run row11387Orientation.signs 7 0xa130a310a031a150a052a0315130)) = box11387_6_gram14_run0 := by decide +kernel

private theorem box11387_6_gram14_run : box11387_6_gram10_right.bind (run row11387Orientation.signs 7 0xa130a310a031a150a052a0315130) = box11387_6_gram14_run0 :=
  box11387_6_gram14_run0_eq

def box11387_6_gram14 : Tree 12 := .close 7 0xa130a310a031a150a052a0315130
private theorem box11387_6_gram14_checked : box11387_6_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11387_6_gram14_run (by decide +kernel)

def box11387_6_gram10 : Tree 12 := .split 8 0xa172a783a380a031a172a783a3808753 0 5 (88145068014995) box11387_6_gram11 box11387_6_gram14
private theorem box11387_6_gram10_checked : box11387_6_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box11387_6_gram10_run box11387_6_gram10_left_eq box11387_6_gram10_right_eq box11387_6_gram11_checked box11387_6_gram14_checked

private def box11387_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram9_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_6_gram15_run0 : Option (Grid 12) := box11387_6_gram15_run0Rows.map Grid.ofRows
private theorem box11387_6_gram15_run0_eq : (box11387_6_gram9_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_6_gram15_run0 := by decide +kernel

private theorem box11387_6_gram15_run : box11387_6_gram9_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_6_gram15_run0 :=
  box11387_6_gram15_run0_eq

def box11387_6_gram15 : Tree 12 := .close 2 0x80768753
private theorem box11387_6_gram15_checked : box11387_6_gram15.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_6_gram15_run (by decide +kernel)

def box11387_6_gram9 : Tree 12 := .split 2 0xa052a085 3 5 (-75741661511338) box11387_6_gram10 box11387_6_gram15
private theorem box11387_6_gram9_checked : box11387_6_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box11387_6_gram9_run box11387_6_gram9_left_eq box11387_6_gram9_right_eq box11387_6_gram10_checked box11387_6_gram15_checked

def box11387_6_gram7 : Tree 12 := .split 1 0x6583 0 5 (65451414705323) box11387_6_gram8 box11387_6_gram9
private theorem box11387_6_gram7_checked : box11387_6_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_6_gram7_run box11387_6_gram7_left_eq box11387_6_gram7_right_eq box11387_6_gram8_checked box11387_6_gram9_checked

def box11387_6_gram1 : Tree 12 := .split 0 0x0 3 5 (-111856259084162) box11387_6_gram2 box11387_6_gram7
private theorem box11387_6_gram1_checked : box11387_6_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_6_gram1_run box11387_6_gram1_left_eq box11387_6_gram1_right_eq box11387_6_gram2_checked box11387_6_gram7_checked

private def box11387_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_6_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750))).map Grid.toRows)
private def box11387_6_gram16_run0 : Option (Grid 12) := box11387_6_gram16_run0Rows.map Grid.ofRows
private theorem box11387_6_gram16_run0_eq : (box11387_6_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750)) = box11387_6_gram16_run0 := by decide +kernel

private theorem box11387_6_gram16_run : box11387_6_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750) = box11387_6_gram16_run0 :=
  box11387_6_gram16_run0_eq

def box11387_6_gram16 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a785605265808750
private theorem box11387_6_gram16_checked : box11387_6_gram16.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_6_gram16_run (by decide +kernel)

def box11387_6_gram0 : Tree 12 := .split 10 0x213032767632438164a83276a184a76276323270 0 5 (110838721324668) box11387_6_gram1 box11387_6_gram16
private theorem box11387_6_gram0_checked : box11387_6_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_6_start = true :=
  Tree.checkToFrom_split_eq box11387_6_gram0_run box11387_6_gram0_left_eq box11387_6_gram0_right_eq box11387_6_gram1_checked box11387_6_gram16_checked

def box11387_6 : CoherenceTree 12 := .box box11387_6_gram0

theorem box11387_6_checked : box11387_6.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11387_6_gram0)
    box11387_6_start_eq box11387_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
