module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27773_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27773_1_start : Option (Grid 12) := box27773_1_startRows.map Grid.ofRows
private theorem box27773_1_start_eq : (some (angleStart row27773Pattern row27773Cuts (204157319045446, 204526754952379))) = box27773_1_start := by decide +kernel

private def box27773_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_start.bind (run row27773Orientation.signs 5 0x21303210a78192402130))).map Grid.toRows)
private def box27773_1_gram0_run0 : Option (Grid 12) := box27773_1_gram0_run0Rows.map Grid.ofRows
private theorem box27773_1_gram0_run0_eq : (box27773_1_start.bind (run row27773Orientation.signs 5 0x21303210a78192402130)) = box27773_1_gram0_run0 := by decide +kernel

private theorem box27773_1_gram0_run : box27773_1_start.bind (run row27773Orientation.signs 5 0x21303210a78192402130) = box27773_1_gram0_run0 :=
  box27773_1_gram0_run0_eq

private def box27773_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram0_run0 0 0 0 5 (112005162850217) false).map Grid.toRows)
private def box27773_1_gram0_left : Option (Grid 12) := box27773_1_gram0_leftRows.map Grid.ofRows
private theorem box27773_1_gram0_left_eq : splitChild? row27773Orientation.signs box27773_1_gram0_run0 0 0 0 5 (112005162850217) false = box27773_1_gram0_left := by decide +kernel

private def box27773_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram0_run0 0 0 0 5 (112005162850217) true).map Grid.toRows)
private def box27773_1_gram0_right : Option (Grid 12) := box27773_1_gram0_rightRows.map Grid.ofRows
private theorem box27773_1_gram0_right_eq : splitChild? row27773Orientation.signs box27773_1_gram0_run0 0 0 0 5 (112005162850217) true = box27773_1_gram0_right := by decide +kernel

private theorem box27773_1_gram1_run : box27773_1_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_1_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_1_gram0_left

private def box27773_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram0_left 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box27773_1_gram1_left : Option (Grid 12) := box27773_1_gram1_leftRows.map Grid.ofRows
private theorem box27773_1_gram1_left_eq : splitChild? row27773Orientation.signs box27773_1_gram0_left 0 0 1 2 (81845625570824) false = box27773_1_gram1_left := by decide +kernel

private def box27773_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram0_left 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box27773_1_gram1_right : Option (Grid 12) := box27773_1_gram1_rightRows.map Grid.ofRows
private theorem box27773_1_gram1_right_eq : splitChild? row27773Orientation.signs box27773_1_gram0_left 0 0 1 2 (81845625570824) true = box27773_1_gram1_right := by decide +kernel

private def box27773_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_1_gram2_run0 : Option (Grid 12) := box27773_1_gram2_run0Rows.map Grid.ofRows
private theorem box27773_1_gram2_run0_eq : (box27773_1_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_1_gram2_run0 := by decide +kernel

private theorem box27773_1_gram2_run : box27773_1_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_1_gram2_run0 :=
  box27773_1_gram2_run0_eq

private def box27773_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram2_run0 0 0 0 5 (65744366799136) false).map Grid.toRows)
private def box27773_1_gram2_left : Option (Grid 12) := box27773_1_gram2_leftRows.map Grid.ofRows
private theorem box27773_1_gram2_left_eq : splitChild? row27773Orientation.signs box27773_1_gram2_run0 0 0 0 5 (65744366799136) false = box27773_1_gram2_left := by decide +kernel

private def box27773_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram2_run0 0 0 0 5 (65744366799136) true).map Grid.toRows)
private def box27773_1_gram2_right : Option (Grid 12) := box27773_1_gram2_rightRows.map Grid.ofRows
private theorem box27773_1_gram2_right_eq : splitChild? row27773Orientation.signs box27773_1_gram2_run0 0 0 0 5 (65744366799136) true = box27773_1_gram2_right := by decide +kernel

private def box27773_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram2_left.bind (run row27773Orientation.signs 32 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372a652a35263526052763275328032827142314031a3217321532150214350325021509540a2659053637263527642a2714351a051532150213250215095405210))).map Grid.toRows)
private def box27773_1_gram3_run0 : Option (Grid 12) := box27773_1_gram3_run0Rows.map Grid.ofRows
private theorem box27773_1_gram3_run0_eq : (box27773_1_gram2_left.bind (run row27773Orientation.signs 32 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372a652a35263526052763275328032827142314031a3217321532150214350325021509540a2659053637263527642a2714351a051532150213250215095405210)) = box27773_1_gram3_run0 := by decide +kernel

private def box27773_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram3_run0.bind (run row27773Orientation.signs 32 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372))).map Grid.toRows)
private def box27773_1_gram3_run32 : Option (Grid 12) := box27773_1_gram3_run32Rows.map Grid.ofRows
private theorem box27773_1_gram3_run32_eq : (box27773_1_gram3_run0.bind (run row27773Orientation.signs 32 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372)) = box27773_1_gram3_run32 := by decide +kernel

private def box27773_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram3_run32.bind (run row27773Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box27773_1_gram3_run64 : Option (Grid 12) := box27773_1_gram3_run64Rows.map Grid.ofRows
private theorem box27773_1_gram3_run64_eq : (box27773_1_gram3_run32.bind (run row27773Orientation.signs 1 0xa2b6)) = box27773_1_gram3_run64 := by decide +kernel

private theorem box27773_1_gram3_run : box27773_1_gram2_left.bind (run row27773Orientation.signs 65 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372a652a35263526052763275328032827142314031a3217321532150214350325021509540a2659053637263527642a2714351a051532150213250215095405210) = box27773_1_gram3_run64 :=
  run_from_eq row27773Orientation.signs 32 33 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372a652a35263526052763275328032827142314031a3217321532150214350325021509540a2659053637263527642a2714351a051532150213250215095405210 box27773_1_gram3_run0_eq (run_from_eq row27773Orientation.signs 32 1 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372 box27773_1_gram3_run32_eq (box27773_1_gram3_run64_eq))

def box27773_1_gram3 : Tree 12 := .close 65 0xa2b6b296b2a5a265a271a640964096baa6b9a9b660a4a67471549053b592607276327532a781a9509650a4509640954060a57364b26471547054a083925390536372a652a35263526052763275328032827142314031a3217321532150214350325021509540a2659053637263527642a2714351a051532150213250215095405210
private theorem box27773_1_gram3_checked : box27773_1_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram3_run (by decide +kernel)

private theorem box27773_1_gram4_run : box27773_1_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_1_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_1_gram2_right

private def box27773_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram2_right 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box27773_1_gram4_left : Option (Grid 12) := box27773_1_gram4_leftRows.map Grid.ofRows
private theorem box27773_1_gram4_left_eq : splitChild? row27773Orientation.signs box27773_1_gram2_right 0 0 1 2 (48263179900232) false = box27773_1_gram4_left := by decide +kernel

private def box27773_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram2_right 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box27773_1_gram4_right : Option (Grid 12) := box27773_1_gram4_rightRows.map Grid.ofRows
private theorem box27773_1_gram4_right_eq : splitChild? row27773Orientation.signs box27773_1_gram2_right 0 0 1 2 (48263179900232) true = box27773_1_gram4_right := by decide +kernel

private def box27773_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram4_left.bind (run row27773Orientation.signs 32 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a062813282a1a2818271a621a0216021a450a640a06561a2813282a1a281a6718271a421a0213250a265b26464726152605276428132a281827142514051502132505210))).map Grid.toRows)
private def box27773_1_gram5_run0 : Option (Grid 12) := box27773_1_gram5_run0Rows.map Grid.ofRows
private theorem box27773_1_gram5_run0_eq : (box27773_1_gram4_left.bind (run row27773Orientation.signs 32 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a062813282a1a2818271a621a0216021a450a640a06561a2813282a1a281a6718271a421a0213250a265b26464726152605276428132a281827142514051502132505210)) = box27773_1_gram5_run0 := by decide +kernel

private def box27773_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram5_run0.bind (run row27773Orientation.signs 26 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a0628132))).map Grid.toRows)
private def box27773_1_gram5_run32 : Option (Grid 12) := box27773_1_gram5_run32Rows.map Grid.ofRows
private theorem box27773_1_gram5_run32_eq : (box27773_1_gram5_run0.bind (run row27773Orientation.signs 26 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a0628132)) = box27773_1_gram5_run32 := by decide +kernel

private theorem box27773_1_gram5_run : box27773_1_gram4_left.bind (run row27773Orientation.signs 58 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a062813282a1a2818271a621a0216021a450a640a06561a2813282a1a281a6718271a421a0213250a265b26464726152605276428132a281827142514051502132505210) = box27773_1_gram5_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a062813282a1a2818271a621a0216021a450a640a06561a2813282a1a281a6718271a421a0213250a265b26464726152605276428132a281827142514051502132505210 box27773_1_gram5_run0_eq (box27773_1_gram5_run32_eq)

def box27773_1_gram5 : Tree 12 := .close 58 0x8172813282a1a2818271321021a821a7a2b6a16571a461a2813282a1a781a2818271a721a450a640a2b660a5a16561a2a062813282a1a2818271a621a0216021a450a640a06561a2813282a1a281a6718271a421a0213250a265b26464726152605276428132a281827142514051502132505210
private theorem box27773_1_gram5_checked : box27773_1_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram5_run (by decide +kernel)

private def box27773_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram4_right.bind (run row27773Orientation.signs 5 0x80218032a27182713210))).map Grid.toRows)
private def box27773_1_gram6_run0 : Option (Grid 12) := box27773_1_gram6_run0Rows.map Grid.ofRows
private theorem box27773_1_gram6_run0_eq : (box27773_1_gram4_right.bind (run row27773Orientation.signs 5 0x80218032a27182713210)) = box27773_1_gram6_run0 := by decide +kernel

private theorem box27773_1_gram6_run : box27773_1_gram4_right.bind (run row27773Orientation.signs 5 0x80218032a27182713210) = box27773_1_gram6_run0 :=
  box27773_1_gram6_run0_eq

private def box27773_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram6_run0 0 0 0 5 (88874764824676) false).map Grid.toRows)
private def box27773_1_gram6_left : Option (Grid 12) := box27773_1_gram6_leftRows.map Grid.ofRows
private theorem box27773_1_gram6_left_eq : splitChild? row27773Orientation.signs box27773_1_gram6_run0 0 0 0 5 (88874764824676) false = box27773_1_gram6_left := by decide +kernel

private def box27773_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram6_run0 0 0 0 5 (88874764824676) true).map Grid.toRows)
private def box27773_1_gram6_right : Option (Grid 12) := box27773_1_gram6_rightRows.map Grid.ofRows
private theorem box27773_1_gram6_right_eq : splitChild? row27773Orientation.signs box27773_1_gram6_run0 0 0 0 5 (88874764824676) true = box27773_1_gram6_right := by decide +kernel

private def box27773_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram6_left.bind (run row27773Orientation.signs 19 0xa640a495a950954090539540a0839053a3219540a26590537032a05140513250954053105210))).map Grid.toRows)
private def box27773_1_gram7_run0 : Option (Grid 12) := box27773_1_gram7_run0Rows.map Grid.ofRows
private theorem box27773_1_gram7_run0_eq : (box27773_1_gram6_left.bind (run row27773Orientation.signs 19 0xa640a495a950954090539540a0839053a3219540a26590537032a05140513250954053105210)) = box27773_1_gram7_run0 := by decide +kernel

private theorem box27773_1_gram7_run : box27773_1_gram6_left.bind (run row27773Orientation.signs 19 0xa640a495a950954090539540a0839053a3219540a26590537032a05140513250954053105210) = box27773_1_gram7_run0 :=
  box27773_1_gram7_run0_eq

private def box27773_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram7_run0 0 0 1 2 (65054402735528) false).map Grid.toRows)
private def box27773_1_gram7_left : Option (Grid 12) := box27773_1_gram7_leftRows.map Grid.ofRows
private theorem box27773_1_gram7_left_eq : splitChild? row27773Orientation.signs box27773_1_gram7_run0 0 0 1 2 (65054402735528) false = box27773_1_gram7_left := by decide +kernel

private def box27773_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram7_run0 0 0 1 2 (65054402735528) true).map Grid.toRows)
private def box27773_1_gram7_right : Option (Grid 12) := box27773_1_gram7_rightRows.map Grid.ofRows
private theorem box27773_1_gram7_right_eq : splitChild? row27773Orientation.signs box27773_1_gram7_run0 0 0 1 2 (65054402735528) true = box27773_1_gram7_right := by decide +kernel

private def box27773_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram7_left.bind (run row27773Orientation.signs 32 0xa6b9a9b6a621a950964095406120a2b660a5a06560a46072a2818271a621a0217021a450a640a265b2647154905364726152753281327032a2818271425173215321a02152103210))).map Grid.toRows)
private def box27773_1_gram8_run0 : Option (Grid 12) := box27773_1_gram8_run0Rows.map Grid.ofRows
private theorem box27773_1_gram8_run0_eq : (box27773_1_gram7_left.bind (run row27773Orientation.signs 32 0xa6b9a9b6a621a950964095406120a2b660a5a06560a46072a2818271a621a0217021a450a640a265b2647154905364726152753281327032a2818271425173215321a02152103210)) = box27773_1_gram8_run0 := by decide +kernel

private def box27773_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram8_run0.bind (run row27773Orientation.signs 4 0xa6b9a9b6a621a950))).map Grid.toRows)
private def box27773_1_gram8_run32 : Option (Grid 12) := box27773_1_gram8_run32Rows.map Grid.ofRows
private theorem box27773_1_gram8_run32_eq : (box27773_1_gram8_run0.bind (run row27773Orientation.signs 4 0xa6b9a9b6a621a950)) = box27773_1_gram8_run32 := by decide +kernel

private theorem box27773_1_gram8_run : box27773_1_gram7_left.bind (run row27773Orientation.signs 36 0xa6b9a9b6a621a950964095406120a2b660a5a06560a46072a2818271a621a0217021a450a640a265b2647154905364726152753281327032a2818271425173215321a02152103210) = box27773_1_gram8_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0xa6b9a9b6a621a950964095406120a2b660a5a06560a46072a2818271a621a0217021a450a640a265b2647154905364726152753281327032a2818271425173215321a02152103210 box27773_1_gram8_run0_eq (box27773_1_gram8_run32_eq)

def box27773_1_gram8 : Tree 12 := .close 36 0xa6b9a9b6a621a950964095406120a2b660a5a06560a46072a2818271a621a0217021a450a640a265b2647154905364726152753281327032a2818271425173215321a02152103210
private theorem box27773_1_gram8_checked : box27773_1_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram8_run (by decide +kernel)

private def box27773_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram7_right.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a950965061509640954060a5a265a06560a4a08390536072a781a271a721a621a3217021a450a6409540a2657154a083905363726052764275328032a2717321532152103210))).map Grid.toRows)
private def box27773_1_gram9_run0 : Option (Grid 12) := box27773_1_gram9_run0Rows.map Grid.ofRows
private theorem box27773_1_gram9_run0_eq : (box27773_1_gram7_right.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a950965061509640954060a5a265a06560a4a08390536072a781a271a721a621a3217021a450a6409540a2657154a083905363726052764275328032a2717321532152103210)) = box27773_1_gram9_run0 := by decide +kernel

private def box27773_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram9_run0.bind (run row27773Orientation.signs 31 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a95096506150))).map Grid.toRows)
private def box27773_1_gram9_run32 : Option (Grid 12) := box27773_1_gram9_run32Rows.map Grid.ofRows
private theorem box27773_1_gram9_run32_eq : (box27773_1_gram9_run0.bind (run row27773Orientation.signs 31 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a95096506150)) = box27773_1_gram9_run32 := by decide +kernel

private theorem box27773_1_gram9_run : box27773_1_gram7_right.bind (run row27773Orientation.signs 63 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a950965061509640954060a5a265a06560a4a08390536072a781a271a721a621a3217021a450a6409540a2657154a083905363726052764275328032a2717321532152103210) = box27773_1_gram9_run32 :=
  run_from_eq row27773Orientation.signs 32 31 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a950965061509640954060a5a265a06560a4a08390536072a781a271a721a621a3217021a450a6409540a2657154a083905363726052764275328032a2717321532152103210 box27773_1_gram9_run0_eq (box27773_1_gram9_run32_eq)

def box27773_1_gram9 : Tree 12 := .close 63 0x40a9a9b6a476a065a674a0837632a781a721a3216321a9509650a450954096baa6b973a8a9b660a5a165a083905361a2a271a721a621a321a950965061509640954060a5a265a06560a4a08390536072a781a271a721a621a3217021a450a6409540a2657154a083905363726052764275328032a2717321532152103210
private theorem box27773_1_gram9_checked : box27773_1_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram9_run (by decide +kernel)

def box27773_1_gram7 : Tree 12 := .split 19 0xa640a495a950954090539540a0839053a3219540a26590537032a05140513250954053105210 1 2 (65054402735528) box27773_1_gram8 box27773_1_gram9
private theorem box27773_1_gram7_checked : box27773_1_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram7_run box27773_1_gram7_left_eq box27773_1_gram7_right_eq box27773_1_gram8_checked box27773_1_gram9_checked

private def box27773_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram6_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_1_gram10_run0 : Option (Grid 12) := box27773_1_gram10_run0Rows.map Grid.ofRows
private theorem box27773_1_gram10_run0_eq : (box27773_1_gram6_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_1_gram10_run0 := by decide +kernel

private theorem box27773_1_gram10_run : box27773_1_gram6_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_1_gram10_run0 :=
  box27773_1_gram10_run0_eq

private def box27773_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram10_run0 0 0 1 2 (65054402735528) false).map Grid.toRows)
private def box27773_1_gram10_left : Option (Grid 12) := box27773_1_gram10_leftRows.map Grid.ofRows
private theorem box27773_1_gram10_left_eq : splitChild? row27773Orientation.signs box27773_1_gram10_run0 0 0 1 2 (65054402735528) false = box27773_1_gram10_left := by decide +kernel

private def box27773_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram10_run0 0 0 1 2 (65054402735528) true).map Grid.toRows)
private def box27773_1_gram10_right : Option (Grid 12) := box27773_1_gram10_rightRows.map Grid.ofRows
private theorem box27773_1_gram10_right_eq : splitChild? row27773Orientation.signs box27773_1_gram10_run0 0 0 1 2 (65054402735528) true = box27773_1_gram10_right := by decide +kernel

private def box27773_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram10_left.bind (run row27773Orientation.signs 18 0x105353a2a38282a1a321a265a2818271a621a640a265a065615260525321a02152103210))).map Grid.toRows)
private def box27773_1_gram11_run0 : Option (Grid 12) := box27773_1_gram11_run0Rows.map Grid.ofRows
private theorem box27773_1_gram11_run0_eq : (box27773_1_gram10_left.bind (run row27773Orientation.signs 18 0x105353a2a38282a1a321a265a2818271a621a640a265a065615260525321a02152103210)) = box27773_1_gram11_run0 := by decide +kernel

private theorem box27773_1_gram11_run : box27773_1_gram10_left.bind (run row27773Orientation.signs 18 0x105353a2a38282a1a321a265a2818271a621a640a265a065615260525321a02152103210) = box27773_1_gram11_run0 :=
  box27773_1_gram11_run0_eq

def box27773_1_gram11 : Tree 12 := .close 18 0x105353a2a38282a1a321a265a2818271a621a640a265a065615260525321a02152103210
private theorem box27773_1_gram11_checked : box27773_1_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram11_run (by decide +kernel)

private def box27773_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram10_right.bind (run row27773Orientation.signs 6 0x21a8a265a621a26561525210))).map Grid.toRows)
private def box27773_1_gram12_run0 : Option (Grid 12) := box27773_1_gram12_run0Rows.map Grid.ofRows
private theorem box27773_1_gram12_run0_eq : (box27773_1_gram10_right.bind (run row27773Orientation.signs 6 0x21a8a265a621a26561525210)) = box27773_1_gram12_run0 := by decide +kernel

private theorem box27773_1_gram12_run : box27773_1_gram10_right.bind (run row27773Orientation.signs 6 0x21a8a265a621a26561525210) = box27773_1_gram12_run0 :=
  box27773_1_gram12_run0_eq

def box27773_1_gram12 : Tree 12 := .close 6 0x21a8a265a621a26561525210
private theorem box27773_1_gram12_checked : box27773_1_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram12_run (by decide +kernel)

def box27773_1_gram10 : Tree 12 := .split 1 0x4051 1 2 (65054402735528) box27773_1_gram11 box27773_1_gram12
private theorem box27773_1_gram10_checked : box27773_1_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram10_run box27773_1_gram10_left_eq box27773_1_gram10_right_eq box27773_1_gram11_checked box27773_1_gram12_checked

def box27773_1_gram6 : Tree 12 := .split 5 0x80218032a27182713210 0 5 (88874764824676) box27773_1_gram7 box27773_1_gram10
private theorem box27773_1_gram6_checked : box27773_1_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram6_run box27773_1_gram6_left_eq box27773_1_gram6_right_eq box27773_1_gram7_checked box27773_1_gram10_checked

def box27773_1_gram4 : Tree 12 := .split 0 0x0 1 2 (48263179900232) box27773_1_gram5 box27773_1_gram6
private theorem box27773_1_gram4_checked : box27773_1_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram4_run box27773_1_gram4_left_eq box27773_1_gram4_right_eq box27773_1_gram5_checked box27773_1_gram6_checked

def box27773_1_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (65744366799136) box27773_1_gram3 box27773_1_gram4
private theorem box27773_1_gram2_checked : box27773_1_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram2_run box27773_1_gram2_left_eq box27773_1_gram2_right_eq box27773_1_gram3_checked box27773_1_gram4_checked

private def box27773_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram1_right.bind (run row27773Orientation.signs 26 0xa2836132a281827182313210a2836372213032104372607270328231a3217321213032102130321021303210a287764221303210))).map Grid.toRows)
private def box27773_1_gram13_run0 : Option (Grid 12) := box27773_1_gram13_run0Rows.map Grid.ofRows
private theorem box27773_1_gram13_run0_eq : (box27773_1_gram1_right.bind (run row27773Orientation.signs 26 0xa2836132a281827182313210a2836372213032104372607270328231a3217321213032102130321021303210a287764221303210)) = box27773_1_gram13_run0 := by decide +kernel

private theorem box27773_1_gram13_run : box27773_1_gram1_right.bind (run row27773Orientation.signs 26 0xa2836132a281827182313210a2836372213032104372607270328231a3217321213032102130321021303210a287764221303210) = box27773_1_gram13_run0 :=
  box27773_1_gram13_run0_eq

private def box27773_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram13_run0 0 0 0 5 (65814876244132) false).map Grid.toRows)
private def box27773_1_gram13_left : Option (Grid 12) := box27773_1_gram13_leftRows.map Grid.ofRows
private theorem box27773_1_gram13_left_eq : splitChild? row27773Orientation.signs box27773_1_gram13_run0 0 0 0 5 (65814876244132) false = box27773_1_gram13_left := by decide +kernel

private def box27773_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram13_run0 0 0 0 5 (65814876244132) true).map Grid.toRows)
private def box27773_1_gram13_right : Option (Grid 12) := box27773_1_gram13_rightRows.map Grid.ofRows
private theorem box27773_1_gram13_right_eq : splitChild? row27773Orientation.signs box27773_1_gram13_run0 0 0 0 5 (65814876244132) true = box27773_1_gram13_right := by decide +kernel

private def box27773_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram13_left.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a083905360727632a7814031a621a3217021a95096504350a64096409540a475a2657154a0839053635261526042753243514251a0514031a32153218021435095405210))).map Grid.toRows)
private def box27773_1_gram14_run0 : Option (Grid 12) := box27773_1_gram14_run0Rows.map Grid.ofRows
private theorem box27773_1_gram14_run0_eq : (box27773_1_gram13_left.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a083905360727632a7814031a621a3217021a95096504350a64096409540a475a2657154a0839053635261526042753243514251a0514031a32153218021435095405210)) = box27773_1_gram14_run0 := by decide +kernel

private def box27773_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram14_run0.bind (run row27773Orientation.signs 18 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a0839053))).map Grid.toRows)
private def box27773_1_gram14_run32 : Option (Grid 12) := box27773_1_gram14_run32Rows.map Grid.ofRows
private theorem box27773_1_gram14_run32_eq : (box27773_1_gram14_run0.bind (run row27773Orientation.signs 18 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a0839053)) = box27773_1_gram14_run32 := by decide +kernel

private theorem box27773_1_gram14_run : box27773_1_gram13_left.bind (run row27773Orientation.signs 50 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a083905360727632a7814031a621a3217021a95096504350a64096409540a475a2657154a0839053635261526042753243514251a0514031a32153218021435095405210) = box27773_1_gram14_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a083905360727632a7814031a621a3217021a95096504350a64096409540a475a2657154a0839053635261526042753243514251a0514031a32153218021435095405210 box27773_1_gram14_run0_eq (box27773_1_gram14_run32_eq)

def box27773_1_gram14 : Tree 12 := .close 50 0x96baa6b9a9b6a674a76476326321a950a4509640954096ba61a7a9b660a5a065a083905360727632a7814031a621a3217021a95096504350a64096409540a475a2657154a0839053635261526042753243514251a0514031a32153218021435095405210
private theorem box27773_1_gram14_checked : box27773_1_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram14_run (by decide +kernel)

private def box27773_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram13_right.bind (run row27773Orientation.signs 24 0xa281813282a1813282a1813282a1813282a1a265a621a640a265a083a321a640a265a083604242514051a32180215210))).map Grid.toRows)
private def box27773_1_gram15_run0 : Option (Grid 12) := box27773_1_gram15_run0Rows.map Grid.ofRows
private theorem box27773_1_gram15_run0_eq : (box27773_1_gram13_right.bind (run row27773Orientation.signs 24 0xa281813282a1813282a1813282a1813282a1a265a621a640a265a083a321a640a265a083604242514051a32180215210)) = box27773_1_gram15_run0 := by decide +kernel

private theorem box27773_1_gram15_run : box27773_1_gram13_right.bind (run row27773Orientation.signs 24 0xa281813282a1813282a1813282a1813282a1a265a621a640a265a083a321a640a265a083604242514051a32180215210) = box27773_1_gram15_run0 :=
  box27773_1_gram15_run0_eq

private def box27773_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram15_run0 0 0 0 5 (88910019547174) false).map Grid.toRows)
private def box27773_1_gram15_left : Option (Grid 12) := box27773_1_gram15_leftRows.map Grid.ofRows
private theorem box27773_1_gram15_left_eq : splitChild? row27773Orientation.signs box27773_1_gram15_run0 0 0 0 5 (88910019547174) false = box27773_1_gram15_left := by decide +kernel

private def box27773_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram15_run0 0 0 0 5 (88910019547174) true).map Grid.toRows)
private def box27773_1_gram15_right : Option (Grid 12) := box27773_1_gram15_rightRows.map Grid.ofRows
private theorem box27773_1_gram15_right_eq : splitChild? row27773Orientation.signs box27773_1_gram15_run0 0 0 0 5 (88910019547174) true = box27773_1_gram15_right := by decide +kernel

private def box27773_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210))).map Grid.toRows)
private def box27773_1_gram16_run0 : Option (Grid 12) := box27773_1_gram16_run0Rows.map Grid.ofRows
private theorem box27773_1_gram16_run0_eq : (box27773_1_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210)) = box27773_1_gram16_run0 := by decide +kernel

private theorem box27773_1_gram16_run : box27773_1_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210) = box27773_1_gram16_run0 :=
  box27773_1_gram16_run0_eq

def box27773_1_gram16 : Tree 12 := .close 3 0x21a8a2655210
private theorem box27773_1_gram16_checked : box27773_1_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram16_run (by decide +kernel)

private def box27773_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram15_right.bind (run row27773Orientation.signs 3 0xa16261525210))).map Grid.toRows)
private def box27773_1_gram17_run0 : Option (Grid 12) := box27773_1_gram17_run0Rows.map Grid.ofRows
private theorem box27773_1_gram17_run0_eq : (box27773_1_gram15_right.bind (run row27773Orientation.signs 3 0xa16261525210)) = box27773_1_gram17_run0 := by decide +kernel

private theorem box27773_1_gram17_run : box27773_1_gram15_right.bind (run row27773Orientation.signs 3 0xa16261525210) = box27773_1_gram17_run0 :=
  box27773_1_gram17_run0_eq

def box27773_1_gram17 : Tree 12 := .close 3 0xa16261525210
private theorem box27773_1_gram17_checked : box27773_1_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram17_run (by decide +kernel)

def box27773_1_gram15 : Tree 12 := .split 24 0xa281813282a1813282a1813282a1813282a1a265a621a640a265a083a321a640a265a083604242514051a32180215210 0 5 (88910019547174) box27773_1_gram16 box27773_1_gram17
private theorem box27773_1_gram15_checked : box27773_1_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram15_run box27773_1_gram15_left_eq box27773_1_gram15_right_eq box27773_1_gram16_checked box27773_1_gram17_checked

def box27773_1_gram13 : Tree 12 := .split 26 0xa2836132a281827182313210a2836372213032104372607270328231a3217321213032102130321021303210a287764221303210 0 5 (65814876244132) box27773_1_gram14 box27773_1_gram15
private theorem box27773_1_gram13_checked : box27773_1_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram13_run box27773_1_gram13_left_eq box27773_1_gram13_right_eq box27773_1_gram14_checked box27773_1_gram15_checked

def box27773_1_gram1 : Tree 12 := .split 0 0x0 1 2 (81845625570824) box27773_1_gram2 box27773_1_gram13
private theorem box27773_1_gram1_checked : box27773_1_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram1_run box27773_1_gram1_left_eq box27773_1_gram1_right_eq box27773_1_gram2_checked box27773_1_gram13_checked

private theorem box27773_1_gram18_run : box27773_1_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_1_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_1_gram0_right

private def box27773_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram0_right 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box27773_1_gram18_left : Option (Grid 12) := box27773_1_gram18_leftRows.map Grid.ofRows
private theorem box27773_1_gram18_left_eq : splitChild? row27773Orientation.signs box27773_1_gram0_right 0 0 1 2 (81845625570824) false = box27773_1_gram18_left := by decide +kernel

private def box27773_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram0_right 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box27773_1_gram18_right : Option (Grid 12) := box27773_1_gram18_rightRows.map Grid.ofRows
private theorem box27773_1_gram18_right_eq : splitChild? row27773Orientation.signs box27773_1_gram0_right 0 0 1 2 (81845625570824) true = box27773_1_gram18_right := by decide +kernel

private def box27773_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_1_gram19_run0 : Option (Grid 12) := box27773_1_gram19_run0Rows.map Grid.ofRows
private theorem box27773_1_gram19_run0_eq : (box27773_1_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_1_gram19_run0 := by decide +kernel

private theorem box27773_1_gram19_run : box27773_1_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_1_gram19_run0 :=
  box27773_1_gram19_run0_eq

private def box27773_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram19_run0 0 0 0 5 (158265958901298) false).map Grid.toRows)
private def box27773_1_gram19_left : Option (Grid 12) := box27773_1_gram19_leftRows.map Grid.ofRows
private theorem box27773_1_gram19_left_eq : splitChild? row27773Orientation.signs box27773_1_gram19_run0 0 0 0 5 (158265958901298) false = box27773_1_gram19_left := by decide +kernel

private def box27773_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram19_run0 0 0 0 5 (158265958901298) true).map Grid.toRows)
private def box27773_1_gram19_right : Option (Grid 12) := box27773_1_gram19_rightRows.map Grid.ofRows
private theorem box27773_1_gram19_right_eq : splitChild? row27773Orientation.signs box27773_1_gram19_run0 0 0 0 5 (158265958901298) true = box27773_1_gram19_right := by decide +kernel

private def box27773_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram19_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_1_gram20_run0 : Option (Grid 12) := box27773_1_gram20_run0Rows.map Grid.ofRows
private theorem box27773_1_gram20_run0_eq : (box27773_1_gram19_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_1_gram20_run0 := by decide +kernel

private theorem box27773_1_gram20_run : box27773_1_gram19_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_1_gram20_run0 :=
  box27773_1_gram20_run0_eq

private def box27773_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram20_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box27773_1_gram20_left : Option (Grid 12) := box27773_1_gram20_leftRows.map Grid.ofRows
private theorem box27773_1_gram20_left_eq : splitChild? row27773Orientation.signs box27773_1_gram20_run0 0 0 1 2 (48263179900232) false = box27773_1_gram20_left := by decide +kernel

private def box27773_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram20_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box27773_1_gram20_right : Option (Grid 12) := box27773_1_gram20_rightRows.map Grid.ofRows
private theorem box27773_1_gram20_right_eq : splitChild? row27773Orientation.signs box27773_1_gram20_run0 0 0 1 2 (48263179900232) true = box27773_1_gram20_right := by decide +kernel

private def box27773_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram20_left.bind (run row27773Orientation.signs 8 0xa021b2647642a2818271425160214210))).map Grid.toRows)
private def box27773_1_gram21_run0 : Option (Grid 12) := box27773_1_gram21_run0Rows.map Grid.ofRows
private theorem box27773_1_gram21_run0_eq : (box27773_1_gram20_left.bind (run row27773Orientation.signs 8 0xa021b2647642a2818271425160214210)) = box27773_1_gram21_run0 := by decide +kernel

private theorem box27773_1_gram21_run : box27773_1_gram20_left.bind (run row27773Orientation.signs 8 0xa021b2647642a2818271425160214210) = box27773_1_gram21_run0 :=
  box27773_1_gram21_run0_eq

private def box27773_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram21_run0 0 0 0 5 (135135560875757) false).map Grid.toRows)
private def box27773_1_gram21_left : Option (Grid 12) := box27773_1_gram21_leftRows.map Grid.ofRows
private theorem box27773_1_gram21_left_eq : splitChild? row27773Orientation.signs box27773_1_gram21_run0 0 0 0 5 (135135560875757) false = box27773_1_gram21_left := by decide +kernel

private def box27773_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram21_run0 0 0 0 5 (135135560875757) true).map Grid.toRows)
private def box27773_1_gram21_right : Option (Grid 12) := box27773_1_gram21_rightRows.map Grid.ofRows
private theorem box27773_1_gram21_right_eq : splitChild? row27773Orientation.signs box27773_1_gram21_run0 0 0 0 5 (135135560875757) true = box27773_1_gram21_right := by decide +kernel

private def box27773_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram21_left.bind (run row27773Orientation.signs 24 0xa2b6a6406051a45061a2a490a9509540a2b6a0659053a6409540a065a421a640a065b264a67142514051615053105210))).map Grid.toRows)
private def box27773_1_gram22_run0 : Option (Grid 12) := box27773_1_gram22_run0Rows.map Grid.ofRows
private theorem box27773_1_gram22_run0_eq : (box27773_1_gram21_left.bind (run row27773Orientation.signs 24 0xa2b6a6406051a45061a2a490a9509540a2b6a0659053a6409540a065a421a640a065b264a67142514051615053105210)) = box27773_1_gram22_run0 := by decide +kernel

private theorem box27773_1_gram22_run : box27773_1_gram21_left.bind (run row27773Orientation.signs 24 0xa2b6a6406051a45061a2a490a9509540a2b6a0659053a6409540a065a421a640a065b264a67142514051615053105210) = box27773_1_gram22_run0 :=
  box27773_1_gram22_run0_eq

private def box27773_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram22_run0 0 0 1 2 (31471957064936) false).map Grid.toRows)
private def box27773_1_gram22_left : Option (Grid 12) := box27773_1_gram22_leftRows.map Grid.ofRows
private theorem box27773_1_gram22_left_eq : splitChild? row27773Orientation.signs box27773_1_gram22_run0 0 0 1 2 (31471957064936) false = box27773_1_gram22_left := by decide +kernel

private def box27773_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram22_run0 0 0 1 2 (31471957064936) true).map Grid.toRows)
private def box27773_1_gram22_right : Option (Grid 12) := box27773_1_gram22_rightRows.map Grid.ofRows
private theorem box27773_1_gram22_right_eq : splitChild? row27773Orientation.signs box27773_1_gram22_run0 0 0 1 2 (31471957064936) true = box27773_1_gram22_right := by decide +kernel

private def box27773_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram22_left.bind (run row27773Orientation.signs 13 0x21a8a2b6a165b26461a28132a28182714251a621612052103210))).map Grid.toRows)
private def box27773_1_gram23_run0 : Option (Grid 12) := box27773_1_gram23_run0Rows.map Grid.ofRows
private theorem box27773_1_gram23_run0_eq : (box27773_1_gram22_left.bind (run row27773Orientation.signs 13 0x21a8a2b6a165b26461a28132a28182714251a621612052103210)) = box27773_1_gram23_run0 := by decide +kernel

private theorem box27773_1_gram23_run : box27773_1_gram22_left.bind (run row27773Orientation.signs 13 0x21a8a2b6a165b26461a28132a28182714251a621612052103210) = box27773_1_gram23_run0 :=
  box27773_1_gram23_run0_eq

def box27773_1_gram23 : Tree 12 := .close 13 0x21a8a2b6a165b26461a28132a28182714251a621612052103210
private theorem box27773_1_gram23_checked : box27773_1_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram23_run (by decide +kernel)

private def box27773_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram22_right.bind (run row27773Orientation.signs 9 0x21a8a265a16561a28132a621615052103210))).map Grid.toRows)
private def box27773_1_gram24_run0 : Option (Grid 12) := box27773_1_gram24_run0Rows.map Grid.ofRows
private theorem box27773_1_gram24_run0_eq : (box27773_1_gram22_right.bind (run row27773Orientation.signs 9 0x21a8a265a16561a28132a621615052103210)) = box27773_1_gram24_run0 := by decide +kernel

private theorem box27773_1_gram24_run : box27773_1_gram22_right.bind (run row27773Orientation.signs 9 0x21a8a265a16561a28132a621615052103210) = box27773_1_gram24_run0 :=
  box27773_1_gram24_run0_eq

def box27773_1_gram24 : Tree 12 := .close 9 0x21a8a265a16561a28132a621615052103210
private theorem box27773_1_gram24_checked : box27773_1_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram24_run (by decide +kernel)

def box27773_1_gram22 : Tree 12 := .split 24 0xa2b6a6406051a45061a2a490a9509540a2b6a0659053a6409540a065a421a640a065b264a67142514051615053105210 1 2 (31471957064936) box27773_1_gram23 box27773_1_gram24
private theorem box27773_1_gram22_checked : box27773_1_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram22_run box27773_1_gram22_left_eq box27773_1_gram22_right_eq box27773_1_gram23_checked box27773_1_gram24_checked

private def box27773_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram21_right.bind (run row27773Orientation.signs 32 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a16561a2a261a6216150a2b65043605153414031a6214390905361a2534143909540a2b6b2649043a6214390615043104210a2b6a671405176216021435061505310))).map Grid.toRows)
private def box27773_1_gram25_run0 : Option (Grid 12) := box27773_1_gram25_run0Rows.map Grid.ofRows
private theorem box27773_1_gram25_run0_eq : (box27773_1_gram21_right.bind (run row27773Orientation.signs 32 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a16561a2a261a6216150a2b65043605153414031a6214390905361a2534143909540a2b6b2649043a6214390615043104210a2b6a671405176216021435061505310)) = box27773_1_gram25_run0 := by decide +kernel

private def box27773_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram25_run0.bind (run row27773Orientation.signs 14 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a165))).map Grid.toRows)
private def box27773_1_gram25_run32 : Option (Grid 12) := box27773_1_gram25_run32Rows.map Grid.ofRows
private theorem box27773_1_gram25_run32_eq : (box27773_1_gram25_run0.bind (run row27773Orientation.signs 14 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a165)) = box27773_1_gram25_run32 := by decide +kernel

private theorem box27773_1_gram25_run : box27773_1_gram21_right.bind (run row27773Orientation.signs 46 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a16561a2a261a6216150a2b65043605153414031a6214390905361a2534143909540a2b6b2649043a6214390615043104210a2b6a671405176216021435061505310) = box27773_1_gram25_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a16561a2a261a6216150a2b65043605153414031a6214390905361a2534143909540a2b6b2649043a6214390615043104210a2b6a671405176216021435061505310 box27773_1_gram25_run0_eq (box27773_1_gram25_run32_eq)

def box27773_1_gram25 : Tree 12 := .close 46 0x706276a170a1a7816051a0216150a165a06561a2a281a2616051a16561a2a261a6216150a2b65043605153414031a6214390905361a2534143909540a2b6b2649043a6214390615043104210a2b6a671405176216021435061505310
private theorem box27773_1_gram25_checked : box27773_1_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram25_run (by decide +kernel)

def box27773_1_gram21 : Tree 12 := .split 8 0xa021b2647642a2818271425160214210 0 5 (135135560875757) box27773_1_gram22 box27773_1_gram25
private theorem box27773_1_gram21_checked : box27773_1_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram21_run box27773_1_gram21_left_eq box27773_1_gram21_right_eq box27773_1_gram22_checked box27773_1_gram25_checked

private def box27773_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram20_right.bind (run row27773Orientation.signs 4 0x7642a27142513210))).map Grid.toRows)
private def box27773_1_gram26_run0 : Option (Grid 12) := box27773_1_gram26_run0Rows.map Grid.ofRows
private theorem box27773_1_gram26_run0_eq : (box27773_1_gram20_right.bind (run row27773Orientation.signs 4 0x7642a27142513210)) = box27773_1_gram26_run0 := by decide +kernel

private theorem box27773_1_gram26_run : box27773_1_gram20_right.bind (run row27773Orientation.signs 4 0x7642a27142513210) = box27773_1_gram26_run0 :=
  box27773_1_gram26_run0_eq

private def box27773_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram26_run0 0 0 0 5 (135135560875757) false).map Grid.toRows)
private def box27773_1_gram26_left : Option (Grid 12) := box27773_1_gram26_leftRows.map Grid.ofRows
private theorem box27773_1_gram26_left_eq : splitChild? row27773Orientation.signs box27773_1_gram26_run0 0 0 0 5 (135135560875757) false = box27773_1_gram26_left := by decide +kernel

private def box27773_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram26_run0 0 0 0 5 (135135560875757) true).map Grid.toRows)
private def box27773_1_gram26_right : Option (Grid 12) := box27773_1_gram26_rightRows.map Grid.ofRows
private theorem box27773_1_gram26_right_eq : splitChild? row27773Orientation.signs box27773_1_gram26_run0 0 0 0 5 (135135560875757) true = box27773_1_gram26_right := by decide +kernel

private def box27773_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram26_left.bind (run row27773Orientation.signs 7 0xa265a621a265a671615060525210))).map Grid.toRows)
private def box27773_1_gram27_run0 : Option (Grid 12) := box27773_1_gram27_run0Rows.map Grid.ofRows
private theorem box27773_1_gram27_run0_eq : (box27773_1_gram26_left.bind (run row27773Orientation.signs 7 0xa265a621a265a671615060525210)) = box27773_1_gram27_run0 := by decide +kernel

private theorem box27773_1_gram27_run : box27773_1_gram26_left.bind (run row27773Orientation.signs 7 0xa265a621a265a671615060525210) = box27773_1_gram27_run0 :=
  box27773_1_gram27_run0_eq

private def box27773_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram27_run0 0 0 1 2 (65054402735528) false).map Grid.toRows)
private def box27773_1_gram27_left : Option (Grid 12) := box27773_1_gram27_leftRows.map Grid.ofRows
private theorem box27773_1_gram27_left_eq : splitChild? row27773Orientation.signs box27773_1_gram27_run0 0 0 1 2 (65054402735528) false = box27773_1_gram27_left := by decide +kernel

private def box27773_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram27_run0 0 0 1 2 (65054402735528) true).map Grid.toRows)
private def box27773_1_gram27_right : Option (Grid 12) := box27773_1_gram27_rightRows.map Grid.ofRows
private theorem box27773_1_gram27_right_eq : splitChild? row27773Orientation.signs box27773_1_gram27_run0 0 0 1 2 (65054402735528) true = box27773_1_gram27_right := by decide +kernel

private def box27773_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram27_left.bind (run row27773Orientation.signs 5 0xa1626152a28182715210))).map Grid.toRows)
private def box27773_1_gram28_run0 : Option (Grid 12) := box27773_1_gram28_run0Rows.map Grid.ofRows
private theorem box27773_1_gram28_run0_eq : (box27773_1_gram27_left.bind (run row27773Orientation.signs 5 0xa1626152a28182715210)) = box27773_1_gram28_run0 := by decide +kernel

private theorem box27773_1_gram28_run : box27773_1_gram27_left.bind (run row27773Orientation.signs 5 0xa1626152a28182715210) = box27773_1_gram28_run0 :=
  box27773_1_gram28_run0_eq

def box27773_1_gram28 : Tree 12 := .close 5 0xa1626152a28182715210
private theorem box27773_1_gram28_checked : box27773_1_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram28_run (by decide +kernel)

private def box27773_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram27_right.bind (run row27773Orientation.signs 3 0xa16261525210))).map Grid.toRows)
private def box27773_1_gram29_run0 : Option (Grid 12) := box27773_1_gram29_run0Rows.map Grid.ofRows
private theorem box27773_1_gram29_run0_eq : (box27773_1_gram27_right.bind (run row27773Orientation.signs 3 0xa16261525210)) = box27773_1_gram29_run0 := by decide +kernel

private theorem box27773_1_gram29_run : box27773_1_gram27_right.bind (run row27773Orientation.signs 3 0xa16261525210) = box27773_1_gram29_run0 :=
  box27773_1_gram29_run0_eq

def box27773_1_gram29 : Tree 12 := .close 3 0xa16261525210
private theorem box27773_1_gram29_checked : box27773_1_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram29_run (by decide +kernel)

def box27773_1_gram27 : Tree 12 := .split 7 0xa265a621a265a671615060525210 1 2 (65054402735528) box27773_1_gram28 box27773_1_gram29
private theorem box27773_1_gram27_checked : box27773_1_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram27_run box27773_1_gram27_left_eq box27773_1_gram27_right_eq box27773_1_gram28_checked box27773_1_gram29_checked

private def box27773_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram26_right.bind (run row27773Orientation.signs 32 0x21742164427371a261a27382a18282a1a27182714231a721439021a8a2655243904353414231a621439061504310a26590536052a6716051405143506150954053105210))).map Grid.toRows)
private def box27773_1_gram30_run0 : Option (Grid 12) := box27773_1_gram30_run0Rows.map Grid.ofRows
private theorem box27773_1_gram30_run0_eq : (box27773_1_gram26_right.bind (run row27773Orientation.signs 32 0x21742164427371a261a27382a18282a1a27182714231a721439021a8a2655243904353414231a621439061504310a26590536052a6716051405143506150954053105210)) = box27773_1_gram30_run0 := by decide +kernel

private def box27773_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram30_run0.bind (run row27773Orientation.signs 2 0x21742164))).map Grid.toRows)
private def box27773_1_gram30_run32 : Option (Grid 12) := box27773_1_gram30_run32Rows.map Grid.ofRows
private theorem box27773_1_gram30_run32_eq : (box27773_1_gram30_run0.bind (run row27773Orientation.signs 2 0x21742164)) = box27773_1_gram30_run32 := by decide +kernel

private theorem box27773_1_gram30_run : box27773_1_gram26_right.bind (run row27773Orientation.signs 34 0x21742164427371a261a27382a18282a1a27182714231a721439021a8a2655243904353414231a621439061504310a26590536052a6716051405143506150954053105210) = box27773_1_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 2 0x21742164427371a261a27382a18282a1a27182714231a721439021a8a2655243904353414231a621439061504310a26590536052a6716051405143506150954053105210 box27773_1_gram30_run0_eq (box27773_1_gram30_run32_eq)

def box27773_1_gram30 : Tree 12 := .close 34 0x21742164427371a261a27382a18282a1a27182714231a721439021a8a2655243904353414231a621439061504310a26590536052a6716051405143506150954053105210
private theorem box27773_1_gram30_checked : box27773_1_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram30_run (by decide +kernel)

def box27773_1_gram26 : Tree 12 := .split 4 0x7642a27142513210 0 5 (135135560875757) box27773_1_gram27 box27773_1_gram30
private theorem box27773_1_gram26_checked : box27773_1_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram26_run box27773_1_gram26_left_eq box27773_1_gram26_right_eq box27773_1_gram27_checked box27773_1_gram30_checked

def box27773_1_gram20 : Tree 12 := .split 1 0x4051 1 2 (48263179900232) box27773_1_gram21 box27773_1_gram26
private theorem box27773_1_gram20_checked : box27773_1_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram20_run box27773_1_gram20_left_eq box27773_1_gram20_right_eq box27773_1_gram21_checked box27773_1_gram26_checked

private def box27773_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram19_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_1_gram31_run0 : Option (Grid 12) := box27773_1_gram31_run0Rows.map Grid.ofRows
private theorem box27773_1_gram31_run0_eq : (box27773_1_gram19_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_1_gram31_run0 := by decide +kernel

private theorem box27773_1_gram31_run : box27773_1_gram19_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_1_gram31_run0 :=
  box27773_1_gram31_run0_eq

private def box27773_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram31_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box27773_1_gram31_left : Option (Grid 12) := box27773_1_gram31_leftRows.map Grid.ofRows
private theorem box27773_1_gram31_left_eq : splitChild? row27773Orientation.signs box27773_1_gram31_run0 0 0 1 2 (48263179900232) false = box27773_1_gram31_left := by decide +kernel

private def box27773_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram31_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box27773_1_gram31_right : Option (Grid 12) := box27773_1_gram31_rightRows.map Grid.ofRows
private theorem box27773_1_gram31_right_eq : splitChild? row27773Orientation.signs box27773_1_gram31_run0 0 0 1 2 (48263179900232) true = box27773_1_gram31_right := by decide +kernel

private theorem box27773_1_gram32_run : box27773_1_gram31_left.bind (run row27773Orientation.signs 0 0x0) = box27773_1_gram31_left :=
  run_from_zero row27773Orientation.signs 0 box27773_1_gram31_left

private def box27773_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram31_left 0 0 0 5 (181396356926838) false).map Grid.toRows)
private def box27773_1_gram32_left : Option (Grid 12) := box27773_1_gram32_leftRows.map Grid.ofRows
private theorem box27773_1_gram32_left_eq : splitChild? row27773Orientation.signs box27773_1_gram31_left 0 0 0 5 (181396356926838) false = box27773_1_gram32_left := by decide +kernel

private def box27773_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_1_gram31_left 0 0 0 5 (181396356926838) true).map Grid.toRows)
private def box27773_1_gram32_right : Option (Grid 12) := box27773_1_gram32_rightRows.map Grid.ofRows
private theorem box27773_1_gram32_right_eq : splitChild? row27773Orientation.signs box27773_1_gram31_left 0 0 0 5 (181396356926838) true = box27773_1_gram32_right := by decide +kernel

private def box27773_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram32_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_1_gram33_run0 : Option (Grid 12) := box27773_1_gram33_run0Rows.map Grid.ofRows
private theorem box27773_1_gram33_run0_eq : (box27773_1_gram32_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_1_gram33_run0 := by decide +kernel

private theorem box27773_1_gram33_run : box27773_1_gram32_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_1_gram33_run0 :=
  box27773_1_gram33_run0_eq

def box27773_1_gram33 : Tree 12 := .close 3 0x304143505310
private theorem box27773_1_gram33_checked : box27773_1_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27773_1_gram33_run (by decide +kernel)

private def box27773_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram32_right.bind (run row27773Orientation.signs 3 0x543143505340))).map Grid.toRows)
private def box27773_1_gram34_run0 : Option (Grid 12) := box27773_1_gram34_run0Rows.map Grid.ofRows
private theorem box27773_1_gram34_run0_eq : (box27773_1_gram32_right.bind (run row27773Orientation.signs 3 0x543143505340)) = box27773_1_gram34_run0 := by decide +kernel

private theorem box27773_1_gram34_run : box27773_1_gram32_right.bind (run row27773Orientation.signs 3 0x543143505340) = box27773_1_gram34_run0 :=
  box27773_1_gram34_run0_eq

def box27773_1_gram34 : Tree 12 := .close 3 0x543143505340
private theorem box27773_1_gram34_checked : box27773_1_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram34_run (by decide +kernel)

def box27773_1_gram32 : Tree 12 := .split 0 0x0 0 5 (181396356926838) box27773_1_gram33 box27773_1_gram34
private theorem box27773_1_gram32_checked : box27773_1_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram32_run box27773_1_gram32_left_eq box27773_1_gram32_right_eq box27773_1_gram33_checked box27773_1_gram34_checked

private def box27773_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram31_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_1_gram35_run0 : Option (Grid 12) := box27773_1_gram35_run0Rows.map Grid.ofRows
private theorem box27773_1_gram35_run0_eq : (box27773_1_gram31_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_1_gram35_run0 := by decide +kernel

private theorem box27773_1_gram35_run : box27773_1_gram31_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_1_gram35_run0 :=
  box27773_1_gram35_run0_eq

def box27773_1_gram35 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_1_gram35_checked : box27773_1_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram35_run (by decide +kernel)

def box27773_1_gram31 : Tree 12 := .split 2 0x43904051 1 2 (48263179900232) box27773_1_gram32 box27773_1_gram35
private theorem box27773_1_gram31_checked : box27773_1_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram31_run box27773_1_gram31_left_eq box27773_1_gram31_right_eq box27773_1_gram32_checked box27773_1_gram35_checked

def box27773_1_gram19 : Tree 12 := .split 2 0xa2878271 0 5 (158265958901298) box27773_1_gram20 box27773_1_gram31
private theorem box27773_1_gram19_checked : box27773_1_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27773_1_gram19_run box27773_1_gram19_left_eq box27773_1_gram19_right_eq box27773_1_gram20_checked box27773_1_gram31_checked

private def box27773_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram18_right.bind (run row27773Orientation.signs 32 0x618286726172813286a182a18231a6212130321086a576a5a1756175a26575328132a281a6718571524182317621732121305210321061527642853275328271a251524173215021213052103210))).map Grid.toRows)
private def box27773_1_gram36_run0 : Option (Grid 12) := box27773_1_gram36_run0Rows.map Grid.ofRows
private theorem box27773_1_gram36_run0_eq : (box27773_1_gram18_right.bind (run row27773Orientation.signs 32 0x618286726172813286a182a18231a6212130321086a576a5a1756175a26575328132a281a6718571524182317621732121305210321061527642853275328271a251524173215021213052103210)) = box27773_1_gram36_run0 := by decide +kernel

private def box27773_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_1_gram36_run0.bind (run row27773Orientation.signs 7 0x618286726172813286a182a18231))).map Grid.toRows)
private def box27773_1_gram36_run32 : Option (Grid 12) := box27773_1_gram36_run32Rows.map Grid.ofRows
private theorem box27773_1_gram36_run32_eq : (box27773_1_gram36_run0.bind (run row27773Orientation.signs 7 0x618286726172813286a182a18231)) = box27773_1_gram36_run32 := by decide +kernel

private theorem box27773_1_gram36_run : box27773_1_gram18_right.bind (run row27773Orientation.signs 39 0x618286726172813286a182a18231a6212130321086a576a5a1756175a26575328132a281a6718571524182317621732121305210321061527642853275328271a251524173215021213052103210) = box27773_1_gram36_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0x618286726172813286a182a18231a6212130321086a576a5a1756175a26575328132a281a6718571524182317621732121305210321061527642853275328271a251524173215021213052103210 box27773_1_gram36_run0_eq (box27773_1_gram36_run32_eq)

def box27773_1_gram36 : Tree 12 := .close 39 0x618286726172813286a182a18231a6212130321086a576a5a1756175a26575328132a281a6718571524182317621732121305210321061527642853275328271a251524173215021213052103210
private theorem box27773_1_gram36_checked : box27773_1_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box27773_1_gram36_run (by decide +kernel)

def box27773_1_gram18 : Tree 12 := .split 0 0x0 1 2 (81845625570824) box27773_1_gram19 box27773_1_gram36
private theorem box27773_1_gram18_checked : box27773_1_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_1_gram18_run box27773_1_gram18_left_eq box27773_1_gram18_right_eq box27773_1_gram19_checked box27773_1_gram36_checked

def box27773_1_gram0 : Tree 12 := .split 5 0x21303210a78192402130 0 5 (112005162850217) box27773_1_gram1 box27773_1_gram18
private theorem box27773_1_gram0_checked : box27773_1_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_1_start = true :=
  Tree.checkToFrom_split_eq box27773_1_gram0_run box27773_1_gram0_left_eq box27773_1_gram0_right_eq box27773_1_gram1_checked box27773_1_gram18_checked

def box27773_1 : CoherenceTree 12 := .box box27773_1_gram0

theorem box27773_1_checked : box27773_1.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27773_1_gram0)
    box27773_1_start_eq box27773_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
