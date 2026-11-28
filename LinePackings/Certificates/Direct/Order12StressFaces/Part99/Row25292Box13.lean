module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box25292_13_start : Option (Grid 12) := box25292_13_startRows.map Grid.ofRows
private theorem box25292_13_start_eq : (some (angleStart row25292Pattern row25292Cuts (208590549928640, 208959985835573))) = box25292_13_start := by decide +kernel

private def box25292_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_start.bind (run row25292Orientation.signs 7 0x8073985390539043876176317531))).map Grid.toRows)
private def box25292_13_gram0_run0 : Option (Grid 12) := box25292_13_gram0_run0Rows.map Grid.ofRows
private theorem box25292_13_gram0_run0_eq : (box25292_13_start.bind (run row25292Orientation.signs 7 0x8073985390539043876176317531)) = box25292_13_gram0_run0 := by decide +kernel

private theorem box25292_13_gram0_run : box25292_13_start.bind (run row25292Orientation.signs 7 0x8073985390539043876176317531) = box25292_13_gram0_run0 :=
  box25292_13_gram0_run0_eq

private def box25292_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram0_run0 0 0 0 9 (-48936278458249) false).map Grid.toRows)
private def box25292_13_gram0_left : Option (Grid 12) := box25292_13_gram0_leftRows.map Grid.ofRows
private theorem box25292_13_gram0_left_eq : splitChild? row25292Orientation.signs box25292_13_gram0_run0 0 0 0 9 (-48936278458249) false = box25292_13_gram0_left := by decide +kernel

private def box25292_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram0_run0 0 0 0 9 (-48936278458249) true).map Grid.toRows)
private def box25292_13_gram0_right : Option (Grid 12) := box25292_13_gram0_rightRows.map Grid.ofRows
private theorem box25292_13_gram0_right_eq : splitChild? row25292Orientation.signs box25292_13_gram0_run0 0 0 0 9 (-48936278458249) true = box25292_13_gram0_right := by decide +kernel

private def box25292_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram0_left.bind (run row25292Orientation.signs 22 0x4231321082712130327132102130321032712130321032712130321032712130321098643271549096402130))).map Grid.toRows)
private def box25292_13_gram1_run0 : Option (Grid 12) := box25292_13_gram1_run0Rows.map Grid.ofRows
private theorem box25292_13_gram1_run0_eq : (box25292_13_gram0_left.bind (run row25292Orientation.signs 22 0x4231321082712130327132102130321032712130321032712130321032712130321098643271549096402130)) = box25292_13_gram1_run0 := by decide +kernel

private theorem box25292_13_gram1_run : box25292_13_gram0_left.bind (run row25292Orientation.signs 22 0x4231321082712130327132102130321032712130321032712130321032712130321098643271549096402130) = box25292_13_gram1_run0 :=
  box25292_13_gram1_run0_eq

private def box25292_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram1_run0 0 0 2 4 (-84514536904165) false).map Grid.toRows)
private def box25292_13_gram1_left : Option (Grid 12) := box25292_13_gram1_leftRows.map Grid.ofRows
private theorem box25292_13_gram1_left_eq : splitChild? row25292Orientation.signs box25292_13_gram1_run0 0 0 2 4 (-84514536904165) false = box25292_13_gram1_left := by decide +kernel

private def box25292_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram1_run0 0 0 2 4 (-84514536904165) true).map Grid.toRows)
private def box25292_13_gram1_right : Option (Grid 12) := box25292_13_gram1_rightRows.map Grid.ofRows
private theorem box25292_13_gram1_right_eq : splitChild? row25292Orientation.signs box25292_13_gram1_run0 0 0 2 4 (-84514536904165) true = box25292_13_gram1_right := by decide +kernel

private def box25292_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram1_left.bind (run row25292Orientation.signs 10 0x4276826176212130b07232712130b27492403240))).map Grid.toRows)
private def box25292_13_gram2_run0 : Option (Grid 12) := box25292_13_gram2_run0Rows.map Grid.ofRows
private theorem box25292_13_gram2_run0_eq : (box25292_13_gram1_left.bind (run row25292Orientation.signs 10 0x4276826176212130b07232712130b27492403240)) = box25292_13_gram2_run0 := by decide +kernel

private theorem box25292_13_gram2_run : box25292_13_gram1_left.bind (run row25292Orientation.signs 10 0x4276826176212130b07232712130b27492403240) = box25292_13_gram2_run0 :=
  box25292_13_gram2_run0_eq

private def box25292_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram2_run0 0 0 0 9 (-91153317125492) false).map Grid.toRows)
private def box25292_13_gram2_left : Option (Grid 12) := box25292_13_gram2_leftRows.map Grid.ofRows
private theorem box25292_13_gram2_left_eq : splitChild? row25292Orientation.signs box25292_13_gram2_run0 0 0 0 9 (-91153317125492) false = box25292_13_gram2_left := by decide +kernel

private def box25292_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram2_run0 0 0 0 9 (-91153317125492) true).map Grid.toRows)
private def box25292_13_gram2_right : Option (Grid 12) := box25292_13_gram2_rightRows.map Grid.ofRows
private theorem box25292_13_gram2_right_eq : splitChild? row25292Orientation.signs box25292_13_gram2_run0 0 0 0 9 (-91153317125492) true = box25292_13_gram2_right := by decide +kernel

private def box25292_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280964091409830))).map Grid.toRows)
private def box25292_13_gram3_run0 : Option (Grid 12) := box25292_13_gram3_run0Rows.map Grid.ofRows
private theorem box25292_13_gram3_run0_eq : (box25292_13_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280964091409830)) = box25292_13_gram3_run0 := by decide +kernel

private theorem box25292_13_gram3_run : box25292_13_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280964091409830) = box25292_13_gram3_run0 :=
  box25292_13_gram3_run0_eq

def box25292_13_gram3 : Tree 12 := .close 11 0x90729271972071949783709297619280964091409830
private theorem box25292_13_gram3_checked : box25292_13_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box25292_13_gram3_run (by decide +kernel)

private def box25292_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram2_right.bind (run row25292Orientation.signs 4 0xb190914091309340))).map Grid.toRows)
private def box25292_13_gram4_run0 : Option (Grid 12) := box25292_13_gram4_run0Rows.map Grid.ofRows
private theorem box25292_13_gram4_run0_eq : (box25292_13_gram2_right.bind (run row25292Orientation.signs 4 0xb190914091309340)) = box25292_13_gram4_run0 := by decide +kernel

private theorem box25292_13_gram4_run : box25292_13_gram2_right.bind (run row25292Orientation.signs 4 0xb190914091309340) = box25292_13_gram4_run0 :=
  box25292_13_gram4_run0_eq

private def box25292_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram4_run0 0 0 2 4 (-106798091502522) false).map Grid.toRows)
private def box25292_13_gram4_left : Option (Grid 12) := box25292_13_gram4_leftRows.map Grid.ofRows
private theorem box25292_13_gram4_left_eq : splitChild? row25292Orientation.signs box25292_13_gram4_run0 0 0 2 4 (-106798091502522) false = box25292_13_gram4_left := by decide +kernel

private def box25292_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram4_run0 0 0 2 4 (-106798091502522) true).map Grid.toRows)
private def box25292_13_gram4_right : Option (Grid 12) := box25292_13_gram4_rightRows.map Grid.ofRows
private theorem box25292_13_gram4_right_eq : splitChild? row25292Orientation.signs box25292_13_gram4_run0 0 0 2 4 (-106798091502522) true = box25292_13_gram4_right := by decide +kernel

private def box25292_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram4_left.bind (run row25292Orientation.signs 32 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b69461742174607492645293b692b1729642b57176219640427665746174217460749264b1729642754192317621964042765294b274617421746074746276427142704274213240))).map Grid.toRows)
private def box25292_13_gram5_run0 : Option (Grid 12) := box25292_13_gram5_run0Rows.map Grid.ofRows
private theorem box25292_13_gram5_run0_eq : (box25292_13_gram4_left.bind (run row25292Orientation.signs 32 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b69461742174607492645293b692b1729642b57176219640427665746174217460749264b1729642754192317621964042765294b274617421746074746276427142704274213240)) = box25292_13_gram5_run0 := by decide +kernel

private def box25292_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram5_run0.bind (run row25292Orientation.signs 21 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b694617421746074))).map Grid.toRows)
private def box25292_13_gram5_run32 : Option (Grid 12) := box25292_13_gram5_run32Rows.map Grid.ofRows
private theorem box25292_13_gram5_run32_eq : (box25292_13_gram5_run0.bind (run row25292Orientation.signs 21 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b694617421746074)) = box25292_13_gram5_run32 := by decide +kernel

private theorem box25292_13_gram5_run : box25292_13_gram4_left.bind (run row25292Orientation.signs 53 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b69461742174607492645293b692b1729642b57176219640427665746174217460749264b1729642754192317621964042765294b274617421746074746276427142704274213240) = box25292_13_gram5_run32 :=
  run_from_eq row25292Orientation.signs 32 21 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b69461742174607492645293b692b1729642b57176219640427665746174217460749264b1729642754192317621964042765294b274617421746074746276427142704274213240 box25292_13_gram5_run0_eq (box25292_13_gram5_run32_eq)

def box25292_13_gram5 : Tree 12 := .close 53 0xb271b261b62121b7b195b6946194b692b17296429142b5616521964021404276b195b69461742174607492645293b692b1729642b57176219640427665746174217460749264b1729642754192317621964042765294b274617421746074746276427142704274213240
private theorem box25292_13_gram5_checked : box25292_13_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_13_gram5_run (by decide +kernel)

private def box25292_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram4_right.bind (run row25292Orientation.signs 16 0x9320321090829341928098408240982084209142804284329241823132402140))).map Grid.toRows)
private def box25292_13_gram6_run0 : Option (Grid 12) := box25292_13_gram6_run0Rows.map Grid.ofRows
private theorem box25292_13_gram6_run0_eq : (box25292_13_gram4_right.bind (run row25292Orientation.signs 16 0x9320321090829341928098408240982084209142804284329241823132402140)) = box25292_13_gram6_run0 := by decide +kernel

private theorem box25292_13_gram6_run : box25292_13_gram4_right.bind (run row25292Orientation.signs 16 0x9320321090829341928098408240982084209142804284329241823132402140) = box25292_13_gram6_run0 :=
  box25292_13_gram6_run0_eq

def box25292_13_gram6 : Tree 12 := .close 16 0x9320321090829341928098408240982084209142804284329241823132402140
private theorem box25292_13_gram6_checked : box25292_13_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_13_gram6_run (by decide +kernel)

def box25292_13_gram4 : Tree 12 := .split 4 0xb190914091309340 2 4 (-106798091502522) box25292_13_gram5 box25292_13_gram6
private theorem box25292_13_gram4_checked : box25292_13_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box25292_13_gram4_run box25292_13_gram4_left_eq box25292_13_gram4_right_eq box25292_13_gram5_checked box25292_13_gram6_checked

def box25292_13_gram2 : Tree 12 := .split 10 0x4276826176212130b07232712130b27492403240 0 9 (-91153317125492) box25292_13_gram3 box25292_13_gram4
private theorem box25292_13_gram2_checked : box25292_13_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box25292_13_gram2_run box25292_13_gram2_left_eq box25292_13_gram2_right_eq box25292_13_gram3_checked box25292_13_gram4_checked

private def box25292_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420))).map Grid.toRows)
private def box25292_13_gram7_run0 : Option (Grid 12) := box25292_13_gram7_run0Rows.map Grid.ofRows
private theorem box25292_13_gram7_run0_eq : (box25292_13_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420)) = box25292_13_gram7_run0 := by decide +kernel

private theorem box25292_13_gram7_run : box25292_13_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420) = box25292_13_gram7_run0 :=
  box25292_13_gram7_run0_eq

def box25292_13_gram7 : Tree 12 := .close 7 0x4032328132414280824021408420
private theorem box25292_13_gram7_checked : box25292_13_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box25292_13_gram7_run (by decide +kernel)

def box25292_13_gram1 : Tree 12 := .split 22 0x4231321082712130327132102130321032712130321032712130321032712130321098643271549096402130 2 4 (-84514536904165) box25292_13_gram2 box25292_13_gram7
private theorem box25292_13_gram1_checked : box25292_13_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_13_gram1_run box25292_13_gram1_left_eq box25292_13_gram1_right_eq box25292_13_gram2_checked box25292_13_gram7_checked

private def box25292_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram0_right.bind (run row25292Orientation.signs 23 0x42313210213032712130321021303210827132712130321032712130321032712130327190419180984021303210))).map Grid.toRows)
private def box25292_13_gram8_run0 : Option (Grid 12) := box25292_13_gram8_run0Rows.map Grid.ofRows
private theorem box25292_13_gram8_run0_eq : (box25292_13_gram0_right.bind (run row25292Orientation.signs 23 0x42313210213032712130321021303210827132712130321032712130321032712130327190419180984021303210)) = box25292_13_gram8_run0 := by decide +kernel

private theorem box25292_13_gram8_run : box25292_13_gram0_right.bind (run row25292Orientation.signs 23 0x42313210213032712130321021303210827132712130321032712130321032712130327190419180984021303210) = box25292_13_gram8_run0 :=
  box25292_13_gram8_run0_eq

private def box25292_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram8_run0 0 0 2 4 (-84514536904165) false).map Grid.toRows)
private def box25292_13_gram8_left : Option (Grid 12) := box25292_13_gram8_leftRows.map Grid.ofRows
private theorem box25292_13_gram8_left_eq : splitChild? row25292Orientation.signs box25292_13_gram8_run0 0 0 2 4 (-84514536904165) false = box25292_13_gram8_left := by decide +kernel

private def box25292_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram8_run0 0 0 2 4 (-84514536904165) true).map Grid.toRows)
private def box25292_13_gram8_right : Option (Grid 12) := box25292_13_gram8_rightRows.map Grid.ofRows
private theorem box25292_13_gram8_right_eq : splitChild? row25292Orientation.signs box25292_13_gram8_run0 0 0 2 4 (-84514536904165) true = box25292_13_gram8_right := by decide +kernel

private def box25292_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram8_left.bind (run row25292Orientation.signs 4 0x76212130b2743240))).map Grid.toRows)
private def box25292_13_gram9_run0 : Option (Grid 12) := box25292_13_gram9_run0Rows.map Grid.ofRows
private theorem box25292_13_gram9_run0_eq : (box25292_13_gram8_left.bind (run row25292Orientation.signs 4 0x76212130b2743240)) = box25292_13_gram9_run0 := by decide +kernel

private theorem box25292_13_gram9_run : box25292_13_gram8_left.bind (run row25292Orientation.signs 4 0x76212130b2743240) = box25292_13_gram9_run0 :=
  box25292_13_gram9_run0_eq

private def box25292_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram9_run0 0 0 0 9 (-7141163798465) false).map Grid.toRows)
private def box25292_13_gram9_left : Option (Grid 12) := box25292_13_gram9_leftRows.map Grid.ofRows
private theorem box25292_13_gram9_left_eq : splitChild? row25292Orientation.signs box25292_13_gram9_run0 0 0 0 9 (-7141163798465) false = box25292_13_gram9_left := by decide +kernel

private def box25292_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram9_run0 0 0 0 9 (-7141163798465) true).map Grid.toRows)
private def box25292_13_gram9_right : Option (Grid 12) := box25292_13_gram9_rightRows.map Grid.ofRows
private theorem box25292_13_gram9_right_eq : splitChild? row25292Orientation.signs box25292_13_gram9_run0 0 0 0 9 (-7141163798465) true = box25292_13_gram9_right := by decide +kernel

private def box25292_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram9_left.bind (run row25292Orientation.signs 5 0x54905041509354919140))).map Grid.toRows)
private def box25292_13_gram10_run0 : Option (Grid 12) := box25292_13_gram10_run0Rows.map Grid.ofRows
private theorem box25292_13_gram10_run0_eq : (box25292_13_gram9_left.bind (run row25292Orientation.signs 5 0x54905041509354919140)) = box25292_13_gram10_run0 := by decide +kernel

private theorem box25292_13_gram10_run : box25292_13_gram9_left.bind (run row25292Orientation.signs 5 0x54905041509354919140) = box25292_13_gram10_run0 :=
  box25292_13_gram10_run0_eq

private def box25292_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram10_run0 0 0 2 4 (-106798091502522) false).map Grid.toRows)
private def box25292_13_gram10_left : Option (Grid 12) := box25292_13_gram10_leftRows.map Grid.ofRows
private theorem box25292_13_gram10_left_eq : splitChild? row25292Orientation.signs box25292_13_gram10_run0 0 0 2 4 (-106798091502522) false = box25292_13_gram10_left := by decide +kernel

private def box25292_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram10_run0 0 0 2 4 (-106798091502522) true).map Grid.toRows)
private def box25292_13_gram10_right : Option (Grid 12) := box25292_13_gram10_rightRows.map Grid.ofRows
private theorem box25292_13_gram10_right_eq : splitChild? row25292Orientation.signs box25292_13_gram10_run0 0 0 2 4 (-106798091502522) true = box25292_13_gram10_right := by decide +kernel

private def box25292_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram10_left.bind (run row25292Orientation.signs 30 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b490b49761742174b072974176214276b27461742174746271427042))).map Grid.toRows)
private def box25292_13_gram11_run0 : Option (Grid 12) := box25292_13_gram11_run0Rows.map Grid.ofRows
private theorem box25292_13_gram11_run0_eq : (box25292_13_gram10_left.bind (run row25292Orientation.signs 30 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b490b49761742174b072974176214276b27461742174746271427042)) = box25292_13_gram11_run0 := by decide +kernel

private theorem box25292_13_gram11_run : box25292_13_gram10_left.bind (run row25292Orientation.signs 30 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b490b49761742174b072974176214276b27461742174746271427042) = box25292_13_gram11_run0 :=
  box25292_13_gram11_run0_eq

def box25292_13_gram11 : Tree 12 := .close 30 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b490b49761742174b072974176214276b27461742174746271427042
private theorem box25292_13_gram11_checked : box25292_13_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_13_gram11_run (by decide +kernel)

private def box25292_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram10_right.bind (run row25292Orientation.signs 32 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b490964021303210b4976174978374837183b072604270328721762198409740213084203210813270328240213032106174607474838042823187217621842132402140))).map Grid.toRows)
private def box25292_13_gram12_run0 : Option (Grid 12) := box25292_13_gram12_run0Rows.map Grid.ofRows
private theorem box25292_13_gram12_run0_eq : (box25292_13_gram10_right.bind (run row25292Orientation.signs 32 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b490964021303210b4976174978374837183b072604270328721762198409740213084203210813270328240213032106174607474838042823187217621842132402140)) = box25292_13_gram12_run0 := by decide +kernel

private def box25292_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram12_run0.bind (run row25292Orientation.signs 30 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b4909640))).map Grid.toRows)
private def box25292_13_gram12_run32 : Option (Grid 12) := box25292_13_gram12_run32Rows.map Grid.ofRows
private theorem box25292_13_gram12_run32_eq : (box25292_13_gram12_run0.bind (run row25292Orientation.signs 30 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b4909640)) = box25292_13_gram12_run32 := by decide +kernel

private theorem box25292_13_gram12_run : box25292_13_gram10_right.bind (run row25292Orientation.signs 62 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b490964021303210b4976174978374837183b072604270328721762198409740213084203210813270328240213032106174607474838042823187217621842132402140) = box25292_13_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 30 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b490964021303210b4976174978374837183b072604270328721762198409740213084203210813270328240213032106174607474838042823187217621842132402140 box25292_13_gram12_run0_eq (box25292_13_gram12_run32_eq)

def box25292_13_gram12 : Tree 12 := .close 62 0xb176b195b694b674617474837132b54187217621b4909640b54021303210b176b694b194b6746174b0746042813271327032504142317621b490964021303210b4976174978374837183b072604270328721762198409740213084203210813270328240213032106174607474838042823187217621842132402140
private theorem box25292_13_gram12_checked : box25292_13_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_13_gram12_run (by decide +kernel)

def box25292_13_gram10 : Tree 12 := .split 5 0x54905041509354919140 2 4 (-106798091502522) box25292_13_gram11 box25292_13_gram12
private theorem box25292_13_gram10_checked : box25292_13_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_13_gram10_run box25292_13_gram10_left_eq box25292_13_gram10_right_eq box25292_13_gram11_checked box25292_13_gram12_checked

private def box25292_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140))).map Grid.toRows)
private def box25292_13_gram13_run0 : Option (Grid 12) := box25292_13_gram13_run0Rows.map Grid.ofRows
private theorem box25292_13_gram13_run0_eq : (box25292_13_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140)) = box25292_13_gram13_run0 := by decide +kernel

private theorem box25292_13_gram13_run : box25292_13_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140) = box25292_13_gram13_run0 :=
  box25292_13_gram13_run0_eq

private def box25292_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram13_run0 0 0 2 4 (-106798091502522) false).map Grid.toRows)
private def box25292_13_gram13_left : Option (Grid 12) := box25292_13_gram13_leftRows.map Grid.ofRows
private theorem box25292_13_gram13_left_eq : splitChild? row25292Orientation.signs box25292_13_gram13_run0 0 0 2 4 (-106798091502522) false = box25292_13_gram13_left := by decide +kernel

private def box25292_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_13_gram13_run0 0 0 2 4 (-106798091502522) true).map Grid.toRows)
private def box25292_13_gram13_right : Option (Grid 12) := box25292_13_gram13_rightRows.map Grid.ofRows
private theorem box25292_13_gram13_right_eq : splitChild? row25292Orientation.signs box25292_13_gram13_run0 0 0 2 4 (-106798091502522) true = box25292_13_gram13_right := by decide +kernel

private def box25292_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram13_left.bind (run row25292Orientation.signs 17 0x805185ba50b9b074b890b4909840b540b074b490b497b0729741b274746271427042))).map Grid.toRows)
private def box25292_13_gram14_run0 : Option (Grid 12) := box25292_13_gram14_run0Rows.map Grid.ofRows
private theorem box25292_13_gram14_run0_eq : (box25292_13_gram13_left.bind (run row25292Orientation.signs 17 0x805185ba50b9b074b890b4909840b540b074b490b497b0729741b274746271427042)) = box25292_13_gram14_run0 := by decide +kernel

private theorem box25292_13_gram14_run : box25292_13_gram13_left.bind (run row25292Orientation.signs 17 0x805185ba50b9b074b890b4909840b540b074b490b497b0729741b274746271427042) = box25292_13_gram14_run0 :=
  box25292_13_gram14_run0_eq

def box25292_13_gram14 : Tree 12 := .close 17 0x805185ba50b9b074b890b4909840b540b074b490b497b0729741b274746271427042
private theorem box25292_13_gram14_checked : box25292_13_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box25292_13_gram14_run (by decide +kernel)

private def box25292_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram13_right.bind (run row25292Orientation.signs 32 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b497978371838073b0727032a08187217621b8909840213084203210a18561747483b0728132703287217621852182405230213032106142804284328132823132402140))).map Grid.toRows)
private def box25292_13_gram15_run0 : Option (Grid 12) := box25292_13_gram15_run0Rows.map Grid.ofRows
private theorem box25292_13_gram15_run0_eq : (box25292_13_gram13_right.bind (run row25292Orientation.signs 32 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b497978371838073b0727032a08187217621b8909840213084203210a18561747483b0728132703287217621852182405230213032106142804284328132823132402140)) = box25292_13_gram15_run0 := by decide +kernel

private def box25292_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram15_run0.bind (run row25292Orientation.signs 17 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b4979783))).map Grid.toRows)
private def box25292_13_gram15_run32 : Option (Grid 12) := box25292_13_gram15_run32Rows.map Grid.ofRows
private theorem box25292_13_gram15_run32_eq : (box25292_13_gram15_run0.bind (run row25292Orientation.signs 17 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b4979783)) = box25292_13_gram15_run32 := by decide +kernel

private theorem box25292_13_gram15_run : box25292_13_gram13_right.bind (run row25292Orientation.signs 49 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b497978371838073b0727032a08187217621b8909840213084203210a18561747483b0728132703287217621852182405230213032106142804284328132823132402140) = box25292_13_gram15_run32 :=
  run_from_eq row25292Orientation.signs 32 17 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b497978371838073b0727032a08187217621b8909840213084203210a18561747483b0728132703287217621852182405230213032106142804284328132823132402140 box25292_13_gram15_run0_eq (box25292_13_gram15_run32_eq)

def box25292_13_gram15 : Tree 12 := .close 49 0xb741b490b1a8b0a8b176a195b6746174b0747483b890b490a9809840b0a8b497978371838073b0727032a08187217621b8909840213084203210a18561747483b0728132703287217621852182405230213032106142804284328132823132402140
private theorem box25292_13_gram15_checked : box25292_13_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box25292_13_gram15_run (by decide +kernel)

def box25292_13_gram13 : Tree 12 := .split 11 0x5274a051754150415210549350935491b19093409140 2 4 (-106798091502522) box25292_13_gram14 box25292_13_gram15
private theorem box25292_13_gram13_checked : box25292_13_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box25292_13_gram13_run box25292_13_gram13_left_eq box25292_13_gram13_right_eq box25292_13_gram14_checked box25292_13_gram15_checked

def box25292_13_gram9 : Tree 12 := .split 4 0x76212130b2743240 0 9 (-7141163798465) box25292_13_gram10 box25292_13_gram13
private theorem box25292_13_gram9_checked : box25292_13_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_13_gram9_run box25292_13_gram9_left_eq box25292_13_gram9_right_eq box25292_13_gram10_checked box25292_13_gram13_checked

private def box25292_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_13_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420))).map Grid.toRows)
private def box25292_13_gram16_run0 : Option (Grid 12) := box25292_13_gram16_run0Rows.map Grid.ofRows
private theorem box25292_13_gram16_run0_eq : (box25292_13_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420)) = box25292_13_gram16_run0 := by decide +kernel

private theorem box25292_13_gram16_run : box25292_13_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420) = box25292_13_gram16_run0 :=
  box25292_13_gram16_run0_eq

def box25292_13_gram16 : Tree 12 := .close 7 0x4032328132414280824021408420
private theorem box25292_13_gram16_checked : box25292_13_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_13_gram16_run (by decide +kernel)

def box25292_13_gram8 : Tree 12 := .split 23 0x42313210213032712130321021303210827132712130321032712130321032712130327190419180984021303210 2 4 (-84514536904165) box25292_13_gram9 box25292_13_gram16
private theorem box25292_13_gram8_checked : box25292_13_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_13_gram8_run box25292_13_gram8_left_eq box25292_13_gram8_right_eq box25292_13_gram9_checked box25292_13_gram16_checked

def box25292_13_gram0 : Tree 12 := .split 7 0x8073985390539043876176317531 0 9 (-48936278458249) box25292_13_gram1 box25292_13_gram8
private theorem box25292_13_gram0_checked : box25292_13_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_13_start = true :=
  Tree.checkToFrom_split_eq box25292_13_gram0_run box25292_13_gram0_left_eq box25292_13_gram0_right_eq box25292_13_gram1_checked box25292_13_gram8_checked

def box25292_13 : CoherenceTree 12 := .box box25292_13_gram0

theorem box25292_13_checked : box25292_13.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box25292_13_gram0)
    box25292_13_start_eq box25292_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
