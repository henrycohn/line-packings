module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02.Bounds

/-! # Gram checks for row 22007 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram4_left.bind (run row22007Orientation.signs 9 0x742021536543543232515321432150213210))).map Grid.toRows)
private def box22007_2_gram5_run0 : Option (Grid 12) := box22007_2_gram5_run0Rows.map Grid.ofRows
private theorem box22007_2_gram5_run0_eq : (box22007_2_gram4_left.bind (run row22007Orientation.signs 9 0x742021536543543232515321432150213210)) = box22007_2_gram5_run0 := by decide +kernel

private theorem box22007_2_gram5_run : box22007_2_gram4_left.bind (run row22007Orientation.signs 9 0x742021536543543232515321432150213210) = box22007_2_gram5_run0 :=
  box22007_2_gram5_run0_eq

private def box22007_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram5_run0 0 0 0 7 (179205482899601) false).map Grid.toRows)
private def box22007_2_gram5_left : Option (Grid 12) := box22007_2_gram5_leftRows.map Grid.ofRows
private theorem box22007_2_gram5_left_eq : splitChild? row22007Orientation.signs box22007_2_gram5_run0 0 0 0 7 (179205482899601) false = box22007_2_gram5_left := by decide +kernel

private def box22007_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram5_run0 0 0 0 7 (179205482899601) true).map Grid.toRows)
private def box22007_2_gram5_right : Option (Grid 12) := box22007_2_gram5_rightRows.map Grid.ofRows
private theorem box22007_2_gram5_right_eq : splitChild? row22007Orientation.signs box22007_2_gram5_run0 0 0 0 7 (179205482899601) true = box22007_2_gram5_right := by decide +kernel

private def box22007_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram5_left.bind (run row22007Orientation.signs 16 0x4276904394607460904340519460904354324276946074606520617260727120))).map Grid.toRows)
private def box22007_2_gram6_run0 : Option (Grid 12) := box22007_2_gram6_run0Rows.map Grid.ofRows
private theorem box22007_2_gram6_run0_eq : (box22007_2_gram5_left.bind (run row22007Orientation.signs 16 0x4276904394607460904340519460904354324276946074606520617260727120)) = box22007_2_gram6_run0 := by decide +kernel

private theorem box22007_2_gram6_run : box22007_2_gram5_left.bind (run row22007Orientation.signs 16 0x4276904394607460904340519460904354324276946074606520617260727120) = box22007_2_gram6_run0 :=
  box22007_2_gram6_run0_eq

private def box22007_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram6_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box22007_2_gram6_left : Option (Grid 12) := box22007_2_gram6_leftRows.map Grid.ofRows
private theorem box22007_2_gram6_left_eq : splitChild? row22007Orientation.signs box22007_2_gram6_run0 0 0 1 2 (62454279551934) false = box22007_2_gram6_left := by decide +kernel

private def box22007_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram6_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box22007_2_gram6_right : Option (Grid 12) := box22007_2_gram6_rightRows.map Grid.ofRows
private theorem box22007_2_gram6_right_eq : splitChild? row22007Orientation.signs box22007_2_gram6_run0 0 0 1 2 (62454279551934) true = box22007_2_gram6_right := by decide +kernel

private def box22007_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram6_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b03280328271405154315421732153214321502195609460426021307520652071203210b6958675a3542153954390438672657285327532543281328271435132514051543154217321532143215021956094607120))).map Grid.toRows)
private def box22007_2_gram7_run0 : Option (Grid 12) := box22007_2_gram7_run0Rows.map Grid.ofRows
private theorem box22007_2_gram7_run0_eq : (box22007_2_gram6_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b03280328271405154315421732153214321502195609460426021307520652071203210b6958675a3542153954390438672657285327532543281328271435132514051543154217321532143215021956094607120)) = box22007_2_gram7_run0 := by decide +kernel

private def box22007_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram7_run0.bind (run row22007Orientation.signs 26 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b0328032827140515431542173215321432150219560))).map Grid.toRows)
private def box22007_2_gram7_run32 : Option (Grid 12) := box22007_2_gram7_run32Rows.map Grid.ofRows
private theorem box22007_2_gram7_run32_eq : (box22007_2_gram7_run0.bind (run row22007Orientation.signs 26 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b0328032827140515431542173215321432150219560)) = box22007_2_gram7_run32 := by decide +kernel

private theorem box22007_2_gram7_run : box22007_2_gram6_left.bind (run row22007Orientation.signs 58 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b03280328271405154315421732153214321502195609460426021307520652071203210b6958675a3542153954390438672657285327532543281328271435132514051543154217321532143215021956094607120) = box22007_2_gram7_run32 :=
  run_from_eq row22007Orientation.signs 32 26 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b03280328271405154315421732153214321502195609460426021307520652071203210b6958675a3542153954390438672657285327532543281328271435132514051543154217321532143215021956094607120 box22007_2_gram7_run0_eq (box22007_2_gram7_run32_eq)

def box22007_2_gram7 : Tree 12 := .close 58 0xb4a0b4909460a086b0958675b065a684a083805395439043853275328432b03280328271405154315421732153214321502195609460426021307520652071203210b6958675a3542153954390438672657285327532543281328271435132514051543154217321532143215021956094607120
private theorem box22007_2_gram7_checked : box22007_2_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram7_run (by decide +kernel)

private def box22007_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram6_right.bind (run row22007Orientation.signs 32 0x4276716490436172946074607164617254324051542142767164904361724321946074607164904361724051542142767164617274607164617240515421427671646172946074607164904361724051542142767164617274607164617240515421427671646172746071648672827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_2_gram8_run0 : Option (Grid 12) := box22007_2_gram8_run0Rows.map Grid.ofRows
private theorem box22007_2_gram8_run0_eq : (box22007_2_gram6_right.bind (run row22007Orientation.signs 32 0x4276716490436172946074607164617254324051542142767164904361724321946074607164904361724051542142767164617274607164617240515421427671646172946074607164904361724051542142767164617274607164617240515421427671646172746071648672827140515421532143215021712061203210)) = box22007_2_gram8_run0 := by decide +kernel

private def box22007_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram8_run0.bind (run row22007Orientation.signs 32 0x42767164904361729460746071646172543240515421427671649043617243219460746071649043617240515421427671646172746071646172405154214276))).map Grid.toRows)
private def box22007_2_gram8_run32 : Option (Grid 12) := box22007_2_gram8_run32Rows.map Grid.ofRows
private theorem box22007_2_gram8_run32_eq : (box22007_2_gram8_run0.bind (run row22007Orientation.signs 32 0x42767164904361729460746071646172543240515421427671649043617243219460746071649043617240515421427671646172746071646172405154214276)) = box22007_2_gram8_run32 := by decide +kernel

private theorem box22007_2_gram8_run : box22007_2_gram6_right.bind (run row22007Orientation.signs 64 0x4276716490436172946074607164617254324051542142767164904361724321946074607164904361724051542142767164617274607164617240515421427671646172946074607164904361724051542142767164617274607164617240515421427671646172746071648672827140515421532143215021712061203210) = box22007_2_gram8_run32 :=
  run_from_eq row22007Orientation.signs 32 32 0x4276716490436172946074607164617254324051542142767164904361724321946074607164904361724051542142767164617274607164617240515421427671646172946074607164904361724051542142767164617274607164617240515421427671646172746071648672827140515421532143215021712061203210 box22007_2_gram8_run0_eq (box22007_2_gram8_run32_eq)

private def box22007_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram8_run32 0 0 0 7 (166360128919746) false).map Grid.toRows)
private def box22007_2_gram8_left : Option (Grid 12) := box22007_2_gram8_leftRows.map Grid.ofRows
private theorem box22007_2_gram8_left_eq : splitChild? row22007Orientation.signs box22007_2_gram8_run32 0 0 0 7 (166360128919746) false = box22007_2_gram8_left := by decide +kernel

private def box22007_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram8_run32 0 0 0 7 (166360128919746) true).map Grid.toRows)
private def box22007_2_gram8_right : Option (Grid 12) := box22007_2_gram8_rightRows.map Grid.ofRows
private theorem box22007_2_gram8_right_eq : splitChild? row22007Orientation.signs box22007_2_gram8_run32 0 0 0 7 (166360128919746) true = box22007_2_gram8_right := by decide +kernel

private def box22007_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram8_left.bind (run row22007Orientation.signs 32 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a1548493617240628532843254328132987186718271405195416541542143219760956094607460426091406140a287a58640768675a674a764716491739143904361726072853275328271405165415421732143219760946074607120))).map Grid.toRows)
private def box22007_2_gram9_run0 : Option (Grid 12) := box22007_2_gram9_run0Rows.map Grid.ofRows
private theorem box22007_2_gram9_run0_eq : (box22007_2_gram8_left.bind (run row22007Orientation.signs 32 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a1548493617240628532843254328132987186718271405195416541542143219760956094607460426091406140a287a58640768675a674a764716491739143904361726072853275328271405165415421732143219760946074607120)) = box22007_2_gram9_run0 := by decide +kernel

private def box22007_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram9_run0.bind (run row22007Orientation.signs 32 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a15484936172406285328432543281329871867182714051954165415421))).map Grid.toRows)
private def box22007_2_gram9_run32 : Option (Grid 12) := box22007_2_gram9_run32Rows.map Grid.ofRows
private theorem box22007_2_gram9_run32_eq : (box22007_2_gram9_run0.bind (run row22007Orientation.signs 32 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a15484936172406285328432543281329871867182714051954165415421)) = box22007_2_gram9_run32 := by decide +kernel

private def box22007_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram9_run32.bind (run row22007Orientation.signs 1 0xa283))).map Grid.toRows)
private def box22007_2_gram9_run64 : Option (Grid 12) := box22007_2_gram9_run64Rows.map Grid.ofRows
private theorem box22007_2_gram9_run64_eq : (box22007_2_gram9_run32.bind (run row22007Orientation.signs 1 0xa283)) = box22007_2_gram9_run64 := by decide +kernel

private theorem box22007_2_gram9_run : box22007_2_gram8_left.bind (run row22007Orientation.signs 65 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a1548493617240628532843254328132987186718271405195416541542143219760956094607460426091406140a287a58640768675a674a764716491739143904361726072853275328271405165415421732143219760946074607120) = box22007_2_gram9_run64 :=
  run_from_eq row22007Orientation.signs 32 33 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a1548493617240628532843254328132987186718271405195416541542143219760956094607460426091406140a287a58640768675a674a764716491739143904361726072853275328271405165415421732143219760946074607120 box22007_2_gram9_run0_eq (run_from_eq row22007Orientation.signs 32 1 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a15484936172406285328432543281329871867182714051954165415421 box22007_2_gram9_run32_eq (box22007_2_gram9_run64_eq))

def box22007_2_gram9 : Tree 12 := .close 65 0xa283a253a382a3428271a251426043104210a5b9a586a186a9b5a284a974a674a7647164a1548493617240628532843254328132987186718271405195416541542143219760956094607460426091406140a287a58640768675a674a764716491739143904361726072853275328271405165415421732143219760946074607120
private theorem box22007_2_gram9_checked : box22007_2_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram9_run (by decide +kernel)

private def box22007_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram8_right.bind (run row22007Orientation.signs 32 0x807686b5b685b8a48493853284329871867182718021b690b49097609460b06591439043b052813282714051542143214276b695b265716481328271956094607460652061209510914360727120))).map Grid.toRows)
private def box22007_2_gram10_run0 : Option (Grid 12) := box22007_2_gram10_run0Rows.map Grid.ofRows
private theorem box22007_2_gram10_run0_eq : (box22007_2_gram8_right.bind (run row22007Orientation.signs 32 0x807686b5b685b8a48493853284329871867182718021b690b49097609460b06591439043b052813282714051542143214276b695b265716481328271956094607460652061209510914360727120)) = box22007_2_gram10_run0 := by decide +kernel

private def box22007_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram10_run0.bind (run row22007Orientation.signs 7 0x807686b5b685b8a4849385328432))).map Grid.toRows)
private def box22007_2_gram10_run32 : Option (Grid 12) := box22007_2_gram10_run32Rows.map Grid.ofRows
private theorem box22007_2_gram10_run32_eq : (box22007_2_gram10_run0.bind (run row22007Orientation.signs 7 0x807686b5b685b8a4849385328432)) = box22007_2_gram10_run32 := by decide +kernel

private theorem box22007_2_gram10_run : box22007_2_gram8_right.bind (run row22007Orientation.signs 39 0x807686b5b685b8a48493853284329871867182718021b690b49097609460b06591439043b052813282714051542143214276b695b265716481328271956094607460652061209510914360727120) = box22007_2_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 7 0x807686b5b685b8a48493853284329871867182718021b690b49097609460b06591439043b052813282714051542143214276b695b265716481328271956094607460652061209510914360727120 box22007_2_gram10_run0_eq (box22007_2_gram10_run32_eq)

def box22007_2_gram10 : Tree 12 := .close 39 0x807686b5b685b8a48493853284329871867182718021b690b49097609460b06591439043b052813282714051542143214276b695b265716481328271956094607460652061209510914360727120
private theorem box22007_2_gram10_checked : box22007_2_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box22007_2_gram10_run (by decide +kernel)

def box22007_2_gram8 : Tree 12 := .split 64 0x4276716490436172946074607164617254324051542142767164904361724321946074607164904361724051542142767164617274607164617240515421427671646172946074607164904361724051542142767164617274607164617240515421427671646172746071648672827140515421532143215021712061203210 0 7 (166360128919746) box22007_2_gram9 box22007_2_gram10
private theorem box22007_2_gram8_checked : box22007_2_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_2_gram8_run box22007_2_gram8_left_eq box22007_2_gram8_right_eq box22007_2_gram9_checked box22007_2_gram10_checked

def box22007_2_gram6 : Tree 12 := .split 16 0x4276904394607460904340519460904354324276946074606520617260727120 1 2 (62454279551934) box22007_2_gram7 box22007_2_gram8
private theorem box22007_2_gram6_checked : box22007_2_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_2_gram6_run box22007_2_gram6_left_eq box22007_2_gram6_right_eq box22007_2_gram7_checked box22007_2_gram8_checked

private def box22007_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram5_right.bind (run row22007Orientation.signs 5 0x86726072813282717120))).map Grid.toRows)
private def box22007_2_gram11_run0 : Option (Grid 12) := box22007_2_gram11_run0Rows.map Grid.ofRows
private theorem box22007_2_gram11_run0_eq : (box22007_2_gram5_right.bind (run row22007Orientation.signs 5 0x86726072813282717120)) = box22007_2_gram11_run0 := by decide +kernel

private theorem box22007_2_gram11_run : box22007_2_gram5_right.bind (run row22007Orientation.signs 5 0x86726072813282717120) = box22007_2_gram11_run0 :=
  box22007_2_gram11_run0_eq

private def box22007_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram11_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box22007_2_gram11_left : Option (Grid 12) := box22007_2_gram11_leftRows.map Grid.ofRows
private theorem box22007_2_gram11_left_eq : splitChild? row22007Orientation.signs box22007_2_gram11_run0 0 0 1 2 (62454279551934) false = box22007_2_gram11_left := by decide +kernel

private def box22007_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram11_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box22007_2_gram11_right : Option (Grid 12) := box22007_2_gram11_rightRows.map Grid.ofRows
private theorem box22007_2_gram11_right_eq : splitChild? row22007Orientation.signs box22007_2_gram11_run0 0 0 1 2 (62454279551934) true = box22007_2_gram11_right := by decide +kernel

private def box22007_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram11_left.bind (run row22007Orientation.signs 32 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a1546572617285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120))).map Grid.toRows)
private def box22007_2_gram12_run0 : Option (Grid 12) := box22007_2_gram12_run0Rows.map Grid.ofRows
private theorem box22007_2_gram12_run0_eq : (box22007_2_gram11_left.bind (run row22007Orientation.signs 32 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a1546572617285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120)) = box22007_2_gram12_run0 := by decide +kernel

private def box22007_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram12_run0.bind (run row22007Orientation.signs 23 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a154657261728532))).map Grid.toRows)
private def box22007_2_gram12_run32 : Option (Grid 12) := box22007_2_gram12_run32Rows.map Grid.ofRows
private theorem box22007_2_gram12_run32_eq : (box22007_2_gram12_run0.bind (run row22007Orientation.signs 23 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a154657261728532)) = box22007_2_gram12_run32 := by decide +kernel

private theorem box22007_2_gram12_run : box22007_2_gram11_left.bind (run row22007Orientation.signs 55 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a1546572617285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120) = box22007_2_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 23 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a1546572617285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120 box22007_2_gram12_run0_eq (box22007_2_gram12_run32_eq)

def box22007_2_gram12 : Tree 12 := .close 55 0xa182a1428132a28182714251a2412150712054a884a6a586a186a2b5a6858675b265a684a584a1546572617285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120
private theorem box22007_2_gram12_checked : box22007_2_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram12_run (by decide +kernel)

private def box22007_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram11_right.bind (run row22007Orientation.signs 11 0x81324051547674606520753253214321502173203210))).map Grid.toRows)
private def box22007_2_gram13_run0 : Option (Grid 12) := box22007_2_gram13_run0Rows.map Grid.ofRows
private theorem box22007_2_gram13_run0_eq : (box22007_2_gram11_right.bind (run row22007Orientation.signs 11 0x81324051547674606520753253214321502173203210)) = box22007_2_gram13_run0 := by decide +kernel

private theorem box22007_2_gram13_run : box22007_2_gram11_right.bind (run row22007Orientation.signs 11 0x81324051547674606520753253214321502173203210) = box22007_2_gram13_run0 :=
  box22007_2_gram13_run0_eq

private def box22007_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram13_run0 0 0 0 7 (192050836879456) false).map Grid.toRows)
private def box22007_2_gram13_left : Option (Grid 12) := box22007_2_gram13_leftRows.map Grid.ofRows
private theorem box22007_2_gram13_left_eq : splitChild? row22007Orientation.signs box22007_2_gram13_run0 0 0 0 7 (192050836879456) false = box22007_2_gram13_left := by decide +kernel

private def box22007_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram13_run0 0 0 0 7 (192050836879456) true).map Grid.toRows)
private def box22007_2_gram13_right : Option (Grid 12) := box22007_2_gram13_rightRows.map Grid.ofRows
private theorem box22007_2_gram13_right_eq : splitChild? row22007Orientation.signs box22007_2_gram13_run0 0 0 0 7 (192050836879456) true = box22007_2_gram13_right := by decide +kernel

private def box22007_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram13_left.bind (run row22007Orientation.signs 32 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b06590438132827195609460b69590434051542143219560946042769043b052405154214321946074604276b26590434051542143219460746065204276904361726072946074607120))).map Grid.toRows)
private def box22007_2_gram14_run0 : Option (Grid 12) := box22007_2_gram14_run0Rows.map Grid.ofRows
private theorem box22007_2_gram14_run0_eq : (box22007_2_gram13_left.bind (run row22007Orientation.signs 32 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b06590438132827195609460b69590434051542143219560946042769043b052405154214321946074604276b26590434051542143219460746065204276904361726072946074607120)) = box22007_2_gram14_run0 := by decide +kernel

private def box22007_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram14_run0.bind (run row22007Orientation.signs 23 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b0659043813282719560))).map Grid.toRows)
private def box22007_2_gram14_run32 : Option (Grid 12) := box22007_2_gram14_run32Rows.map Grid.ofRows
private theorem box22007_2_gram14_run32_eq : (box22007_2_gram14_run0.bind (run row22007Orientation.signs 23 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b0659043813282719560)) = box22007_2_gram14_run32 := by decide +kernel

private theorem box22007_2_gram14_run : box22007_2_gram13_left.bind (run row22007Orientation.signs 55 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b06590438132827195609460b69590434051542143219560946042769043b052405154214321946074604276b26590434051542143219460746065204276904361726072946074607120) = box22007_2_gram14_run32 :=
  run_from_eq row22007Orientation.signs 32 23 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b06590438132827195609460b69590434051542143219560946042769043b052405154214321946074604276b26590434051542143219460746065204276904361726072946074607120 box22007_2_gram14_run0_eq (box22007_2_gram14_run32_eq)

def box22007_2_gram14 : Tree 12 := .close 55 0xb865b8a48532843286718271b690b490b4a8b865b06585328432813286718271b690b695b06590438132827195609460b69590434051542143219560946042769043b052405154214321946074604276b26590434051542143219460746065204276904361726072946074607120
private theorem box22007_2_gram14_checked : box22007_2_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram14_run (by decide +kernel)

private def box22007_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram13_right.bind (run row22007Orientation.signs 32 0xa253a24343a2a382a3428271a253a243a38281328271a321a2b5a28381328271a586a1868675b265a684618285328432813282714321652042768675617260728532753281328271745173217120))).map Grid.toRows)
private def box22007_2_gram15_run0 : Option (Grid 12) := box22007_2_gram15_run0Rows.map Grid.ofRows
private theorem box22007_2_gram15_run0_eq : (box22007_2_gram13_right.bind (run row22007Orientation.signs 32 0xa253a24343a2a382a3428271a253a243a38281328271a321a2b5a28381328271a586a1868675b265a684618285328432813282714321652042768675617260728532753281328271745173217120)) = box22007_2_gram15_run0 := by decide +kernel

private def box22007_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram15_run0.bind (run row22007Orientation.signs 7 0xa253a24343a2a382a3428271a253))).map Grid.toRows)
private def box22007_2_gram15_run32 : Option (Grid 12) := box22007_2_gram15_run32Rows.map Grid.ofRows
private theorem box22007_2_gram15_run32_eq : (box22007_2_gram15_run0.bind (run row22007Orientation.signs 7 0xa253a24343a2a382a3428271a253)) = box22007_2_gram15_run32 := by decide +kernel

private theorem box22007_2_gram15_run : box22007_2_gram13_right.bind (run row22007Orientation.signs 39 0xa253a24343a2a382a3428271a253a243a38281328271a321a2b5a28381328271a586a1868675b265a684618285328432813282714321652042768675617260728532753281328271745173217120) = box22007_2_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 7 0xa253a24343a2a382a3428271a253a243a38281328271a321a2b5a28381328271a586a1868675b265a684618285328432813282714321652042768675617260728532753281328271745173217120 box22007_2_gram15_run0_eq (box22007_2_gram15_run32_eq)

def box22007_2_gram15 : Tree 12 := .close 39 0xa253a24343a2a382a3428271a253a243a38281328271a321a2b5a28381328271a586a1868675b265a684618285328432813282714321652042768675617260728532753281328271745173217120
private theorem box22007_2_gram15_checked : box22007_2_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box22007_2_gram15_run (by decide +kernel)

def box22007_2_gram13 : Tree 12 := .split 11 0x81324051547674606520753253214321502173203210 0 7 (192050836879456) box22007_2_gram14 box22007_2_gram15
private theorem box22007_2_gram13_checked : box22007_2_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box22007_2_gram13_run box22007_2_gram13_left_eq box22007_2_gram13_right_eq box22007_2_gram14_checked box22007_2_gram15_checked

def box22007_2_gram11 : Tree 12 := .split 5 0x86726072813282717120 1 2 (62454279551934) box22007_2_gram12 box22007_2_gram13
private theorem box22007_2_gram11_checked : box22007_2_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_2_gram11_run box22007_2_gram11_left_eq box22007_2_gram11_right_eq box22007_2_gram12_checked box22007_2_gram13_checked

def box22007_2_gram5 : Tree 12 := .split 9 0x742021536543543232515321432150213210 0 7 (179205482899601) box22007_2_gram6 box22007_2_gram11
theorem box22007_2_gram5_checked : box22007_2_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_2_gram5_run box22007_2_gram5_left_eq box22007_2_gram5_right_eq box22007_2_gram6_checked box22007_2_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
