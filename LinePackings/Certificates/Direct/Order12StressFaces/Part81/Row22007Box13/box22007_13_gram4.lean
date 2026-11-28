module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds

/-! # Gram checks for row 22007 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram3_left.bind (run row22007Orientation.signs 32 0x42764051542174604276405154315421432174604276215340515421532150217460321021534051543154215321432132104276215350217460321021535321))).map Grid.toRows)
private def box22007_13_gram4_run0 : Option (Grid 12) := box22007_13_gram4_run0Rows.map Grid.ofRows
private theorem box22007_13_gram4_run0_eq : (box22007_13_gram3_left.bind (run row22007Orientation.signs 32 0x42764051542174604276405154315421432174604276215340515421532150217460321021534051543154215321432132104276215350217460321021535321)) = box22007_13_gram4_run0 := by decide +kernel

private theorem box22007_13_gram4_run : box22007_13_gram3_left.bind (run row22007Orientation.signs 32 0x42764051542174604276405154315421432174604276215340515421532150217460321021534051543154215321432132104276215350217460321021535321) = box22007_13_gram4_run0 :=
  box22007_13_gram4_run0_eq

private def box22007_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram4_run0 0 0 0 7 (149268203445023) false).map Grid.toRows)
private def box22007_13_gram4_left : Option (Grid 12) := box22007_13_gram4_leftRows.map Grid.ofRows
private theorem box22007_13_gram4_left_eq : splitChild? row22007Orientation.signs box22007_13_gram4_run0 0 0 0 7 (149268203445023) false = box22007_13_gram4_left := by decide +kernel

private def box22007_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram4_run0 0 0 0 7 (149268203445023) true).map Grid.toRows)
private def box22007_13_gram4_right : Option (Grid 12) := box22007_13_gram4_rightRows.map Grid.ofRows
private theorem box22007_13_gram4_right_eq : splitChild? row22007Orientation.signs box22007_13_gram4_run0 0 0 0 7 (149268203445023) true = box22007_13_gram4_right := by decide +kernel

private def box22007_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram4_left.bind (run row22007Orientation.signs 27 0x647074604076706460724051542121405410427670644051542174605410427640515431542174604310427640766072405154217460))).map Grid.toRows)
private def box22007_13_gram5_run0 : Option (Grid 12) := box22007_13_gram5_run0Rows.map Grid.ofRows
private theorem box22007_13_gram5_run0_eq : (box22007_13_gram4_left.bind (run row22007Orientation.signs 27 0x647074604076706460724051542121405410427670644051542174605410427640515431542174604310427640766072405154217460)) = box22007_13_gram5_run0 := by decide +kernel

private theorem box22007_13_gram5_run : box22007_13_gram4_left.bind (run row22007Orientation.signs 27 0x647074604076706460724051542121405410427670644051542174605410427640515431542174604310427640766072405154217460) = box22007_13_gram5_run0 :=
  box22007_13_gram5_run0_eq

def box22007_13_gram5 : Tree 12 := .close 27 0x647074604076706460724051542121405410427670644051542174605410427640515431542174604310427640766072405154217460
private theorem box22007_13_gram5_checked : box22007_13_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram5_run (by decide +kernel)

private def box22007_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram4_right.bind (run row22007Orientation.signs 5 0x65408653405154216072))).map Grid.toRows)
private def box22007_13_gram6_run0 : Option (Grid 12) := box22007_13_gram6_run0Rows.map Grid.ofRows
private theorem box22007_13_gram6_run0_eq : (box22007_13_gram4_right.bind (run row22007Orientation.signs 5 0x65408653405154216072)) = box22007_13_gram6_run0 := by decide +kernel

private theorem box22007_13_gram6_run : box22007_13_gram4_right.bind (run row22007Orientation.signs 5 0x65408653405154216072) = box22007_13_gram6_run0 :=
  box22007_13_gram6_run0_eq

private def box22007_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram6_run0 0 0 1 2 (71632725084858) false).map Grid.toRows)
private def box22007_13_gram6_left : Option (Grid 12) := box22007_13_gram6_leftRows.map Grid.ofRows
private theorem box22007_13_gram6_left_eq : splitChild? row22007Orientation.signs box22007_13_gram6_run0 0 0 1 2 (71632725084858) false = box22007_13_gram6_left := by decide +kernel

private def box22007_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram6_run0 0 0 1 2 (71632725084858) true).map Grid.toRows)
private def box22007_13_gram6_right : Option (Grid 12) := box22007_13_gram6_rightRows.map Grid.ofRows
private theorem box22007_13_gram6_right_eq : splitChild? row22007Orientation.signs box22007_13_gram6_run0 0 0 1 2 (71632725084858) true = box22007_13_gram6_right := by decide +kernel

private def box22007_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram6_left.bind (run row22007Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box22007_13_gram7_run0 : Option (Grid 12) := box22007_13_gram7_run0Rows.map Grid.ofRows
private theorem box22007_13_gram7_run0_eq : (box22007_13_gram6_left.bind (run row22007Orientation.signs 2 0x10323251)) = box22007_13_gram7_run0 := by decide +kernel

private theorem box22007_13_gram7_run : box22007_13_gram6_left.bind (run row22007Orientation.signs 2 0x10323251) = box22007_13_gram7_run0 :=
  box22007_13_gram7_run0_eq

def box22007_13_gram7 : Tree 12 := .close 2 0x10323251
private theorem box22007_13_gram7_checked : box22007_13_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram7_run (by decide +kernel)

private def box22007_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram6_right.bind (run row22007Orientation.signs 8 0xa674a764746040515421652050213210))).map Grid.toRows)
private def box22007_13_gram8_run0 : Option (Grid 12) := box22007_13_gram8_run0Rows.map Grid.ofRows
private theorem box22007_13_gram8_run0_eq : (box22007_13_gram6_right.bind (run row22007Orientation.signs 8 0xa674a764746040515421652050213210)) = box22007_13_gram8_run0 := by decide +kernel

private theorem box22007_13_gram8_run : box22007_13_gram6_right.bind (run row22007Orientation.signs 8 0xa674a764746040515421652050213210) = box22007_13_gram8_run0 :=
  box22007_13_gram8_run0_eq

private def box22007_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram8_run0 0 0 0 7 (159216833843448) false).map Grid.toRows)
private def box22007_13_gram8_left : Option (Grid 12) := box22007_13_gram8_leftRows.map Grid.ofRows
private theorem box22007_13_gram8_left_eq : splitChild? row22007Orientation.signs box22007_13_gram8_run0 0 0 0 7 (159216833843448) false = box22007_13_gram8_left := by decide +kernel

private def box22007_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram8_run0 0 0 0 7 (159216833843448) true).map Grid.toRows)
private def box22007_13_gram8_right : Option (Grid 12) := box22007_13_gram8_rightRows.map Grid.ofRows
private theorem box22007_13_gram8_right_eq : splitChild? row22007Orientation.signs box22007_13_gram8_run0 0 0 0 7 (159216833843448) true = box22007_13_gram8_right := by decide +kernel

private def box22007_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram8_left.bind (run row22007Orientation.signs 32 0xa08642767460a640a086904380328671827140515421432171646142431042769460746040515421427690437460406240515421432194606520612042768675a674a764a06490436172607285714321946074607120))).map Grid.toRows)
private def box22007_13_gram9_run0 : Option (Grid 12) := box22007_13_gram9_run0Rows.map Grid.ofRows
private theorem box22007_13_gram9_run0_eq : (box22007_13_gram8_left.bind (run row22007Orientation.signs 32 0xa08642767460a640a086904380328671827140515421432171646142431042769460746040515421427690437460406240515421432194606520612042768675a674a764a06490436172607285714321946074607120)) = box22007_13_gram9_run0 := by decide +kernel

private def box22007_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram9_run0.bind (run row22007Orientation.signs 11 0xa08642767460a640a086904380328671827140515421))).map Grid.toRows)
private def box22007_13_gram9_run32 : Option (Grid 12) := box22007_13_gram9_run32Rows.map Grid.ofRows
private theorem box22007_13_gram9_run32_eq : (box22007_13_gram9_run0.bind (run row22007Orientation.signs 11 0xa08642767460a640a086904380328671827140515421)) = box22007_13_gram9_run32 := by decide +kernel

private theorem box22007_13_gram9_run : box22007_13_gram8_left.bind (run row22007Orientation.signs 43 0xa08642767460a640a086904380328671827140515421432171646142431042769460746040515421427690437460406240515421432194606520612042768675a674a764a06490436172607285714321946074607120) = box22007_13_gram9_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xa08642767460a640a086904380328671827140515421432171646142431042769460746040515421427690437460406240515421432194606520612042768675a674a764a06490436172607285714321946074607120 box22007_13_gram9_run0_eq (box22007_13_gram9_run32_eq)

private def box22007_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram9_run32 0 0 1 2 (79130168042798) false).map Grid.toRows)
private def box22007_13_gram9_left : Option (Grid 12) := box22007_13_gram9_leftRows.map Grid.ofRows
private theorem box22007_13_gram9_left_eq : splitChild? row22007Orientation.signs box22007_13_gram9_run32 0 0 1 2 (79130168042798) false = box22007_13_gram9_left := by decide +kernel

private def box22007_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram9_run32 0 0 1 2 (79130168042798) true).map Grid.toRows)
private def box22007_13_gram9_right : Option (Grid 12) := box22007_13_gram9_rightRows.map Grid.ofRows
private theorem box22007_13_gram9_right_eq : splitChild? row22007Orientation.signs box22007_13_gram9_run32 0 0 1 2 (79130168042798) true = box22007_13_gram9_right := by decide +kernel

private def box22007_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram9_left.bind (run row22007Orientation.signs 32 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b065904385327532803282714051542173214321946074604260a940a64075206520a086b695867571649573954390436172853275328132b0328032827140516541542173215321432150219760a640712061203210))).map Grid.toRows)
private def box22007_13_gram10_run0 : Option (Grid 12) := box22007_13_gram10_run0Rows.map Grid.ofRows
private theorem box22007_13_gram10_run0_eq : (box22007_13_gram9_left.bind (run row22007Orientation.signs 32 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b065904385327532803282714051542173214321946074604260a940a64075206520a086b695867571649573954390436172853275328132b0328032827140516541542173215321432150219760a640712061203210)) = box22007_13_gram10_run0 := by decide +kernel

private def box22007_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram10_run0.bind (run row22007Orientation.signs 23 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b0659043853275328032827140515421732143219460))).map Grid.toRows)
private def box22007_13_gram10_run32 : Option (Grid 12) := box22007_13_gram10_run32Rows.map Grid.ofRows
private theorem box22007_13_gram10_run32_eq : (box22007_13_gram10_run0.bind (run row22007Orientation.signs 23 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b0659043853275328032827140515421732143219460)) = box22007_13_gram10_run32 := by decide +kernel

private theorem box22007_13_gram10_run : box22007_13_gram9_left.bind (run row22007Orientation.signs 55 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b065904385327532803282714051542173214321946074604260a940a64075206520a086b695867571649573954390436172853275328132b0328032827140516541542173215321432150219760a640712061203210) = box22007_13_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 23 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b065904385327532803282714051542173214321946074604260a940a64075206520a086b695867571649573954390436172853275328132b0328032827140516541542173215321432150219760a640712061203210 box22007_13_gram10_run0_eq (box22007_13_gram10_run32_eq)

def box22007_13_gram10 : Tree 12 := .close 55 0xb065b09490434321b4a0b690b4909460a0b9a08642768675b065904385327532803282714051542173214321946074604260a940a64075206520a086b695867571649573954390436172853275328132b0328032827140516541542173215321432150219760a640712061203210
private theorem box22007_13_gram10_checked : box22007_13_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram10_run (by decide +kernel)

private def box22007_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram9_right.bind (run row22007Orientation.signs 5 0x42104062421040515421))).map Grid.toRows)
private def box22007_13_gram11_run0 : Option (Grid 12) := box22007_13_gram11_run0Rows.map Grid.ofRows
private theorem box22007_13_gram11_run0_eq : (box22007_13_gram9_right.bind (run row22007Orientation.signs 5 0x42104062421040515421)) = box22007_13_gram11_run0 := by decide +kernel

private theorem box22007_13_gram11_run : box22007_13_gram9_right.bind (run row22007Orientation.signs 5 0x42104062421040515421) = box22007_13_gram11_run0 :=
  box22007_13_gram11_run0_eq

def box22007_13_gram11 : Tree 12 := .close 5 0x42104062421040515421
private theorem box22007_13_gram11_checked : box22007_13_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box22007_13_gram11_run (by decide +kernel)

def box22007_13_gram9 : Tree 12 := .split 43 0xa08642767460a640a086904380328671827140515421432171646142431042769460746040515421427690437460406240515421432194606520612042768675a674a764a06490436172607285714321946074607120 1 2 (79130168042798) box22007_13_gram10 box22007_13_gram11
private theorem box22007_13_gram9_checked : box22007_13_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box22007_13_gram9_run box22007_13_gram9_left_eq box22007_13_gram9_right_eq box22007_13_gram10_checked box22007_13_gram11_checked

private def box22007_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram8_right.bind (run row22007Orientation.signs 16 0xa287904340515421432194604276a674a7649043946074606172607282717120))).map Grid.toRows)
private def box22007_13_gram12_run0 : Option (Grid 12) := box22007_13_gram12_run0Rows.map Grid.ofRows
private theorem box22007_13_gram12_run0_eq : (box22007_13_gram8_right.bind (run row22007Orientation.signs 16 0xa287904340515421432194604276a674a7649043946074606172607282717120)) = box22007_13_gram12_run0 := by decide +kernel

private theorem box22007_13_gram12_run : box22007_13_gram8_right.bind (run row22007Orientation.signs 16 0xa287904340515421432194604276a674a7649043946074606172607282717120) = box22007_13_gram12_run0 :=
  box22007_13_gram12_run0_eq

private def box22007_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram12_run0 0 0 1 2 (79130168042798) false).map Grid.toRows)
private def box22007_13_gram12_left : Option (Grid 12) := box22007_13_gram12_leftRows.map Grid.ofRows
private theorem box22007_13_gram12_left_eq : splitChild? row22007Orientation.signs box22007_13_gram12_run0 0 0 1 2 (79130168042798) false = box22007_13_gram12_left := by decide +kernel

private def box22007_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram12_run0 0 0 1 2 (79130168042798) true).map Grid.toRows)
private def box22007_13_gram12_right : Option (Grid 12) := box22007_13_gram12_rightRows.map Grid.ofRows
private theorem box22007_13_gram12_right_eq : splitChild? row22007Orientation.signs box22007_13_gram12_run0 0 0 1 2 (79130168042798) true = box22007_13_gram12_right := by decide +kernel

private def box22007_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram12_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b695867590434051542143219560946074604260a640752065209510a086867591439043a0428532753281328032827140516541542173215321432150219460712061203210))).map Grid.toRows)
private def box22007_13_gram13_run0 : Option (Grid 12) := box22007_13_gram13_run0Rows.map Grid.ofRows
private theorem box22007_13_gram13_run0_eq : (box22007_13_gram12_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b695867590434051542143219560946074604260a640752065209510a086867591439043a0428532753281328032827140516541542173215321432150219460712061203210)) = box22007_13_gram13_run0 := by decide +kernel

private def box22007_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram13_run0.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b69586759043))).map Grid.toRows)
private def box22007_13_gram13_run32 : Option (Grid 12) := box22007_13_gram13_run32Rows.map Grid.ofRows
private theorem box22007_13_gram13_run32_eq : (box22007_13_gram13_run0.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b69586759043)) = box22007_13_gram13_run32 := by decide +kernel

private def box22007_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram13_run32.bind (run row22007Orientation.signs 2 0xb4a0b490))).map Grid.toRows)
private def box22007_13_gram13_run64 : Option (Grid 12) := box22007_13_gram13_run64Rows.map Grid.ofRows
private theorem box22007_13_gram13_run64_eq : (box22007_13_gram13_run32.bind (run row22007Orientation.signs 2 0xb4a0b490)) = box22007_13_gram13_run64 := by decide +kernel

private theorem box22007_13_gram13_run : box22007_13_gram12_left.bind (run row22007Orientation.signs 66 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b695867590434051542143219560946074604260a640752065209510a086867591439043a0428532753281328032827140516541542173215321432150219460712061203210) = box22007_13_gram13_run64 :=
  run_from_eq row22007Orientation.signs 32 34 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b695867590434051542143219560946074604260a640752065209510a086867591439043a0428532753281328032827140516541542173215321432150219460712061203210 box22007_13_gram13_run0_eq (run_from_eq row22007Orientation.signs 32 2 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b69586759043 box22007_13_gram13_run32_eq (box22007_13_gram13_run64_eq))

def box22007_13_gram13 : Tree 12 := .close 66 0xb4a0b4909460a0b9a0868675b065b0a4904385328271405154214321b690b4909460a940a640a0864276b065904340515421432194607460a640a0864276b695867590434051542143219560946074604260a640752065209510a086867591439043a0428532753281328032827140516541542173215321432150219460712061203210
private theorem box22007_13_gram13_checked : box22007_13_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram13_run (by decide +kernel)

private def box22007_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram12_right.bind (run row22007Orientation.signs 32 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a08691439043853281328032867182714051542143219460a640a08642769043813286718271405154214321946074604260a6406520a0869043a0428132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_13_gram14_run0 : Option (Grid 12) := box22007_13_gram14_run0Rows.map Grid.ofRows
private theorem box22007_13_gram14_run0_eq : (box22007_13_gram12_right.bind (run row22007Orientation.signs 32 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a08691439043853281328032867182714051542143219460a640a08642769043813286718271405154214321946074604260a6406520a0869043a0428132803286718271405154215321432150219460712061203210)) = box22007_13_gram14_run0 := by decide +kernel

private def box22007_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram14_run0.bind (run row22007Orientation.signs 31 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a0869143904385328132803286718271405154214321))).map Grid.toRows)
private def box22007_13_gram14_run32 : Option (Grid 12) := box22007_13_gram14_run32Rows.map Grid.ofRows
private theorem box22007_13_gram14_run32_eq : (box22007_13_gram14_run0.bind (run row22007Orientation.signs 31 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a0869143904385328132803286718271405154214321)) = box22007_13_gram14_run32 := by decide +kernel

private theorem box22007_13_gram14_run : box22007_13_gram12_right.bind (run row22007Orientation.signs 63 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a08691439043853281328032867182714051542143219460a640a08642769043813286718271405154214321946074604260a6406520a0869043a0428132803286718271405154215321432150219460712061203210) = box22007_13_gram14_run32 :=
  run_from_eq row22007Orientation.signs 32 31 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a08691439043853281328032867182714051542143219460a640a08642769043813286718271405154214321946074604260a6406520a0869043a0428132803286718271405154215321432150219460712061203210 box22007_13_gram14_run0_eq (box22007_13_gram14_run32_eq)

private def box22007_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram14_run32 0 0 0 7 (164191149042660) false).map Grid.toRows)
private def box22007_13_gram14_left : Option (Grid 12) := box22007_13_gram14_leftRows.map Grid.ofRows
private theorem box22007_13_gram14_left_eq : splitChild? row22007Orientation.signs box22007_13_gram14_run32 0 0 0 7 (164191149042660) false = box22007_13_gram14_left := by decide +kernel

private def box22007_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram14_run32 0 0 0 7 (164191149042660) true).map Grid.toRows)
private def box22007_13_gram14_right : Option (Grid 12) := box22007_13_gram14_rightRows.map Grid.ofRows
private theorem box22007_13_gram14_right_eq : splitChild? row22007Orientation.signs box22007_13_gram14_run32 0 0 0 7 (164191149042660) true = box22007_13_gram14_right := by decide +kernel

private def box22007_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram14_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a05490438072b05281328671827140515421432194607460a64065206120a5b9a0864276b695b265957360727532813286718271732197607460a940a64071209510))).map Grid.toRows)
private def box22007_13_gram15_run0 : Option (Grid 12) := box22007_13_gram15_run0Rows.map Grid.ofRows
private theorem box22007_13_gram15_run0_eq : (box22007_13_gram14_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a05490438072b05281328671827140515421432194607460a64065206120a5b9a0864276b695b265957360727532813286718271732197607460a940a64071209510)) = box22007_13_gram15_run0 := by decide +kernel

private def box22007_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram15_run0.bind (run row22007Orientation.signs 15 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a054))).map Grid.toRows)
private def box22007_13_gram15_run32 : Option (Grid 12) := box22007_13_gram15_run32Rows.map Grid.ofRows
private theorem box22007_13_gram15_run32_eq : (box22007_13_gram15_run0.bind (run row22007Orientation.signs 15 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a054)) = box22007_13_gram15_run32 := by decide +kernel

private theorem box22007_13_gram15_run : box22007_13_gram14_left.bind (run row22007Orientation.signs 47 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a05490438072b05281328671827140515421432194607460a64065206120a5b9a0864276b695b265957360727532813286718271732197607460a940a64071209510) = box22007_13_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 15 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a05490438072b05281328671827140515421432194607460a64065206120a5b9a0864276b695b265957360727532813286718271732197607460a940a64071209510 box22007_13_gram15_run0_eq (box22007_13_gram15_run32_eq)

def box22007_13_gram15 : Tree 12 := .close 47 0xa0b9a086b065904386714321b6909460a940a640a0864276b0657164a05490438072b05281328671827140515421432194607460a64065206120a5b9a0864276b695b265957360727532813286718271732197607460a940a64071209510
private theorem box22007_13_gram15_checked : box22007_13_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram15_run (by decide +kernel)

private def box22007_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram14_right.bind (run row22007Orientation.signs 32 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a64095baa5b9a586a0864276b065a0549043b0528532813286718271956094607460a940a64065206120a5b9a086b695b26560728671b6909560a940a64071209510))).map Grid.toRows)
private def box22007_13_gram16_run0 : Option (Grid 12) := box22007_13_gram16_run0Rows.map Grid.ofRows
private theorem box22007_13_gram16_run0_eq : (box22007_13_gram14_right.bind (run row22007Orientation.signs 32 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a64095baa5b9a586a0864276b065a0549043b0528532813286718271956094607460a940a64065206120a5b9a086b695b26560728671b6909560a940a64071209510)) = box22007_13_gram16_run0 := by decide +kernel

private def box22007_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram16_run0.bind (run row22007Orientation.signs 23 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a640))).map Grid.toRows)
private def box22007_13_gram16_run32 : Option (Grid 12) := box22007_13_gram16_run32Rows.map Grid.ofRows
private theorem box22007_13_gram16_run32_eq : (box22007_13_gram16_run0.bind (run row22007Orientation.signs 23 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a640)) = box22007_13_gram16_run32 := by decide +kernel

private theorem box22007_13_gram16_run : box22007_13_gram14_right.bind (run row22007Orientation.signs 55 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a64095baa5b9a586a0864276b065a0549043b0528532813286718271956094607460a940a64065206120a5b9a086b695b26560728671b6909560a940a64071209510) = box22007_13_gram16_run32 :=
  run_from_eq row22007Orientation.signs 32 23 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a64095baa5b9a586a0864276b065a0549043b0528532813286718271956094607460a940a64065206120a5b9a086b695b26560728671b6909560a940a64071209510 box22007_13_gram16_run0_eq (box22007_13_gram16_run32_eq)

def box22007_13_gram16 : Tree 12 := .close 55 0xb065b0949043b4a0b690b4909460b0a9a086a9b5b065a0659043807286718271405154214321b6909460a940a64095baa5b9a586a0864276b065a0549043b0528532813286718271956094607460a940a64065206120a5b9a086b695b26560728671b6909560a940a64071209510
private theorem box22007_13_gram16_checked : box22007_13_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box22007_13_gram16_run (by decide +kernel)

def box22007_13_gram14 : Tree 12 := .split 63 0xa05491439043405154214321a5b9a586a0864276b065803286718271956094607460a940a6409510a08691439043853281328032867182714051542143219460a640a08642769043813286718271405154214321946074604260a6406520a0869043a0428132803286718271405154215321432150219460712061203210 0 7 (164191149042660) box22007_13_gram15 box22007_13_gram16
private theorem box22007_13_gram14_checked : box22007_13_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram14_run box22007_13_gram14_left_eq box22007_13_gram14_right_eq box22007_13_gram15_checked box22007_13_gram16_checked

def box22007_13_gram12 : Tree 12 := .split 16 0xa287904340515421432194604276a674a7649043946074606172607282717120 1 2 (79130168042798) box22007_13_gram13 box22007_13_gram14
private theorem box22007_13_gram12_checked : box22007_13_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram12_run box22007_13_gram12_left_eq box22007_13_gram12_right_eq box22007_13_gram13_checked box22007_13_gram14_checked

def box22007_13_gram8 : Tree 12 := .split 8 0xa674a764746040515421652050213210 0 7 (159216833843448) box22007_13_gram9 box22007_13_gram12
private theorem box22007_13_gram8_checked : box22007_13_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram8_run box22007_13_gram8_left_eq box22007_13_gram8_right_eq box22007_13_gram9_checked box22007_13_gram12_checked

def box22007_13_gram6 : Tree 12 := .split 5 0x65408653405154216072 1 2 (71632725084858) box22007_13_gram7 box22007_13_gram8
private theorem box22007_13_gram6_checked : box22007_13_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_13_gram6_run box22007_13_gram6_left_eq box22007_13_gram6_right_eq box22007_13_gram7_checked box22007_13_gram8_checked

def box22007_13_gram4 : Tree 12 := .split 32 0x42764051542174604276405154315421432174604276215340515421532150217460321021534051543154215321432132104276215350217460321021535321 0 7 (149268203445023) box22007_13_gram5 box22007_13_gram6
theorem box22007_13_gram4_checked : box22007_13_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_13_gram4_run box22007_13_gram4_left_eq box22007_13_gram4_right_eq box22007_13_gram5_checked box22007_13_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
