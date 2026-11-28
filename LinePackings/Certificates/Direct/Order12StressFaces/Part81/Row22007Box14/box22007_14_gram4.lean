module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box14.Bounds

/-! # Gram checks for row 22007 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram3_left.bind (run row22007Orientation.signs 30 0x427640515431432174603210215340515421532150213210427621535321746032102153405154315421532143215021321042762153532174603210))).map Grid.toRows)
private def box22007_14_gram4_run0 : Option (Grid 12) := box22007_14_gram4_run0Rows.map Grid.ofRows
private theorem box22007_14_gram4_run0_eq : (box22007_14_gram3_left.bind (run row22007Orientation.signs 30 0x427640515431432174603210215340515421532150213210427621535321746032102153405154315421532143215021321042762153532174603210)) = box22007_14_gram4_run0 := by decide +kernel

private theorem box22007_14_gram4_run : box22007_14_gram3_left.bind (run row22007Orientation.signs 30 0x427640515431432174603210215340515421532150213210427621535321746032102153405154315421532143215021321042762153532174603210) = box22007_14_gram4_run0 :=
  box22007_14_gram4_run0_eq

private def box22007_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram4_run0 0 0 0 7 (149638734621384) false).map Grid.toRows)
private def box22007_14_gram4_left : Option (Grid 12) := box22007_14_gram4_leftRows.map Grid.ofRows
private theorem box22007_14_gram4_left_eq : splitChild? row22007Orientation.signs box22007_14_gram4_run0 0 0 0 7 (149638734621384) false = box22007_14_gram4_left := by decide +kernel

private def box22007_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram4_run0 0 0 0 7 (149638734621384) true).map Grid.toRows)
private def box22007_14_gram4_right : Option (Grid 12) := box22007_14_gram4_rightRows.map Grid.ofRows
private theorem box22007_14_gram4_right_eq : splitChild? row22007Orientation.signs box22007_14_gram4_run0 0 0 0 7 (149638734621384) true = box22007_14_gram4_right := by decide +kernel

private def box22007_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram4_left.bind (run row22007Orientation.signs 32 0x502121404210427640762153607232514051532174602140542054104276407670646072405150417460541070645432435140515431431042765432435140515431542174604310427640515431542174604310427640766072405154217460))).map Grid.toRows)
private def box22007_14_gram5_run0 : Option (Grid 12) := box22007_14_gram5_run0Rows.map Grid.ofRows
private theorem box22007_14_gram5_run0_eq : (box22007_14_gram4_left.bind (run row22007Orientation.signs 32 0x502121404210427640762153607232514051532174602140542054104276407670646072405150417460541070645432435140515431431042765432435140515431542174604310427640515431542174604310427640766072405154217460)) = box22007_14_gram5_run0 := by decide +kernel

private def box22007_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram5_run0.bind (run row22007Orientation.signs 16 0x5021214042104276407621536072325140515321746021405420541042764076))).map Grid.toRows)
private def box22007_14_gram5_run32 : Option (Grid 12) := box22007_14_gram5_run32Rows.map Grid.ofRows
private theorem box22007_14_gram5_run32_eq : (box22007_14_gram5_run0.bind (run row22007Orientation.signs 16 0x5021214042104276407621536072325140515321746021405420541042764076)) = box22007_14_gram5_run32 := by decide +kernel

private theorem box22007_14_gram5_run : box22007_14_gram4_left.bind (run row22007Orientation.signs 48 0x502121404210427640762153607232514051532174602140542054104276407670646072405150417460541070645432435140515431431042765432435140515431542174604310427640515431542174604310427640766072405154217460) = box22007_14_gram5_run32 :=
  run_from_eq row22007Orientation.signs 32 16 0x502121404210427640762153607232514051532174602140542054104276407670646072405150417460541070645432435140515431431042765432435140515431542174604310427640515431542174604310427640766072405154217460 box22007_14_gram5_run0_eq (box22007_14_gram5_run32_eq)

def box22007_14_gram5 : Tree 12 := .close 48 0x502121404210427640762153607232514051532174602140542054104276407670646072405150417460541070645432435140515431431042765432435140515431542174604310427640515431542174604310427640766072405154217460
private theorem box22007_14_gram5_checked : box22007_14_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_14_gram5_run (by decide +kernel)

private def box22007_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram4_right.bind (run row22007Orientation.signs 5 0x65424276865374606072))).map Grid.toRows)
private def box22007_14_gram6_run0 : Option (Grid 12) := box22007_14_gram6_run0Rows.map Grid.ofRows
private theorem box22007_14_gram6_run0_eq : (box22007_14_gram4_right.bind (run row22007Orientation.signs 5 0x65424276865374606072)) = box22007_14_gram6_run0 := by decide +kernel

private theorem box22007_14_gram6_run : box22007_14_gram4_right.bind (run row22007Orientation.signs 5 0x65424276865374606072) = box22007_14_gram6_run0 :=
  box22007_14_gram6_run0_eq

private def box22007_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram6_run0 0 0 1 2 (72483387270385) false).map Grid.toRows)
private def box22007_14_gram6_left : Option (Grid 12) := box22007_14_gram6_leftRows.map Grid.ofRows
private theorem box22007_14_gram6_left_eq : splitChild? row22007Orientation.signs box22007_14_gram6_run0 0 0 1 2 (72483387270385) false = box22007_14_gram6_left := by decide +kernel

private def box22007_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram6_run0 0 0 1 2 (72483387270385) true).map Grid.toRows)
private def box22007_14_gram6_right : Option (Grid 12) := box22007_14_gram6_rightRows.map Grid.ofRows
private theorem box22007_14_gram6_right_eq : splitChild? row22007Orientation.signs box22007_14_gram6_run0 0 0 1 2 (72483387270385) true = box22007_14_gram6_right := by decide +kernel

private def box22007_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram6_left.bind (run row22007Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box22007_14_gram7_run0 : Option (Grid 12) := box22007_14_gram7_run0Rows.map Grid.ofRows
private theorem box22007_14_gram7_run0_eq : (box22007_14_gram6_left.bind (run row22007Orientation.signs 2 0x10323251)) = box22007_14_gram7_run0 := by decide +kernel

private theorem box22007_14_gram7_run : box22007_14_gram6_left.bind (run row22007Orientation.signs 2 0x10323251) = box22007_14_gram7_run0 :=
  box22007_14_gram7_run0_eq

def box22007_14_gram7 : Tree 12 := .close 2 0x10323251
private theorem box22007_14_gram7_checked : box22007_14_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_14_gram7_run (by decide +kernel)

private def box22007_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram6_right.bind (run row22007Orientation.signs 2 0x50213210))).map Grid.toRows)
private def box22007_14_gram8_run0 : Option (Grid 12) := box22007_14_gram8_run0Rows.map Grid.ofRows
private theorem box22007_14_gram8_run0_eq : (box22007_14_gram6_right.bind (run row22007Orientation.signs 2 0x50213210)) = box22007_14_gram8_run0 := by decide +kernel

private theorem box22007_14_gram8_run : box22007_14_gram6_right.bind (run row22007Orientation.signs 2 0x50213210) = box22007_14_gram8_run0 :=
  box22007_14_gram8_run0_eq

private def box22007_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram8_run0 0 0 0 7 (159587182474904) false).map Grid.toRows)
private def box22007_14_gram8_left : Option (Grid 12) := box22007_14_gram8_leftRows.map Grid.ofRows
private theorem box22007_14_gram8_left_eq : splitChild? row22007Orientation.signs box22007_14_gram8_run0 0 0 0 7 (159587182474904) false = box22007_14_gram8_left := by decide +kernel

private def box22007_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram8_run0 0 0 0 7 (159587182474904) true).map Grid.toRows)
private def box22007_14_gram8_right : Option (Grid 12) := box22007_14_gram8_rightRows.map Grid.ofRows
private theorem box22007_14_gram8_right_eq : splitChild? row22007Orientation.signs box22007_14_gram8_run0 0 0 0 7 (159587182474904) true = box22007_14_gram8_right := by decide +kernel

private def box22007_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram8_left.bind (run row22007Orientation.signs 32 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a086427680328671827194607460a674a764716490434062a042405154219460746065206120a287427640768675a76461726072753285718271405154217321432174607120))).map Grid.toRows)
private def box22007_14_gram9_run0 : Option (Grid 12) := box22007_14_gram9_run0Rows.map Grid.ofRows
private theorem box22007_14_gram9_run0_eq : (box22007_14_gram8_left.bind (run row22007Orientation.signs 32 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a086427680328671827194607460a674a764716490434062a042405154219460746065206120a287427640768675a76461726072753285718271405154217321432174607120)) = box22007_14_gram9_run0 := by decide +kernel

private def box22007_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram9_run0.bind (run row22007Orientation.signs 20 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a08642768032))).map Grid.toRows)
private def box22007_14_gram9_run32 : Option (Grid 12) := box22007_14_gram9_run32Rows.map Grid.ofRows
private theorem box22007_14_gram9_run32_eq : (box22007_14_gram9_run0.bind (run row22007Orientation.signs 20 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a08642768032)) = box22007_14_gram9_run32 := by decide +kernel

private theorem box22007_14_gram9_run : box22007_14_gram8_left.bind (run row22007Orientation.signs 52 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a086427680328671827194607460a674a764716490434062a042405154219460746065206120a287427640768675a76461726072753285718271405154217321432174607120) = box22007_14_gram9_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a086427680328671827194607460a674a764716490434062a042405154219460746065206120a287427640768675a76461726072753285718271405154217321432174607120 box22007_14_gram9_run0_eq (box22007_14_gram9_run32_eq)

private def box22007_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram9_run32 0 0 1 2 (79948610054776) false).map Grid.toRows)
private def box22007_14_gram9_left : Option (Grid 12) := box22007_14_gram9_leftRows.map Grid.ofRows
private theorem box22007_14_gram9_left_eq : splitChild? row22007Orientation.signs box22007_14_gram9_run32 0 0 1 2 (79948610054776) false = box22007_14_gram9_left := by decide +kernel

private def box22007_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram9_run32 0 0 1 2 (79948610054776) true).map Grid.toRows)
private def box22007_14_gram9_right : Option (Grid 12) := box22007_14_gram9_rightRows.map Grid.ofRows
private theorem box22007_14_gram9_right_eq : splitChild? row22007Orientation.signs box22007_14_gram9_run32 0 0 1 2 (79948610054776) true = box22007_14_gram9_right := by decide +kernel

private def box22007_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram9_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065904385328271b6909460a940a640a0868675b06571646520b096b69595739543904385327532813240516541542173215321432150219760a640712061203210))).map Grid.toRows)
private def box22007_14_gram10_run0 : Option (Grid 12) := box22007_14_gram10_run0Rows.map Grid.ofRows
private theorem box22007_14_gram10_run0_eq : (box22007_14_gram9_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065904385328271b6909460a940a640a0868675b06571646520b096b69595739543904385327532813240516541542173215321432150219760a640712061203210)) = box22007_14_gram10_run0 := by decide +kernel

private def box22007_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram10_run0.bind (run row22007Orientation.signs 7 0xb4a0b4909460a0b9a0868675b065))).map Grid.toRows)
private def box22007_14_gram10_run32 : Option (Grid 12) := box22007_14_gram10_run32Rows.map Grid.ofRows
private theorem box22007_14_gram10_run32_eq : (box22007_14_gram10_run0.bind (run row22007Orientation.signs 7 0xb4a0b4909460a0b9a0868675b065)) = box22007_14_gram10_run32 := by decide +kernel

private theorem box22007_14_gram10_run : box22007_14_gram9_left.bind (run row22007Orientation.signs 39 0xb4a0b4909460a0b9a0868675b065904385328271b6909460a940a640a0868675b06571646520b096b69595739543904385327532813240516541542173215321432150219760a640712061203210) = box22007_14_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 7 0xb4a0b4909460a0b9a0868675b065904385328271b6909460a940a640a0868675b06571646520b096b69595739543904385327532813240516541542173215321432150219760a640712061203210 box22007_14_gram10_run0_eq (box22007_14_gram10_run32_eq)

def box22007_14_gram10 : Tree 12 := .close 39 0xb4a0b4909460a0b9a0868675b065904385328271b6909460a940a640a0868675b06571646520b096b69595739543904385327532813240516541542173215321432150219760a640712061203210
private theorem box22007_14_gram10_checked : box22007_14_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box22007_14_gram10_run (by decide +kernel)

private def box22007_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram9_right.bind (run row22007Orientation.signs 32 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b0657164904361728132803286718271405154214321946074604260a6406520a086b69586757164957380739543b04390438532753281328271405182315421732153214321502197609460a640712061203210))).map Grid.toRows)
private def box22007_14_gram11_run0 : Option (Grid 12) := box22007_14_gram11_run0Rows.map Grid.ofRows
private theorem box22007_14_gram11_run0_eq : (box22007_14_gram9_right.bind (run row22007Orientation.signs 32 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b0657164904361728132803286718271405154214321946074604260a6406520a086b69586757164957380739543b04390438532753281328271405182315421732153214321502197609460a640712061203210)) = box22007_14_gram11_run0 := by decide +kernel

private def box22007_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram11_run0.bind (run row22007Orientation.signs 29 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b065716490436172813280328671827140515421))).map Grid.toRows)
private def box22007_14_gram11_run32 : Option (Grid 12) := box22007_14_gram11_run32Rows.map Grid.ofRows
private theorem box22007_14_gram11_run32_eq : (box22007_14_gram11_run0.bind (run row22007Orientation.signs 29 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b065716490436172813280328671827140515421)) = box22007_14_gram11_run32 := by decide +kernel

private theorem box22007_14_gram11_run : box22007_14_gram9_right.bind (run row22007Orientation.signs 61 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b0657164904361728132803286718271405154214321946074604260a6406520a086b69586757164957380739543b04390438532753281328271405182315421732153214321502197609460a640712061203210) = box22007_14_gram11_run32 :=
  run_from_eq row22007Orientation.signs 32 29 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b0657164904361728132803286718271405154214321946074604260a6406520a086b69586757164957380739543b04390438532753281328271405182315421732153214321502197609460a640712061203210 box22007_14_gram11_run0_eq (box22007_14_gram11_run32_eq)

def box22007_14_gram11 : Tree 12 := .close 61 0xa9b0a960a640a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b0657164904361728132803286718271405154214321946074604260a6406520a086b69586757164957380739543b04390438532753281328271405182315421732153214321502197609460a640712061203210
private theorem box22007_14_gram11_checked : box22007_14_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box22007_14_gram11_run (by decide +kernel)

def box22007_14_gram9 : Tree 12 := .split 52 0xa08690434051542143219460a640a0864276904394607460a6409043405154214321a086427680328671827194607460a674a764716490434062a042405154219460746065206120a287427640768675a76461726072753285718271405154217321432174607120 1 2 (79948610054776) box22007_14_gram10 box22007_14_gram11
private theorem box22007_14_gram9_checked : box22007_14_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box22007_14_gram9_run box22007_14_gram9_left_eq box22007_14_gram9_right_eq box22007_14_gram10_checked box22007_14_gram11_checked

private def box22007_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram8_right.bind (run row22007Orientation.signs 17 0x4276a674a76490439460746090434051542143214276946074606520607240515421))).map Grid.toRows)
private def box22007_14_gram12_run0 : Option (Grid 12) := box22007_14_gram12_run0Rows.map Grid.ofRows
private theorem box22007_14_gram12_run0_eq : (box22007_14_gram8_right.bind (run row22007Orientation.signs 17 0x4276a674a76490439460746090434051542143214276946074606520607240515421)) = box22007_14_gram12_run0 := by decide +kernel

private theorem box22007_14_gram12_run : box22007_14_gram8_right.bind (run row22007Orientation.signs 17 0x4276a674a76490439460746090434051542143214276946074606520607240515421) = box22007_14_gram12_run0 :=
  box22007_14_gram12_run0_eq

private def box22007_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram12_run0 0 0 1 2 (79948610054776) false).map Grid.toRows)
private def box22007_14_gram12_left : Option (Grid 12) := box22007_14_gram12_leftRows.map Grid.ofRows
private theorem box22007_14_gram12_left_eq : splitChild? row22007Orientation.signs box22007_14_gram12_run0 0 0 1 2 (79948610054776) false = box22007_14_gram12_left := by decide +kernel

private def box22007_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram12_run0 0 0 1 2 (79948610054776) true).map Grid.toRows)
private def box22007_14_gram12_right : Option (Grid 12) := box22007_14_gram12_rightRows.map Grid.ofRows
private theorem box22007_14_gram12_right_eq : splitChild? row22007Orientation.signs box22007_14_gram12_run0 0 0 1 2 (79948610054776) true = box22007_14_gram12_right := by decide +kernel

private def box22007_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram12_left.bind (run row22007Orientation.signs 32 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096a0864276b69586759043956094607460a640752065209510a0868675a06491439043853275328132803282714351405154217321532143215021946071203210))).map Grid.toRows)
private def box22007_14_gram13_run0 : Option (Grid 12) := box22007_14_gram13_run0Rows.map Grid.ofRows
private theorem box22007_14_gram13_run0_eq : (box22007_14_gram12_left.bind (run row22007Orientation.signs 32 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096a0864276b69586759043956094607460a640752065209510a0868675a06491439043853275328132803282714351405154217321532143215021946071203210)) = box22007_14_gram13_run0 := by decide +kernel

private def box22007_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram13_run0.bind (run row22007Orientation.signs 32 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096))).map Grid.toRows)
private def box22007_14_gram13_run32 : Option (Grid 12) := box22007_14_gram13_run32Rows.map Grid.ofRows
private theorem box22007_14_gram13_run32_eq : (box22007_14_gram13_run0.bind (run row22007Orientation.signs 32 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096)) = box22007_14_gram13_run32 := by decide +kernel

private def box22007_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram13_run32.bind (run row22007Orientation.signs 3 0xb685867585b4))).map Grid.toRows)
private def box22007_14_gram13_run64 : Option (Grid 12) := box22007_14_gram13_run64Rows.map Grid.ofRows
private theorem box22007_14_gram13_run64_eq : (box22007_14_gram13_run32.bind (run row22007Orientation.signs 3 0xb685867585b4)) = box22007_14_gram13_run64 := by decide +kernel

private theorem box22007_14_gram13_run : box22007_14_gram12_left.bind (run row22007Orientation.signs 67 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096a0864276b69586759043956094607460a640752065209510a0868675a06491439043853275328132803282714351405154217321532143215021946071203210) = box22007_14_gram13_run64 :=
  run_from_eq row22007Orientation.signs 32 35 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096a0864276b69586759043956094607460a640752065209510a0868675a06491439043853275328132803282714351405154217321532143215021946071203210 box22007_14_gram13_run0_eq (run_from_eq row22007Orientation.signs 32 3 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096 box22007_14_gram13_run32_eq (box22007_14_gram13_run64_eq))

def box22007_14_gram13 : Tree 12 := .close 67 0xb685867585b4b8a484325421b4a0b690b490946084baa0b9a0864276b865b0659043b690b49094607460a940a640a0868675b0659043853282714351405154219460a640b096a0864276b69586759043956094607460a640752065209510a0868675a06491439043853275328132803282714351405154217321532143215021946071203210
private theorem box22007_14_gram13_checked : box22007_14_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box22007_14_gram13_run (by decide +kernel)

private def box22007_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram12_right.bind (run row22007Orientation.signs 27 0x4276904394607460a08691439043405154214321a640a08642767460a6406520a086a064803286718271405154215021712061203210))).map Grid.toRows)
private def box22007_14_gram14_run0 : Option (Grid 12) := box22007_14_gram14_run0Rows.map Grid.ofRows
private theorem box22007_14_gram14_run0_eq : (box22007_14_gram12_right.bind (run row22007Orientation.signs 27 0x4276904394607460a08691439043405154214321a640a08642767460a6406520a086a064803286718271405154215021712061203210)) = box22007_14_gram14_run0 := by decide +kernel

private theorem box22007_14_gram14_run : box22007_14_gram12_right.bind (run row22007Orientation.signs 27 0x4276904394607460a08691439043405154214321a640a08642767460a6406520a086a064803286718271405154215021712061203210) = box22007_14_gram14_run0 :=
  box22007_14_gram14_run0_eq

private def box22007_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram14_run0 0 0 0 7 (164561406401664) false).map Grid.toRows)
private def box22007_14_gram14_left : Option (Grid 12) := box22007_14_gram14_leftRows.map Grid.ofRows
private theorem box22007_14_gram14_left_eq : splitChild? row22007Orientation.signs box22007_14_gram14_run0 0 0 0 7 (164561406401664) false = box22007_14_gram14_left := by decide +kernel

private def box22007_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram14_run0 0 0 0 7 (164561406401664) true).map Grid.toRows)
private def box22007_14_gram14_right : Option (Grid 12) := box22007_14_gram14_rightRows.map Grid.ofRows
private theorem box22007_14_gram14_right_eq : splitChild? row22007Orientation.signs box22007_14_gram14_run0 0 0 0 7 (164561406401664) true = box22007_14_gram14_right := by decide +kernel

private def box22007_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram14_left.bind (run row22007Orientation.signs 32 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940a640a0864276b0659043b05281328671827140515421432194607460a64065206120a0864276b695b26595736172607275328132732197607460a64071209510))).map Grid.toRows)
private def box22007_14_gram15_run0 : Option (Grid 12) := box22007_14_gram15_run0Rows.map Grid.ofRows
private theorem box22007_14_gram15_run0_eq : (box22007_14_gram14_left.bind (run row22007Orientation.signs 32 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940a640a0864276b0659043b05281328671827140515421432194607460a64065206120a0864276b695b26595736172607275328132732197607460a64071209510)) = box22007_14_gram15_run0 := by decide +kernel

private def box22007_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram15_run0.bind (run row22007Orientation.signs 20 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940))).map Grid.toRows)
private def box22007_14_gram15_run32 : Option (Grid 12) := box22007_14_gram15_run32Rows.map Grid.ofRows
private theorem box22007_14_gram15_run32_eq : (box22007_14_gram15_run0.bind (run row22007Orientation.signs 20 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940)) = box22007_14_gram15_run32 := by decide +kernel

private theorem box22007_14_gram15_run : box22007_14_gram14_left.bind (run row22007Orientation.signs 52 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940a640a0864276b0659043b05281328671827140515421432194607460a64065206120a0864276b695b26595736172607275328132732197607460a64071209510) = box22007_14_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940a640a0864276b0659043b05281328671827140515421432194607460a64065206120a0864276b695b26595736172607275328132732197607460a64071209510 box22007_14_gram15_run0_eq (box22007_14_gram15_run32_eq)

def box22007_14_gram15 : Tree 12 := .close 52 0xb094b064904394b0b4a0b690b4909460a0b9a086b065904380728671405154214321b6909460a940a640a0864276b0659043b05281328671827140515421432194607460a64065206120a0864276b695b26595736172607275328132732197607460a64071209510
private theorem box22007_14_gram15_checked : box22007_14_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box22007_14_gram15_run (by decide +kernel)

private def box22007_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram14_right.bind (run row22007Orientation.signs 32 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b0528132867182714051542143219460a640a0864276b695b2659043813286718271956094607460a64065206120a086904360728132867182714051542143219460a6407120))).map Grid.toRows)
private def box22007_14_gram16_run0 : Option (Grid 12) := box22007_14_gram16_run0Rows.map Grid.ofRows
private theorem box22007_14_gram16_run0_eq : (box22007_14_gram14_right.bind (run row22007Orientation.signs 32 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b0528132867182714051542143219460a640a0864276b695b2659043813286718271956094607460a64065206120a086904360728132867182714051542143219460a6407120)) = box22007_14_gram16_run0 := by decide +kernel

private def box22007_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram16_run0.bind (run row22007Orientation.signs 32 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b05281328671))).map Grid.toRows)
private def box22007_14_gram16_run32 : Option (Grid 12) := box22007_14_gram16_run32Rows.map Grid.ofRows
private theorem box22007_14_gram16_run32_eq : (box22007_14_gram16_run0.bind (run row22007Orientation.signs 32 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b05281328671)) = box22007_14_gram16_run32 := by decide +kernel

private def box22007_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram16_run32.bind (run row22007Orientation.signs 2 0xa9b0a960))).map Grid.toRows)
private def box22007_14_gram16_run64 : Option (Grid 12) := box22007_14_gram16_run64Rows.map Grid.ofRows
private theorem box22007_14_gram16_run64_eq : (box22007_14_gram16_run32.bind (run row22007Orientation.signs 2 0xa9b0a960)) = box22007_14_gram16_run64 := by decide +kernel

private theorem box22007_14_gram16_run : box22007_14_gram14_right.bind (run row22007Orientation.signs 66 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b0528132867182714051542143219460a640a0864276b695b2659043813286718271956094607460a64065206120a086904360728132867182714051542143219460a6407120) = box22007_14_gram16_run64 :=
  run_from_eq row22007Orientation.signs 32 34 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b0528132867182714051542143219460a640a0864276b695b2659043813286718271956094607460a64065206120a086904360728132867182714051542143219460a6407120 box22007_14_gram16_run0_eq (run_from_eq row22007Orientation.signs 32 2 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b05281328671 box22007_14_gram16_run32_eq (box22007_14_gram16_run64_eq))

def box22007_14_gram16 : Tree 12 := .close 66 0xa9b0a960a640a0b9a086b0659043405154214321b6909460a940a640a0b9a0864276b0659043807286718271b69094607460a940a640a086b06590438072b0528132867182714051542143219460a640a0864276b695b2659043813286718271956094607460a64065206120a086904360728132867182714051542143219460a6407120
private theorem box22007_14_gram16_checked : box22007_14_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box22007_14_gram16_run (by decide +kernel)

def box22007_14_gram14 : Tree 12 := .split 27 0x4276904394607460a08691439043405154214321a640a08642767460a6406520a086a064803286718271405154215021712061203210 0 7 (164561406401664) box22007_14_gram15 box22007_14_gram16
private theorem box22007_14_gram14_checked : box22007_14_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram14_run box22007_14_gram14_left_eq box22007_14_gram14_right_eq box22007_14_gram15_checked box22007_14_gram16_checked

def box22007_14_gram12 : Tree 12 := .split 17 0x4276a674a76490439460746090434051542143214276946074606520607240515421 1 2 (79948610054776) box22007_14_gram13 box22007_14_gram14
private theorem box22007_14_gram12_checked : box22007_14_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram12_run box22007_14_gram12_left_eq box22007_14_gram12_right_eq box22007_14_gram13_checked box22007_14_gram14_checked

def box22007_14_gram8 : Tree 12 := .split 2 0x50213210 0 7 (159587182474904) box22007_14_gram9 box22007_14_gram12
private theorem box22007_14_gram8_checked : box22007_14_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram8_run box22007_14_gram8_left_eq box22007_14_gram8_right_eq box22007_14_gram9_checked box22007_14_gram12_checked

def box22007_14_gram6 : Tree 12 := .split 5 0x65424276865374606072 1 2 (72483387270385) box22007_14_gram7 box22007_14_gram8
private theorem box22007_14_gram6_checked : box22007_14_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_14_gram6_run box22007_14_gram6_left_eq box22007_14_gram6_right_eq box22007_14_gram7_checked box22007_14_gram8_checked

def box22007_14_gram4 : Tree 12 := .split 30 0x427640515431432174603210215340515421532150213210427621535321746032102153405154315421532143215021321042762153532174603210 0 7 (149638734621384) box22007_14_gram5 box22007_14_gram6
theorem box22007_14_gram4_checked : box22007_14_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_14_gram4_run box22007_14_gram4_left_eq box22007_14_gram4_right_eq box22007_14_gram5_checked box22007_14_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
