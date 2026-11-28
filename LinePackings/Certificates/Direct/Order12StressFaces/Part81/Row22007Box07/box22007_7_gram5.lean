module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.Bounds

/-! # Gram checks for row 22007 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram4_left.bind (run row22007Orientation.signs 6 0x543253214321321021533210))).map Grid.toRows)
private def box22007_7_gram5_run0 : Option (Grid 12) := box22007_7_gram5_run0Rows.map Grid.ofRows
private theorem box22007_7_gram5_run0_eq : (box22007_7_gram4_left.bind (run row22007Orientation.signs 6 0x543253214321321021533210)) = box22007_7_gram5_run0 := by decide +kernel

private theorem box22007_7_gram5_run : box22007_7_gram4_left.bind (run row22007Orientation.signs 6 0x543253214321321021533210) = box22007_7_gram5_run0 :=
  box22007_7_gram5_run0_eq

private def box22007_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram5_run0 0 0 0 7 (176894588692962) false).map Grid.toRows)
private def box22007_7_gram5_left : Option (Grid 12) := box22007_7_gram5_leftRows.map Grid.ofRows
private theorem box22007_7_gram5_left_eq : splitChild? row22007Orientation.signs box22007_7_gram5_run0 0 0 0 7 (176894588692962) false = box22007_7_gram5_left := by decide +kernel

private def box22007_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram5_run0 0 0 0 7 (176894588692962) true).map Grid.toRows)
private def box22007_7_gram5_right : Option (Grid 12) := box22007_7_gram5_rightRows.map Grid.ofRows
private theorem box22007_7_gram5_right_eq : splitChild? row22007Orientation.signs box22007_7_gram5_run0 0 0 0 7 (176894588692962) true = box22007_7_gram5_right := by decide +kernel

private def box22007_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram5_left.bind (run row22007Orientation.signs 3 0x654360727420))).map Grid.toRows)
private def box22007_7_gram6_run0 : Option (Grid 12) := box22007_7_gram6_run0Rows.map Grid.ofRows
private theorem box22007_7_gram6_run0_eq : (box22007_7_gram5_left.bind (run row22007Orientation.signs 3 0x654360727420)) = box22007_7_gram6_run0 := by decide +kernel

private theorem box22007_7_gram6_run : box22007_7_gram5_left.bind (run row22007Orientation.signs 3 0x654360727420) = box22007_7_gram6_run0 :=
  box22007_7_gram6_run0_eq

private def box22007_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram6_run0 0 0 1 2 (66585502695280) false).map Grid.toRows)
private def box22007_7_gram6_left : Option (Grid 12) := box22007_7_gram6_leftRows.map Grid.ofRows
private theorem box22007_7_gram6_left_eq : splitChild? row22007Orientation.signs box22007_7_gram6_run0 0 0 1 2 (66585502695280) false = box22007_7_gram6_left := by decide +kernel

private def box22007_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram6_run0 0 0 1 2 (66585502695280) true).map Grid.toRows)
private def box22007_7_gram6_right : Option (Grid 12) := box22007_7_gram6_rightRows.map Grid.ofRows
private theorem box22007_7_gram6_right_eq : splitChild? row22007Orientation.signs box22007_7_gram6_run0 0 0 1 2 (66585502695280) true = box22007_7_gram6_right := by decide +kernel

private def box22007_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram6_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_7_gram7_run0 : Option (Grid 12) := box22007_7_gram7_run0Rows.map Grid.ofRows
private theorem box22007_7_gram7_run0_eq : (box22007_7_gram6_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_7_gram7_run0 := by decide +kernel

private theorem box22007_7_gram7_run : box22007_7_gram6_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_7_gram7_run0 :=
  box22007_7_gram7_run0_eq

def box22007_7_gram7 : Tree 12 := .close 2 0x31203251
private theorem box22007_7_gram7_checked : box22007_7_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram7_run (by decide +kernel)

private def box22007_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram6_right.bind (run row22007Orientation.signs 24 0x427671649043617294607460716490434051542143219460427674606120617240515421532150218630632071203210))).map Grid.toRows)
private def box22007_7_gram8_run0 : Option (Grid 12) := box22007_7_gram8_run0Rows.map Grid.ofRows
private theorem box22007_7_gram8_run0_eq : (box22007_7_gram6_right.bind (run row22007Orientation.signs 24 0x427671649043617294607460716490434051542143219460427674606120617240515421532150218630632071203210)) = box22007_7_gram8_run0 := by decide +kernel

private theorem box22007_7_gram8_run : box22007_7_gram6_right.bind (run row22007Orientation.signs 24 0x427671649043617294607460716490434051542143219460427674606120617240515421532150218630632071203210) = box22007_7_gram8_run0 :=
  box22007_7_gram8_run0_eq

private def box22007_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram8_run0 0 0 0 7 (161970197842455) false).map Grid.toRows)
private def box22007_7_gram8_left : Option (Grid 12) := box22007_7_gram8_leftRows.map Grid.ofRows
private theorem box22007_7_gram8_left_eq : splitChild? row22007Orientation.signs box22007_7_gram8_run0 0 0 0 7 (161970197842455) false = box22007_7_gram8_left := by decide +kernel

private def box22007_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram8_run0 0 0 0 7 (161970197842455) true).map Grid.toRows)
private def box22007_7_gram8_right : Option (Grid 12) := box22007_7_gram8_rightRows.map Grid.ofRows
private theorem box22007_7_gram8_right_eq : splitChild? row22007Orientation.signs box22007_7_gram8_run0 0 0 0 7 (161970197842455) true = box22007_7_gram8_right := by decide +kernel

private def box22007_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram8_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a76471649143904361724062a042803286718271405154214321946074604260652061205410a2874076a76471649043617260728271405154214321946074607120))).map Grid.toRows)
private def box22007_7_gram9_run0 : Option (Grid 12) := box22007_7_gram9_run0Rows.map Grid.ofRows
private theorem box22007_7_gram9_run0_eq : (box22007_7_gram8_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a76471649143904361724062a042803286718271405154214321946074604260652061205410a2874076a76471649043617260728271405154214321946074607120)) = box22007_7_gram9_run0 := by decide +kernel

private def box22007_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram9_run0.bind (run row22007Orientation.signs 31 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a764))).map Grid.toRows)
private def box22007_7_gram9_run32 : Option (Grid 12) := box22007_7_gram9_run32Rows.map Grid.ofRows
private theorem box22007_7_gram9_run32_eq : (box22007_7_gram9_run0.bind (run row22007Orientation.signs 31 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a764)) = box22007_7_gram9_run32 := by decide +kernel

private theorem box22007_7_gram9_run : box22007_7_gram8_left.bind (run row22007Orientation.signs 63 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a76471649143904361724062a042803286718271405154214321946074604260652061205410a2874076a76471649043617260728271405154214321946074607120) = box22007_7_gram9_run32 :=
  run_from_eq row22007Orientation.signs 32 31 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a76471649143904361724062a042803286718271405154214321946074604260652061205410a2874076a76471649043617260728271405154214321946074607120 box22007_7_gram9_run0_eq (box22007_7_gram9_run32_eq)

def box22007_7_gram9 : Tree 12 := .close 63 0xa5b9a586a9b5a584849385328432543298718671827195416541542143219760a560956094604260a940a640654091406140541043104210a086a674a76471649143904361724062a042803286718271405154214321946074604260652061205410a2874076a76471649043617260728271405154214321946074607120
private theorem box22007_7_gram9_checked : box22007_7_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram9_run (by decide +kernel)

private def box22007_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram8_right.bind (run row22007Orientation.signs 16 0x90434051542143214276a674a764915391439560946074606520607240515421))).map Grid.toRows)
private def box22007_7_gram10_run0 : Option (Grid 12) := box22007_7_gram10_run0Rows.map Grid.ofRows
private theorem box22007_7_gram10_run0_eq : (box22007_7_gram8_right.bind (run row22007Orientation.signs 16 0x90434051542143214276a674a764915391439560946074606520607240515421)) = box22007_7_gram10_run0 := by decide +kernel

private theorem box22007_7_gram10_run : box22007_7_gram8_right.bind (run row22007Orientation.signs 16 0x90434051542143214276a674a764915391439560946074606520607240515421) = box22007_7_gram10_run0 :=
  box22007_7_gram10_run0_eq

private def box22007_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram10_run0 0 0 1 2 (74274813856954) false).map Grid.toRows)
private def box22007_7_gram10_left : Option (Grid 12) := box22007_7_gram10_leftRows.map Grid.ofRows
private theorem box22007_7_gram10_left_eq : splitChild? row22007Orientation.signs box22007_7_gram10_run0 0 0 1 2 (74274813856954) false = box22007_7_gram10_left := by decide +kernel

private def box22007_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram10_run0 0 0 1 2 (74274813856954) true).map Grid.toRows)
private def box22007_7_gram10_right : Option (Grid 12) := box22007_7_gram10_rightRows.map Grid.ofRows
private theorem box22007_7_gram10_right_eq : splitChild? row22007Orientation.signs box22007_7_gram10_run0 0 0 1 2 (74274813856954) true = box22007_7_gram10_right := by decide +kernel

private def box22007_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram10_left.bind (run row22007Orientation.signs 32 0x86b5b6858675b8a48493853275328432987182714321b690b490976094604276b065914390438132827173219460746075206520b69571649543904340516541542153214321502195609460712061203210))).map Grid.toRows)
private def box22007_7_gram11_run0 : Option (Grid 12) := box22007_7_gram11_run0Rows.map Grid.ofRows
private theorem box22007_7_gram11_run0_eq : (box22007_7_gram10_left.bind (run row22007Orientation.signs 32 0x86b5b6858675b8a48493853275328432987182714321b690b490976094604276b065914390438132827173219460746075206520b69571649543904340516541542153214321502195609460712061203210)) = box22007_7_gram11_run0 := by decide +kernel

private def box22007_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram11_run0.bind (run row22007Orientation.signs 9 0x86b5b6858675b8a484938532753284329871))).map Grid.toRows)
private def box22007_7_gram11_run32 : Option (Grid 12) := box22007_7_gram11_run32Rows.map Grid.ofRows
private theorem box22007_7_gram11_run32_eq : (box22007_7_gram11_run0.bind (run row22007Orientation.signs 9 0x86b5b6858675b8a484938532753284329871)) = box22007_7_gram11_run32 := by decide +kernel

private theorem box22007_7_gram11_run : box22007_7_gram10_left.bind (run row22007Orientation.signs 41 0x86b5b6858675b8a48493853275328432987182714321b690b490976094604276b065914390438132827173219460746075206520b69571649543904340516541542153214321502195609460712061203210) = box22007_7_gram11_run32 :=
  run_from_eq row22007Orientation.signs 32 9 0x86b5b6858675b8a48493853275328432987182714321b690b490976094604276b065914390438132827173219460746075206520b69571649543904340516541542153214321502195609460712061203210 box22007_7_gram11_run0_eq (box22007_7_gram11_run32_eq)

def box22007_7_gram11 : Tree 12 := .close 41 0x86b5b6858675b8a48493853275328432987182714321b690b490976094604276b065914390438132827173219460746075206520b69571649543904340516541542153214321502195609460712061203210
private theorem box22007_7_gram11_checked : box22007_7_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram11_run (by decide +kernel)

private def box22007_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram10_right.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940a6406520a586a0868675a6847164a064849391439043617285327532843281328032987186718271405165415421732153214321502197609460712061203210))).map Grid.toRows)
private def box22007_7_gram12_run0 : Option (Grid 12) := box22007_7_gram12_run0Rows.map Grid.ofRows
private theorem box22007_7_gram12_run0_eq : (box22007_7_gram10_right.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940a6406520a586a0868675a6847164a064849391439043617285327532843281328032987186718271405165415421732153214321502197609460712061203210)) = box22007_7_gram12_run0 := by decide +kernel

private def box22007_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram12_run0.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940))).map Grid.toRows)
private def box22007_7_gram12_run32 : Option (Grid 12) := box22007_7_gram12_run32Rows.map Grid.ofRows
private theorem box22007_7_gram12_run32_eq : (box22007_7_gram12_run0.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940)) = box22007_7_gram12_run32 := by decide +kernel

private def box22007_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram12_run32.bind (run row22007Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box22007_7_gram12_run64 : Option (Grid 12) := box22007_7_gram12_run64Rows.map Grid.ofRows
private theorem box22007_7_gram12_run64_eq : (box22007_7_gram12_run32.bind (run row22007Orientation.signs 1 0x40a9)) = box22007_7_gram12_run64 := by decide +kernel

private theorem box22007_7_gram12_run : box22007_7_gram10_right.bind (run row22007Orientation.signs 65 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940a6406520a586a0868675a6847164a064849391439043617285327532843281328032987186718271405165415421732153214321502197609460712061203210) = box22007_7_gram12_run64 :=
  run_from_eq row22007Orientation.signs 32 33 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940a6406520a586a0868675a6847164a064849391439043617285327532843281328032987186718271405165415421732153214321502197609460712061203210 box22007_7_gram12_run0_eq (run_from_eq row22007Orientation.signs 32 1 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940 box22007_7_gram12_run32_eq (box22007_7_gram12_run64_eq))

def box22007_7_gram12 : Tree 12 := .close 65 0x40a9a096a9b5a065904340515421432195609460a940a64095baa5b9a586a08642768675a0659043853275328271405195415421732143219560946074604260a940a6406520a586a0868675a6847164a064849391439043617285327532843281328032987186718271405165415421732153214321502197609460712061203210
private theorem box22007_7_gram12_checked : box22007_7_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram12_run (by decide +kernel)

def box22007_7_gram10 : Tree 12 := .split 16 0x90434051542143214276a674a764915391439560946074606520607240515421 1 2 (74274813856954) box22007_7_gram11 box22007_7_gram12
private theorem box22007_7_gram10_checked : box22007_7_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram10_run box22007_7_gram10_left_eq box22007_7_gram10_right_eq box22007_7_gram11_checked box22007_7_gram12_checked

def box22007_7_gram8 : Tree 12 := .split 24 0x427671649043617294607460716490434051542143219460427674606120617240515421532150218630632071203210 0 7 (161970197842455) box22007_7_gram9 box22007_7_gram10
private theorem box22007_7_gram8_checked : box22007_7_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram8_run box22007_7_gram8_left_eq box22007_7_gram8_right_eq box22007_7_gram9_checked box22007_7_gram10_checked

def box22007_7_gram6 : Tree 12 := .split 3 0x654360727420 1 2 (66585502695280) box22007_7_gram7 box22007_7_gram8
private theorem box22007_7_gram6_checked : box22007_7_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram6_run box22007_7_gram6_left_eq box22007_7_gram6_right_eq box22007_7_gram7_checked box22007_7_gram8_checked

private def box22007_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram5_right.bind (run row22007Orientation.signs 4 0x6543867282717120))).map Grid.toRows)
private def box22007_7_gram13_run0 : Option (Grid 12) := box22007_7_gram13_run0Rows.map Grid.ofRows
private theorem box22007_7_gram13_run0_eq : (box22007_7_gram5_right.bind (run row22007Orientation.signs 4 0x6543867282717120)) = box22007_7_gram13_run0 := by decide +kernel

private theorem box22007_7_gram13_run : box22007_7_gram5_right.bind (run row22007Orientation.signs 4 0x6543867282717120) = box22007_7_gram13_run0 :=
  box22007_7_gram13_run0_eq

private def box22007_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram13_run0 0 0 1 2 (66585502695280) false).map Grid.toRows)
private def box22007_7_gram13_left : Option (Grid 12) := box22007_7_gram13_leftRows.map Grid.ofRows
private theorem box22007_7_gram13_left_eq : splitChild? row22007Orientation.signs box22007_7_gram13_run0 0 0 1 2 (66585502695280) false = box22007_7_gram13_left := by decide +kernel

private def box22007_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram13_run0 0 0 1 2 (66585502695280) true).map Grid.toRows)
private def box22007_7_gram13_right : Option (Grid 12) := box22007_7_gram13_rightRows.map Grid.ofRows
private theorem box22007_7_gram13_right_eq : splitChild? row22007Orientation.signs box22007_7_gram13_run0 0 0 1 2 (66585502695280) true = box22007_7_gram13_right := by decide +kernel

private def box22007_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram13_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_7_gram14_run0 : Option (Grid 12) := box22007_7_gram14_run0Rows.map Grid.ofRows
private theorem box22007_7_gram14_run0_eq : (box22007_7_gram13_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_7_gram14_run0 := by decide +kernel

private theorem box22007_7_gram14_run : box22007_7_gram13_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_7_gram14_run0 :=
  box22007_7_gram14_run0_eq

def box22007_7_gram14 : Tree 12 := .close 2 0x31203251
private theorem box22007_7_gram14_checked : box22007_7_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram14_run (by decide +kernel)

private def box22007_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram13_right.bind (run row22007Orientation.signs 4 0x5421532150213210))).map Grid.toRows)
private def box22007_7_gram15_run0 : Option (Grid 12) := box22007_7_gram15_run0Rows.map Grid.ofRows
private theorem box22007_7_gram15_run0_eq : (box22007_7_gram13_right.bind (run row22007Orientation.signs 4 0x5421532150213210)) = box22007_7_gram15_run0 := by decide +kernel

private theorem box22007_7_gram15_run : box22007_7_gram13_right.bind (run row22007Orientation.signs 4 0x5421532150213210) = box22007_7_gram15_run0 :=
  box22007_7_gram15_run0_eq

private def box22007_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram15_run0 0 0 0 7 (191818979543469) false).map Grid.toRows)
private def box22007_7_gram15_left : Option (Grid 12) := box22007_7_gram15_leftRows.map Grid.ofRows
private theorem box22007_7_gram15_left_eq : splitChild? row22007Orientation.signs box22007_7_gram15_run0 0 0 0 7 (191818979543469) false = box22007_7_gram15_left := by decide +kernel

private def box22007_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram15_run0 0 0 0 7 (191818979543469) true).map Grid.toRows)
private def box22007_7_gram15_right : Option (Grid 12) := box22007_7_gram15_rightRows.map Grid.ofRows
private theorem box22007_7_gram15_right_eq : splitChild? row22007Orientation.signs box22007_7_gram15_run0 0 0 0 7 (191818979543469) true = box22007_7_gram15_right := by decide +kernel

private def box22007_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram15_left.bind (run row22007Orientation.signs 32 0x4276904381328271405154214321946074604276904381328271405154214321946074604276904381328271405154214321746042764051946074606520607274207120))).map Grid.toRows)
private def box22007_7_gram16_run0 : Option (Grid 12) := box22007_7_gram16_run0Rows.map Grid.ofRows
private theorem box22007_7_gram16_run0_eq : (box22007_7_gram15_left.bind (run row22007Orientation.signs 32 0x4276904381328271405154214321946074604276904381328271405154214321946074604276904381328271405154214321746042764051946074606520607274207120)) = box22007_7_gram16_run0 := by decide +kernel

private def box22007_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram16_run0.bind (run row22007Orientation.signs 2 0x42769043))).map Grid.toRows)
private def box22007_7_gram16_run32 : Option (Grid 12) := box22007_7_gram16_run32Rows.map Grid.ofRows
private theorem box22007_7_gram16_run32_eq : (box22007_7_gram16_run0.bind (run row22007Orientation.signs 2 0x42769043)) = box22007_7_gram16_run32 := by decide +kernel

private theorem box22007_7_gram16_run : box22007_7_gram15_left.bind (run row22007Orientation.signs 34 0x4276904381328271405154214321946074604276904381328271405154214321946074604276904381328271405154214321746042764051946074606520607274207120) = box22007_7_gram16_run32 :=
  run_from_eq row22007Orientation.signs 32 2 0x4276904381328271405154214321946074604276904381328271405154214321946074604276904381328271405154214321746042764051946074606520607274207120 box22007_7_gram16_run0_eq (box22007_7_gram16_run32_eq)

private def box22007_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram16_run32 0 0 1 2 (74274813856954) false).map Grid.toRows)
private def box22007_7_gram16_left : Option (Grid 12) := box22007_7_gram16_leftRows.map Grid.ofRows
private theorem box22007_7_gram16_left_eq : splitChild? row22007Orientation.signs box22007_7_gram16_run32 0 0 1 2 (74274813856954) false = box22007_7_gram16_left := by decide +kernel

private def box22007_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram16_run32 0 0 1 2 (74274813856954) true).map Grid.toRows)
private def box22007_7_gram16_right : Option (Grid 12) := box22007_7_gram16_rightRows.map Grid.ofRows
private theorem box22007_7_gram16_right_eq : splitChild? row22007Orientation.signs box22007_7_gram16_run32 0 0 1 2 (74274813856954) true = box22007_7_gram16_right := by decide +kernel

private def box22007_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram16_left.bind (run row22007Orientation.signs 32 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a68490438432813286718271a05140515421432180219560946074606520a586a18642768675a68490436172853284328132867182714051542153214321502194607460712061203210))).map Grid.toRows)
private def box22007_7_gram17_run0 : Option (Grid 12) := box22007_7_gram17_run0Rows.map Grid.ofRows
private theorem box22007_7_gram17_run0_eq : (box22007_7_gram16_left.bind (run row22007Orientation.signs 32 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a68490438432813286718271a05140515421432180219560946074606520a586a18642768675a68490436172853284328132867182714051542153214321502194607460712061203210)) = box22007_7_gram17_run0 := by decide +kernel

private def box22007_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram17_run0.bind (run row22007Orientation.signs 31 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a6849043843281328671))).map Grid.toRows)
private def box22007_7_gram17_run32 : Option (Grid 12) := box22007_7_gram17_run32Rows.map Grid.ofRows
private theorem box22007_7_gram17_run32_eq : (box22007_7_gram17_run0.bind (run row22007Orientation.signs 31 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a6849043843281328671)) = box22007_7_gram17_run32 := by decide +kernel

private theorem box22007_7_gram17_run : box22007_7_gram16_left.bind (run row22007Orientation.signs 63 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a68490438432813286718271a05140515421432180219560946074606520a586a18642768675a68490436172853284328132867182714051542153214321502194607460712061203210) = box22007_7_gram17_run32 :=
  run_from_eq row22007Orientation.signs 32 31 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a68490438432813286718271a05140515421432180219560946074606520a586a18642768675a68490436172853284328132867182714051542153214321502194607460712061203210 box22007_7_gram17_run0_eq (box22007_7_gram17_run32_eq)

def box22007_7_gram17 : Tree 12 := .close 63 0xb094b064904394b0b4a0b690b4909460a0b9a086b065a065904386714051542143218021b6909460a940a640a0864276b695b065a68490438432813286718271a05140515421432180219560946074606520a586a18642768675a68490436172853284328132867182714051542153214321502194607460712061203210
private theorem box22007_7_gram17_checked : box22007_7_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram17_run (by decide +kernel)

private def box22007_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram16_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5a940a64095baa5b9a586a086a9b5a06595609460a940a640a586a086a684a06490438532843280328671827194606520a6849043617284328132867182714051542143215021712061203210))).map Grid.toRows)
private def box22007_7_gram18_run0 : Option (Grid 12) := box22007_7_gram18_run0Rows.map Grid.ofRows
private theorem box22007_7_gram18_run0_eq : (box22007_7_gram16_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5a940a64095baa5b9a586a086a9b5a06595609460a940a640a586a086a684a06490438532843280328671827194606520a6849043617284328132867182714051542143215021712061203210)) = box22007_7_gram18_run0 := by decide +kernel

private def box22007_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram18_run0.bind (run row22007Orientation.signs 9 0xa5b9a586a9b5a940a64095baa5b9a586a086))).map Grid.toRows)
private def box22007_7_gram18_run32 : Option (Grid 12) := box22007_7_gram18_run32Rows.map Grid.ofRows
private theorem box22007_7_gram18_run32_eq : (box22007_7_gram18_run0.bind (run row22007Orientation.signs 9 0xa5b9a586a9b5a940a64095baa5b9a586a086)) = box22007_7_gram18_run32 := by decide +kernel

private theorem box22007_7_gram18_run : box22007_7_gram16_right.bind (run row22007Orientation.signs 41 0xa5b9a586a9b5a940a64095baa5b9a586a086a9b5a06595609460a940a640a586a086a684a06490438532843280328671827194606520a6849043617284328132867182714051542143215021712061203210) = box22007_7_gram18_run32 :=
  run_from_eq row22007Orientation.signs 32 9 0xa5b9a586a9b5a940a64095baa5b9a586a086a9b5a06595609460a940a640a586a086a684a06490438532843280328671827194606520a6849043617284328132867182714051542143215021712061203210 box22007_7_gram18_run0_eq (box22007_7_gram18_run32_eq)

def box22007_7_gram18 : Tree 12 := .close 41 0xa5b9a586a9b5a940a64095baa5b9a586a086a9b5a06595609460a940a640a586a086a684a06490438532843280328671827194606520a6849043617284328132867182714051542143215021712061203210
private theorem box22007_7_gram18_checked : box22007_7_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram18_run (by decide +kernel)

def box22007_7_gram16 : Tree 12 := .split 34 0x4276904381328271405154214321946074604276904381328271405154214321946074604276904381328271405154214321746042764051946074606520607274207120 1 2 (74274813856954) box22007_7_gram17 box22007_7_gram18
private theorem box22007_7_gram16_checked : box22007_7_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram16_run box22007_7_gram16_left_eq box22007_7_gram16_right_eq box22007_7_gram17_checked box22007_7_gram18_checked

private def box22007_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram15_right.bind (run row22007Orientation.signs 32 0x42768675b065904381328271946074609043813282714051432194605476427690438132827140514321946074605476427690438132827140519460746054769043813282714051432194607460547640516520607285327532745173217120))).map Grid.toRows)
private def box22007_7_gram19_run0 : Option (Grid 12) := box22007_7_gram19_run0Rows.map Grid.ofRows
private theorem box22007_7_gram19_run0_eq : (box22007_7_gram15_right.bind (run row22007Orientation.signs 32 0x42768675b065904381328271946074609043813282714051432194605476427690438132827140514321946074605476427690438132827140519460746054769043813282714051432194607460547640516520607285327532745173217120)) = box22007_7_gram19_run0 := by decide +kernel

private def box22007_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram19_run0.bind (run row22007Orientation.signs 16 0x42768675b0659043813282719460746090438132827140514321946054764276))).map Grid.toRows)
private def box22007_7_gram19_run32 : Option (Grid 12) := box22007_7_gram19_run32Rows.map Grid.ofRows
private theorem box22007_7_gram19_run32_eq : (box22007_7_gram19_run0.bind (run row22007Orientation.signs 16 0x42768675b0659043813282719460746090438132827140514321946054764276)) = box22007_7_gram19_run32 := by decide +kernel

private theorem box22007_7_gram19_run : box22007_7_gram15_right.bind (run row22007Orientation.signs 48 0x42768675b065904381328271946074609043813282714051432194605476427690438132827140514321946074605476427690438132827140519460746054769043813282714051432194607460547640516520607285327532745173217120) = box22007_7_gram19_run32 :=
  run_from_eq row22007Orientation.signs 32 16 0x42768675b065904381328271946074609043813282714051432194605476427690438132827140514321946074605476427690438132827140519460746054769043813282714051432194607460547640516520607285327532745173217120 box22007_7_gram19_run0_eq (box22007_7_gram19_run32_eq)

private def box22007_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram19_run32 0 0 1 2 (74274813856954) false).map Grid.toRows)
private def box22007_7_gram19_left : Option (Grid 12) := box22007_7_gram19_leftRows.map Grid.ofRows
private theorem box22007_7_gram19_left_eq : splitChild? row22007Orientation.signs box22007_7_gram19_run32 0 0 1 2 (74274813856954) false = box22007_7_gram19_left := by decide +kernel

private def box22007_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram19_run32 0 0 1 2 (74274813856954) true).map Grid.toRows)
private def box22007_7_gram19_right : Option (Grid 12) := box22007_7_gram19_rightRows.map Grid.ofRows
private theorem box22007_7_gram19_right_eq : splitChild? row22007Orientation.signs box22007_7_gram19_run32 0 0 1 2 (74274813856954) true = box22007_7_gram19_right := by decide +kernel

private def box22007_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram19_left.bind (run row22007Orientation.signs 32 0x215454a342a3a253a543a382a34282715421a253a243a382a2b5b265a284843281328271b6906520a5868675b065a684a2836572a34285327532843281328271732153214321502171203210))).map Grid.toRows)
private def box22007_7_gram20_run0 : Option (Grid 12) := box22007_7_gram20_run0Rows.map Grid.ofRows
private theorem box22007_7_gram20_run0_eq : (box22007_7_gram19_left.bind (run row22007Orientation.signs 32 0x215454a342a3a253a543a382a34282715421a253a243a382a2b5b265a284843281328271b6906520a5868675b065a684a2836572a34285327532843281328271732153214321502171203210)) = box22007_7_gram20_run0 := by decide +kernel

private def box22007_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram20_run0.bind (run row22007Orientation.signs 6 0x215454a342a3a253a543a382))).map Grid.toRows)
private def box22007_7_gram20_run32 : Option (Grid 12) := box22007_7_gram20_run32Rows.map Grid.ofRows
private theorem box22007_7_gram20_run32_eq : (box22007_7_gram20_run0.bind (run row22007Orientation.signs 6 0x215454a342a3a253a543a382)) = box22007_7_gram20_run32 := by decide +kernel

private theorem box22007_7_gram20_run : box22007_7_gram19_left.bind (run row22007Orientation.signs 38 0x215454a342a3a253a543a382a34282715421a253a243a382a2b5b265a284843281328271b6906520a5868675b065a684a2836572a34285327532843281328271732153214321502171203210) = box22007_7_gram20_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0x215454a342a3a253a543a382a34282715421a253a243a382a2b5b265a284843281328271b6906520a5868675b065a684a2836572a34285327532843281328271732153214321502171203210 box22007_7_gram20_run0_eq (box22007_7_gram20_run32_eq)

def box22007_7_gram20 : Tree 12 := .close 38 0x215454a342a3a253a543a382a34282715421a253a243a382a2b5b265a284843281328271b6906520a5868675b065a684a2836572a34285327532843281328271732153214321502171203210
private theorem box22007_7_gram20_checked : box22007_7_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram20_run (by decide +kernel)

private def box22007_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram19_right.bind (run row22007Orientation.signs 32 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a064904361828532843281328032867182717451405143218021b6909460652054764276b065a6849043617275328432813282717451405154217321532143215021b690946071203210))).map Grid.toRows)
private def box22007_7_gram21_run0 : Option (Grid 12) := box22007_7_gram21_run0Rows.map Grid.ofRows
private theorem box22007_7_gram21_run0_eq : (box22007_7_gram19_right.bind (run row22007Orientation.signs 32 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a064904361828532843281328032867182717451405143218021b6909460652054764276b065a6849043617275328432813282717451405154217321532143215021b690946071203210)) = box22007_7_gram21_run0 := by decide +kernel

private def box22007_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram21_run0.bind (run row22007Orientation.signs 32 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a0649043618285328432))).map Grid.toRows)
private def box22007_7_gram21_run32 : Option (Grid 12) := box22007_7_gram21_run32Rows.map Grid.ofRows
private theorem box22007_7_gram21_run32_eq : (box22007_7_gram21_run0.bind (run row22007Orientation.signs 32 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a0649043618285328432)) = box22007_7_gram21_run32 := by decide +kernel

private def box22007_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram21_run32.bind (run row22007Orientation.signs 32 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940))).map Grid.toRows)
private def box22007_7_gram21_run64 : Option (Grid 12) := box22007_7_gram21_run64Rows.map Grid.ofRows
private theorem box22007_7_gram21_run64_eq : (box22007_7_gram21_run32.bind (run row22007Orientation.signs 32 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940)) = box22007_7_gram21_run64 := by decide +kernel

private def box22007_7_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram21_run64.bind (run row22007Orientation.signs 13 0x95a0a950a94095baa5b9a0b9a586a086a9b5b065904385328671))).map Grid.toRows)
private def box22007_7_gram21_run96 : Option (Grid 12) := box22007_7_gram21_run96Rows.map Grid.ofRows
private theorem box22007_7_gram21_run96_eq : (box22007_7_gram21_run64.bind (run row22007Orientation.signs 13 0x95a0a950a94095baa5b9a0b9a586a086a9b5b065904385328671)) = box22007_7_gram21_run96 := by decide +kernel

private theorem box22007_7_gram21_run : box22007_7_gram19_right.bind (run row22007Orientation.signs 109 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a064904361828532843281328032867182717451405143218021b6909460652054764276b065a6849043617275328432813282717451405154217321532143215021b690946071203210) = box22007_7_gram21_run96 :=
  run_from_eq row22007Orientation.signs 32 77 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a064904361828532843281328032867182717451405143218021b6909460652054764276b065a6849043617275328432813282717451405154217321532143215021b690946071203210 box22007_7_gram21_run0_eq (run_from_eq row22007Orientation.signs 32 45 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a0649043618285328432 box22007_7_gram21_run32_eq (run_from_eq row22007Orientation.signs 32 13 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940 box22007_7_gram21_run64_eq (box22007_7_gram21_run96_eq)))

def box22007_7_gram21 : Tree 12 := .close 109 0x95a0a950a94095baa5b9a0b9a586a086a9b5b0659043853286718271405143218021b69095609460a940a64095baa5b985a6a586a08654764276a9b5a06590436182b0528532813286718271745140514321802195609460a940a640a586a08654764276b265a06590436182853281328032867182717451405143218021b6909460a640a586a08654764276b065a684a064904361828532843281328032867182717451405143218021b6909460652054764276b065a6849043617275328432813282717451405154217321532143215021b690946071203210
private theorem box22007_7_gram21_checked : box22007_7_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram21_run (by decide +kernel)

def box22007_7_gram19 : Tree 12 := .split 48 0x42768675b065904381328271946074609043813282714051432194605476427690438132827140514321946074605476427690438132827140519460746054769043813282714051432194607460547640516520607285327532745173217120 1 2 (74274813856954) box22007_7_gram20 box22007_7_gram21
private theorem box22007_7_gram19_checked : box22007_7_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram19_run box22007_7_gram19_left_eq box22007_7_gram19_right_eq box22007_7_gram20_checked box22007_7_gram21_checked

def box22007_7_gram15 : Tree 12 := .split 4 0x5421532150213210 0 7 (191818979543469) box22007_7_gram16 box22007_7_gram19
private theorem box22007_7_gram15_checked : box22007_7_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram15_run box22007_7_gram15_left_eq box22007_7_gram15_right_eq box22007_7_gram16_checked box22007_7_gram19_checked

def box22007_7_gram13 : Tree 12 := .split 4 0x6543867282717120 1 2 (66585502695280) box22007_7_gram14 box22007_7_gram15
private theorem box22007_7_gram13_checked : box22007_7_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram13_run box22007_7_gram13_left_eq box22007_7_gram13_right_eq box22007_7_gram14_checked box22007_7_gram15_checked

def box22007_7_gram5 : Tree 12 := .split 6 0x543253214321321021533210 0 7 (176894588692962) box22007_7_gram6 box22007_7_gram13
theorem box22007_7_gram5_checked : box22007_7_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram5_run box22007_7_gram5_left_eq box22007_7_gram5_right_eq box22007_7_gram6_checked box22007_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
