module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box05.Bounds

/-! # Gram checks for row 22007 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram4_left.bind (run row22007Orientation.signs 5 0x21536543543243213210))).map Grid.toRows)
private def box22007_5_gram5_run0 : Option (Grid 12) := box22007_5_gram5_run0Rows.map Grid.ofRows
private theorem box22007_5_gram5_run0_eq : (box22007_5_gram4_left.bind (run row22007Orientation.signs 5 0x21536543543243213210)) = box22007_5_gram5_run0 := by decide +kernel

private theorem box22007_5_gram5_run : box22007_5_gram4_left.bind (run row22007Orientation.signs 5 0x21536543543243213210) = box22007_5_gram5_run0 :=
  box22007_5_gram5_run0_eq

private def box22007_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram5_run0 0 0 0 7 (178630717342192) false).map Grid.toRows)
private def box22007_5_gram5_left : Option (Grid 12) := box22007_5_gram5_leftRows.map Grid.ofRows
private theorem box22007_5_gram5_left_eq : splitChild? row22007Orientation.signs box22007_5_gram5_run0 0 0 0 7 (178630717342192) false = box22007_5_gram5_left := by decide +kernel

private def box22007_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram5_run0 0 0 0 7 (178630717342192) true).map Grid.toRows)
private def box22007_5_gram5_right : Option (Grid 12) := box22007_5_gram5_rightRows.map Grid.ofRows
private theorem box22007_5_gram5_right_eq : splitChild? row22007Orientation.signs box22007_5_gram5_run0 0 0 0 7 (178630717342192) true = box22007_5_gram5_right := by decide +kernel

private def box22007_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram5_left.bind (run row22007Orientation.signs 3 0x617260727120))).map Grid.toRows)
private def box22007_5_gram6_run0 : Option (Grid 12) := box22007_5_gram6_run0Rows.map Grid.ofRows
private theorem box22007_5_gram6_run0_eq : (box22007_5_gram5_left.bind (run row22007Orientation.signs 3 0x617260727120)) = box22007_5_gram6_run0 := by decide +kernel

private theorem box22007_5_gram6_run : box22007_5_gram5_left.bind (run row22007Orientation.signs 3 0x617260727120) = box22007_5_gram6_run0 :=
  box22007_5_gram6_run0_eq

private def box22007_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram6_run0 0 0 1 2 (64924828172240) false).map Grid.toRows)
private def box22007_5_gram6_left : Option (Grid 12) := box22007_5_gram6_leftRows.map Grid.ofRows
private theorem box22007_5_gram6_left_eq : splitChild? row22007Orientation.signs box22007_5_gram6_run0 0 0 1 2 (64924828172240) false = box22007_5_gram6_left := by decide +kernel

private def box22007_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram6_run0 0 0 1 2 (64924828172240) true).map Grid.toRows)
private def box22007_5_gram6_right : Option (Grid 12) := box22007_5_gram6_rightRows.map Grid.ofRows
private theorem box22007_5_gram6_right_eq : splitChild? row22007Orientation.signs box22007_5_gram6_run0 0 0 1 2 (64924828172240) true = box22007_5_gram6_right := by decide +kernel

private def box22007_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram6_left.bind (run row22007Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box22007_5_gram7_run0 : Option (Grid 12) := box22007_5_gram7_run0Rows.map Grid.ofRows
private theorem box22007_5_gram7_run0_eq : (box22007_5_gram6_left.bind (run row22007Orientation.signs 5 0x50212150502121303251)) = box22007_5_gram7_run0 := by decide +kernel

private theorem box22007_5_gram7_run : box22007_5_gram6_left.bind (run row22007Orientation.signs 5 0x50212150502121303251) = box22007_5_gram7_run0 :=
  box22007_5_gram7_run0_eq

def box22007_5_gram7 : Tree 12 := .close 5 0x50212150502121303251
private theorem box22007_5_gram7_checked : box22007_5_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram7_run (by decide +kernel)

private def box22007_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram6_right.bind (run row22007Orientation.signs 16 0x4276716490436172946074608632405165418231542153215021632071203210))).map Grid.toRows)
private def box22007_5_gram8_run0 : Option (Grid 12) := box22007_5_gram8_run0Rows.map Grid.ofRows
private theorem box22007_5_gram8_run0_eq : (box22007_5_gram6_right.bind (run row22007Orientation.signs 16 0x4276716490436172946074608632405165418231542153215021632071203210)) = box22007_5_gram8_run0 := by decide +kernel

private theorem box22007_5_gram8_run : box22007_5_gram6_right.bind (run row22007Orientation.signs 16 0x4276716490436172946074608632405165418231542153215021632071203210) = box22007_5_gram8_run0 :=
  box22007_5_gram8_run0_eq

private def box22007_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram8_run0 0 0 0 7 (164943826723233) false).map Grid.toRows)
private def box22007_5_gram8_left : Option (Grid 12) := box22007_5_gram8_leftRows.map Grid.ofRows
private theorem box22007_5_gram8_left_eq : splitChild? row22007Orientation.signs box22007_5_gram8_run0 0 0 0 7 (164943826723233) false = box22007_5_gram8_left := by decide +kernel

private def box22007_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram8_run0 0 0 0 7 (164943826723233) true).map Grid.toRows)
private def box22007_5_gram8_right : Option (Grid 12) := box22007_5_gram8_rightRows.map Grid.ofRows
private theorem box22007_5_gram8_right_eq : splitChild? row22007Orientation.signs box22007_5_gram8_run0 0 0 0 7 (164943826723233) true = box22007_5_gram8_right := by decide +kernel

private def box22007_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram8_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143904361724062a0428532803286718271405165415421432194607460426065206120a2874076a764716490436172607254328271405154214321946074607120))).map Grid.toRows)
private def box22007_5_gram9_run0 : Option (Grid 12) := box22007_5_gram9_run0Rows.map Grid.ofRows
private theorem box22007_5_gram9_run0_eq : (box22007_5_gram8_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143904361724062a0428532803286718271405165415421432194607460426065206120a2874076a764716490436172607254328271405154214321946074607120)) = box22007_5_gram9_run0 := by decide +kernel

private def box22007_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram9_run0.bind (run row22007Orientation.signs 24 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143))).map Grid.toRows)
private def box22007_5_gram9_run32 : Option (Grid 12) := box22007_5_gram9_run32Rows.map Grid.ofRows
private theorem box22007_5_gram9_run32_eq : (box22007_5_gram9_run0.bind (run row22007Orientation.signs 24 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143)) = box22007_5_gram9_run32 := by decide +kernel

private theorem box22007_5_gram9_run : box22007_5_gram8_left.bind (run row22007Orientation.signs 56 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143904361724062a0428532803286718271405165415421432194607460426065206120a2874076a764716490436172607254328271405154214321946074607120) = box22007_5_gram9_run32 :=
  run_from_eq row22007Orientation.signs 32 24 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143904361724062a0428532803286718271405165415421432194607460426065206120a2874076a764716490436172607254328271405154214321946074607120 box22007_5_gram9_run0_eq (box22007_5_gram9_run32_eq)

def box22007_5_gram9 : Tree 12 := .close 56 0xa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a76471649143904361724062a0428532803286718271405165415421432194607460426065206120a2874076a764716490436172607254328271405154214321946074607120
private theorem box22007_5_gram9_checked : box22007_5_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram9_run (by decide +kernel)

private def box22007_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram8_right.bind (run row22007Orientation.signs 21 0xb695956095109043946091439043b05240515421432194604276b2659043432174606520607240515421))).map Grid.toRows)
private def box22007_5_gram10_run0 : Option (Grid 12) := box22007_5_gram10_run0Rows.map Grid.ofRows
private theorem box22007_5_gram10_run0_eq : (box22007_5_gram8_right.bind (run row22007Orientation.signs 21 0xb695956095109043946091439043b05240515421432194604276b2659043432174606520607240515421)) = box22007_5_gram10_run0 := by decide +kernel

private theorem box22007_5_gram10_run : box22007_5_gram8_right.bind (run row22007Orientation.signs 21 0xb695956095109043946091439043b05240515421432194604276b2659043432174606520607240515421) = box22007_5_gram10_run0 :=
  box22007_5_gram10_run0_eq

private def box22007_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram10_run0 0 0 1 2 (72677127836684) false).map Grid.toRows)
private def box22007_5_gram10_left : Option (Grid 12) := box22007_5_gram10_leftRows.map Grid.ofRows
private theorem box22007_5_gram10_left_eq : splitChild? row22007Orientation.signs box22007_5_gram10_run0 0 0 1 2 (72677127836684) false = box22007_5_gram10_left := by decide +kernel

private def box22007_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram10_run0 0 0 1 2 (72677127836684) true).map Grid.toRows)
private def box22007_5_gram10_right : Option (Grid 12) := box22007_5_gram10_rightRows.map Grid.ofRows
private theorem box22007_5_gram10_right_eq : splitChild? row22007Orientation.signs box22007_5_gram10_run0 0 0 1 2 (72677127836684) true = box22007_5_gram10_right := by decide +kernel

private def box22007_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram10_left.bind (run row22007Orientation.signs 26 0x40b9b4a8b865b065b8a48493904385328432987182714321b690b49097609460b065813286718271405165415421502171206120))).map Grid.toRows)
private def box22007_5_gram11_run0 : Option (Grid 12) := box22007_5_gram11_run0Rows.map Grid.ofRows
private theorem box22007_5_gram11_run0_eq : (box22007_5_gram10_left.bind (run row22007Orientation.signs 26 0x40b9b4a8b865b065b8a48493904385328432987182714321b690b49097609460b065813286718271405165415421502171206120)) = box22007_5_gram11_run0 := by decide +kernel

private theorem box22007_5_gram11_run : box22007_5_gram10_left.bind (run row22007Orientation.signs 26 0x40b9b4a8b865b065b8a48493904385328432987182714321b690b49097609460b065813286718271405165415421502171206120) = box22007_5_gram11_run0 :=
  box22007_5_gram11_run0_eq

def box22007_5_gram11 : Tree 12 := .close 26 0x40b9b4a8b865b065b8a48493904385328432987182714321b690b49097609460b065813286718271405165415421502171206120
private theorem box22007_5_gram11_checked : box22007_5_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram11_run (by decide +kernel)

private def box22007_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram10_right.bind (run row22007Orientation.signs 26 0x40b9b4a8b865b065b8a4b690b4909460b06584939043b05285328432987186718271405165415421532143215021712061203210))).map Grid.toRows)
private def box22007_5_gram12_run0 : Option (Grid 12) := box22007_5_gram12_run0Rows.map Grid.ofRows
private theorem box22007_5_gram12_run0_eq : (box22007_5_gram10_right.bind (run row22007Orientation.signs 26 0x40b9b4a8b865b065b8a4b690b4909460b06584939043b05285328432987186718271405165415421532143215021712061203210)) = box22007_5_gram12_run0 := by decide +kernel

private theorem box22007_5_gram12_run : box22007_5_gram10_right.bind (run row22007Orientation.signs 26 0x40b9b4a8b865b065b8a4b690b4909460b06584939043b05285328432987186718271405165415421532143215021712061203210) = box22007_5_gram12_run0 :=
  box22007_5_gram12_run0_eq

def box22007_5_gram12 : Tree 12 := .close 26 0x40b9b4a8b865b065b8a4b690b4909460b06584939043b05285328432987186718271405165415421532143215021712061203210
private theorem box22007_5_gram12_checked : box22007_5_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box22007_5_gram12_run (by decide +kernel)

def box22007_5_gram10 : Tree 12 := .split 21 0xb695956095109043946091439043b05240515421432194604276b2659043432174606520607240515421 1 2 (72677127836684) box22007_5_gram11 box22007_5_gram12
private theorem box22007_5_gram10_checked : box22007_5_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram10_run box22007_5_gram10_left_eq box22007_5_gram10_right_eq box22007_5_gram11_checked box22007_5_gram12_checked

def box22007_5_gram8 : Tree 12 := .split 16 0x4276716490436172946074608632405165418231542153215021632071203210 0 7 (164943826723233) box22007_5_gram9 box22007_5_gram10
private theorem box22007_5_gram8_checked : box22007_5_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram8_run box22007_5_gram8_left_eq box22007_5_gram8_right_eq box22007_5_gram9_checked box22007_5_gram10_checked

def box22007_5_gram6 : Tree 12 := .split 3 0x617260727120 1 2 (64924828172240) box22007_5_gram7 box22007_5_gram8
private theorem box22007_5_gram6_checked : box22007_5_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_5_gram6_run box22007_5_gram6_left_eq box22007_5_gram6_right_eq box22007_5_gram7_checked box22007_5_gram8_checked

private def box22007_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram5_right.bind (run row22007Orientation.signs 3 0x867282717120))).map Grid.toRows)
private def box22007_5_gram13_run0 : Option (Grid 12) := box22007_5_gram13_run0Rows.map Grid.ofRows
private theorem box22007_5_gram13_run0_eq : (box22007_5_gram5_right.bind (run row22007Orientation.signs 3 0x867282717120)) = box22007_5_gram13_run0 := by decide +kernel

private theorem box22007_5_gram13_run : box22007_5_gram5_right.bind (run row22007Orientation.signs 3 0x867282717120) = box22007_5_gram13_run0 :=
  box22007_5_gram13_run0_eq

private def box22007_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram13_run0 0 0 1 2 (64924828172240) false).map Grid.toRows)
private def box22007_5_gram13_left : Option (Grid 12) := box22007_5_gram13_leftRows.map Grid.ofRows
private theorem box22007_5_gram13_left_eq : splitChild? row22007Orientation.signs box22007_5_gram13_run0 0 0 1 2 (64924828172240) false = box22007_5_gram13_left := by decide +kernel

private def box22007_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram13_run0 0 0 1 2 (64924828172240) true).map Grid.toRows)
private def box22007_5_gram13_right : Option (Grid 12) := box22007_5_gram13_rightRows.map Grid.ofRows
private theorem box22007_5_gram13_right_eq : splitChild? row22007Orientation.signs box22007_5_gram13_run0 0 0 1 2 (64924828172240) true = box22007_5_gram13_right := by decide +kernel

private def box22007_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram13_left.bind (run row22007Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box22007_5_gram14_run0 : Option (Grid 12) := box22007_5_gram14_run0Rows.map Grid.ofRows
private theorem box22007_5_gram14_run0_eq : (box22007_5_gram13_left.bind (run row22007Orientation.signs 5 0x50212150502121303251)) = box22007_5_gram14_run0 := by decide +kernel

private theorem box22007_5_gram14_run : box22007_5_gram13_left.bind (run row22007Orientation.signs 5 0x50212150502121303251) = box22007_5_gram14_run0 :=
  box22007_5_gram14_run0_eq

def box22007_5_gram14 : Tree 12 := .close 5 0x50212150502121303251
private theorem box22007_5_gram14_checked : box22007_5_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram14_run (by decide +kernel)

private def box22007_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram13_right.bind (run row22007Orientation.signs 4 0x5421532150213210))).map Grid.toRows)
private def box22007_5_gram15_run0 : Option (Grid 12) := box22007_5_gram15_run0Rows.map Grid.ofRows
private theorem box22007_5_gram15_run0_eq : (box22007_5_gram13_right.bind (run row22007Orientation.signs 4 0x5421532150213210)) = box22007_5_gram15_run0 := by decide +kernel

private theorem box22007_5_gram15_run : box22007_5_gram13_right.bind (run row22007Orientation.signs 4 0x5421532150213210) = box22007_5_gram15_run0 :=
  box22007_5_gram15_run0_eq

private def box22007_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram15_run0 0 0 0 7 (192317607961151) false).map Grid.toRows)
private def box22007_5_gram15_left : Option (Grid 12) := box22007_5_gram15_leftRows.map Grid.ofRows
private theorem box22007_5_gram15_left_eq : splitChild? row22007Orientation.signs box22007_5_gram15_run0 0 0 0 7 (192317607961151) false = box22007_5_gram15_left := by decide +kernel

private def box22007_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram15_run0 0 0 0 7 (192317607961151) true).map Grid.toRows)
private def box22007_5_gram15_right : Option (Grid 12) := box22007_5_gram15_rightRows.map Grid.ofRows
private theorem box22007_5_gram15_right_eq : splitChild? row22007Orientation.signs box22007_5_gram15_run0 0 0 0 7 (192317607961151) true = box22007_5_gram15_right := by decide +kernel

private def box22007_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram15_left.bind (run row22007Orientation.signs 30 0xa68490438432867182714051542143219460427690438132827194607460904381324051542143214276746082714051652061726072813282717120))).map Grid.toRows)
private def box22007_5_gram16_run0 : Option (Grid 12) := box22007_5_gram16_run0Rows.map Grid.ofRows
private theorem box22007_5_gram16_run0_eq : (box22007_5_gram15_left.bind (run row22007Orientation.signs 30 0xa68490438432867182714051542143219460427690438132827194607460904381324051542143214276746082714051652061726072813282717120)) = box22007_5_gram16_run0 := by decide +kernel

private theorem box22007_5_gram16_run : box22007_5_gram15_left.bind (run row22007Orientation.signs 30 0xa68490438432867182714051542143219460427690438132827194607460904381324051542143214276746082714051652061726072813282717120) = box22007_5_gram16_run0 :=
  box22007_5_gram16_run0_eq

private def box22007_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram16_run0 0 0 1 2 (72677127836684) false).map Grid.toRows)
private def box22007_5_gram16_left : Option (Grid 12) := box22007_5_gram16_leftRows.map Grid.ofRows
private theorem box22007_5_gram16_left_eq : splitChild? row22007Orientation.signs box22007_5_gram16_run0 0 0 1 2 (72677127836684) false = box22007_5_gram16_left := by decide +kernel

private def box22007_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram16_run0 0 0 1 2 (72677127836684) true).map Grid.toRows)
private def box22007_5_gram16_right : Option (Grid 12) := box22007_5_gram16_rightRows.map Grid.ofRows
private theorem box22007_5_gram16_right_eq : splitChild? row22007Orientation.signs box22007_5_gram16_run0 0 0 1 2 (72677127836684) true = box22007_5_gram16_right := by decide +kernel

private def box22007_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram16_left.bind (run row22007Orientation.signs 32 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a2419560a940a6406520a586a186a0868675a684a064a154a28390436172a34285327532843281328032867182714051542173215321432150219460712061203210))).map Grid.toRows)
private def box22007_5_gram17_run0 : Option (Grid 12) := box22007_5_gram17_run0Rows.map Grid.ofRows
private theorem box22007_5_gram17_run0_eq : (box22007_5_gram16_left.bind (run row22007Orientation.signs 32 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a2419560a940a6406520a586a186a0868675a684a064a154a28390436172a34285327532843281328032867182714051542173215321432150219460712061203210)) = box22007_5_gram17_run0 := by decide +kernel

private def box22007_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram17_run0.bind (run row22007Orientation.signs 13 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a241))).map Grid.toRows)
private def box22007_5_gram17_run32 : Option (Grid 12) := box22007_5_gram17_run32Rows.map Grid.ofRows
private theorem box22007_5_gram17_run32_eq : (box22007_5_gram17_run0.bind (run row22007Orientation.signs 13 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a241)) = box22007_5_gram17_run32 := by decide +kernel

private theorem box22007_5_gram17_run : box22007_5_gram16_left.bind (run row22007Orientation.signs 45 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a2419560a940a6406520a586a186a0868675a684a064a154a28390436172a34285327532843281328032867182714051542173215321432150219460712061203210) = box22007_5_gram17_run32 :=
  run_from_eq row22007Orientation.signs 32 13 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a2419560a940a6406520a586a186a0868675a684a064a154a28390436172a34285327532843281328032867182714051542173215321432150219460712061203210 box22007_5_gram17_run0_eq (box22007_5_gram17_run32_eq)

def box22007_5_gram17 : Tree 12 := .close 45 0xa253a243a382a3428271a251a5b9a586a286a186a9b58671a2419560a940a6406520a586a186a0868675a684a064a154a28390436172a34285327532843281328032867182714051542173215321432150219460712061203210
private theorem box22007_5_gram17_checked : box22007_5_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram17_run (by decide +kernel)

private def box22007_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram16_right.bind (run row22007Orientation.signs 32 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5a264a154853281328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_5_gram18_run0 : Option (Grid 12) := box22007_5_gram18_run0Rows.map Grid.ofRows
private theorem box22007_5_gram18_run0_eq : (box22007_5_gram16_right.bind (run row22007Orientation.signs 32 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5a264a154853281328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_5_gram18_run0 := by decide +kernel

private def box22007_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram18_run0.bind (run row22007Orientation.signs 13 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5))).map Grid.toRows)
private def box22007_5_gram18_run32 : Option (Grid 12) := box22007_5_gram18_run32Rows.map Grid.ofRows
private theorem box22007_5_gram18_run32_eq : (box22007_5_gram18_run0.bind (run row22007Orientation.signs 13 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5)) = box22007_5_gram18_run32 := by decide +kernel

private theorem box22007_5_gram18_run : box22007_5_gram16_right.bind (run row22007Orientation.signs 45 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5a264a154853281328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210) = box22007_5_gram18_run32 :=
  run_from_eq row22007Orientation.signs 32 13 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5a264a154853281328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210 box22007_5_gram18_run0_eq (box22007_5_gram18_run32_eq)

def box22007_5_gram18 : Tree 12 := .close 45 0xa54343a2a382a3528271a2515421a5b9a586a286a1864276a9b5a264a154853281328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_5_gram18_checked : box22007_5_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box22007_5_gram18_run (by decide +kernel)

def box22007_5_gram16 : Tree 12 := .split 30 0xa68490438432867182714051542143219460427690438132827194607460904381324051542143214276746082714051652061726072813282717120 1 2 (72677127836684) box22007_5_gram17 box22007_5_gram18
private theorem box22007_5_gram16_checked : box22007_5_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box22007_5_gram16_run box22007_5_gram16_left_eq box22007_5_gram16_right_eq box22007_5_gram17_checked box22007_5_gram18_checked

private def box22007_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram15_right.bind (run row22007Orientation.signs 32 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065a283904385328132827140514321b6909460746054764276b0659043813282714051432194607460547681328271405165206072753281328271745173217120))).map Grid.toRows)
private def box22007_5_gram19_run0 : Option (Grid 12) := box22007_5_gram19_run0Rows.map Grid.ofRows
private theorem box22007_5_gram19_run0_eq : (box22007_5_gram15_right.bind (run row22007Orientation.signs 32 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065a283904385328132827140514321b6909460746054764276b0659043813282714051432194607460547681328271405165206072753281328271745173217120)) = box22007_5_gram19_run0 := by decide +kernel

private def box22007_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram19_run0.bind (run row22007Orientation.signs 19 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065))).map Grid.toRows)
private def box22007_5_gram19_run32 : Option (Grid 12) := box22007_5_gram19_run32Rows.map Grid.ofRows
private theorem box22007_5_gram19_run32_eq : (box22007_5_gram19_run0.bind (run row22007Orientation.signs 19 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065)) = box22007_5_gram19_run32 := by decide +kernel

private theorem box22007_5_gram19_run : box22007_5_gram15_right.bind (run row22007Orientation.signs 51 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065a283904385328132827140514321b6909460746054764276b0659043813282714051432194607460547681328271405165206072753281328271745173217120) = box22007_5_gram19_run32 :=
  run_from_eq row22007Orientation.signs 32 19 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065a283904385328132827140514321b6909460746054764276b0659043813282714051432194607460547681328271405165206072753281328271745173217120 box22007_5_gram19_run0_eq (box22007_5_gram19_run32_eq)

private def box22007_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram19_run32 0 0 1 2 (72677127836684) false).map Grid.toRows)
private def box22007_5_gram19_left : Option (Grid 12) := box22007_5_gram19_leftRows.map Grid.ofRows
private theorem box22007_5_gram19_left_eq : splitChild? row22007Orientation.signs box22007_5_gram19_run32 0 0 1 2 (72677127836684) false = box22007_5_gram19_left := by decide +kernel

private def box22007_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram19_run32 0 0 1 2 (72677127836684) true).map Grid.toRows)
private def box22007_5_gram19_right : Option (Grid 12) := box22007_5_gram19_rightRows.map Grid.ofRows
private theorem box22007_5_gram19_right_eq : splitChild? row22007Orientation.signs box22007_5_gram19_run32 0 0 1 2 (72677127836684) true = box22007_5_gram19_right := by decide +kernel

private def box22007_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram19_left.bind (run row22007Orientation.signs 32 0x21a8a28585a482a4a15454a342a3a253a543a3828532843281328271432154764276a2b5b265a584a284a243a3826572a3428532753284328132827174515421732153214321b69071203210))).map Grid.toRows)
private def box22007_5_gram20_run0 : Option (Grid 12) := box22007_5_gram20_run0Rows.map Grid.ofRows
private theorem box22007_5_gram20_run0_eq : (box22007_5_gram19_left.bind (run row22007Orientation.signs 32 0x21a8a28585a482a4a15454a342a3a253a543a3828532843281328271432154764276a2b5b265a584a284a243a3826572a3428532753284328132827174515421732153214321b69071203210)) = box22007_5_gram20_run0 := by decide +kernel

private def box22007_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram20_run0.bind (run row22007Orientation.signs 6 0x21a8a28585a482a4a15454a3))).map Grid.toRows)
private def box22007_5_gram20_run32 : Option (Grid 12) := box22007_5_gram20_run32Rows.map Grid.ofRows
private theorem box22007_5_gram20_run32_eq : (box22007_5_gram20_run0.bind (run row22007Orientation.signs 6 0x21a8a28585a482a4a15454a3)) = box22007_5_gram20_run32 := by decide +kernel

private theorem box22007_5_gram20_run : box22007_5_gram19_left.bind (run row22007Orientation.signs 38 0x21a8a28585a482a4a15454a342a3a253a543a3828532843281328271432154764276a2b5b265a584a284a243a3826572a3428532753284328132827174515421732153214321b69071203210) = box22007_5_gram20_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0x21a8a28585a482a4a15454a342a3a253a543a3828532843281328271432154764276a2b5b265a584a284a243a3826572a3428532753284328132827174515421732153214321b69071203210 box22007_5_gram20_run0_eq (box22007_5_gram20_run32_eq)

def box22007_5_gram20 : Tree 12 := .close 38 0x21a8a28585a482a4a15454a342a3a253a543a3828532843281328271432154764276a2b5b265a584a284a243a3826572a3428532753284328132827174515421732153214321b69071203210
private theorem box22007_5_gram20_checked : box22007_5_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram20_run (by decide +kernel)

private def box22007_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram19_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586719560a940a640a586a086a0659043618285328132867182719460a6406520a586a086a684a0839043a3826182a34284328132803286718271405154215321432180215021712061203210))).map Grid.toRows)
private def box22007_5_gram21_run0 : Option (Grid 12) := box22007_5_gram21_run0Rows.map Grid.ofRows
private theorem box22007_5_gram21_run0_eq : (box22007_5_gram19_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586719560a940a640a586a086a0659043618285328132867182719460a6406520a586a086a684a0839043a3826182a34284328132803286718271405154215321432180215021712061203210)) = box22007_5_gram21_run0 := by decide +kernel

private def box22007_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram21_run0.bind (run row22007Orientation.signs 9 0xa5b9a586a9b586719560a940a640a586a086))).map Grid.toRows)
private def box22007_5_gram21_run32 : Option (Grid 12) := box22007_5_gram21_run32Rows.map Grid.ofRows
private theorem box22007_5_gram21_run32_eq : (box22007_5_gram21_run0.bind (run row22007Orientation.signs 9 0xa5b9a586a9b586719560a940a640a586a086)) = box22007_5_gram21_run32 := by decide +kernel

private theorem box22007_5_gram21_run : box22007_5_gram19_right.bind (run row22007Orientation.signs 41 0xa5b9a586a9b586719560a940a640a586a086a0659043618285328132867182719460a6406520a586a086a684a0839043a3826182a34284328132803286718271405154215321432180215021712061203210) = box22007_5_gram21_run32 :=
  run_from_eq row22007Orientation.signs 32 9 0xa5b9a586a9b586719560a940a640a586a086a0659043618285328132867182719460a6406520a586a086a684a0839043a3826182a34284328132803286718271405154215321432180215021712061203210 box22007_5_gram21_run0_eq (box22007_5_gram21_run32_eq)

def box22007_5_gram21 : Tree 12 := .close 41 0xa5b9a586a9b586719560a940a640a586a086a0659043618285328132867182719460a6406520a586a086a684a0839043a3826182a34284328132803286718271405154215321432180215021712061203210
private theorem box22007_5_gram21_checked : box22007_5_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box22007_5_gram21_run (by decide +kernel)

def box22007_5_gram19 : Tree 12 := .split 51 0xa2b5b265a5864276a684a2839043a34285328432813282714321b6909460746042768675b065a283904385328132827140514321b6909460746054764276b0659043813282714051432194607460547681328271405165206072753281328271745173217120 1 2 (72677127836684) box22007_5_gram20 box22007_5_gram21
private theorem box22007_5_gram19_checked : box22007_5_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram19_run box22007_5_gram19_left_eq box22007_5_gram19_right_eq box22007_5_gram20_checked box22007_5_gram21_checked

def box22007_5_gram15 : Tree 12 := .split 4 0x5421532150213210 0 7 (192317607961151) box22007_5_gram16 box22007_5_gram19
private theorem box22007_5_gram15_checked : box22007_5_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram15_run box22007_5_gram15_left_eq box22007_5_gram15_right_eq box22007_5_gram16_checked box22007_5_gram19_checked

def box22007_5_gram13 : Tree 12 := .split 3 0x867282717120 1 2 (64924828172240) box22007_5_gram14 box22007_5_gram15
private theorem box22007_5_gram13_checked : box22007_5_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram13_run box22007_5_gram13_left_eq box22007_5_gram13_right_eq box22007_5_gram14_checked box22007_5_gram15_checked

def box22007_5_gram5 : Tree 12 := .split 5 0x21536543543243213210 0 7 (178630717342192) box22007_5_gram6 box22007_5_gram13
theorem box22007_5_gram5_checked : box22007_5_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_5_gram5_run box22007_5_gram5_left_eq box22007_5_gram5_right_eq box22007_5_gram6_checked box22007_5_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
