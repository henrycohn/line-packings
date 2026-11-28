module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.Bounds

/-! # Gram checks for row 22007 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram4_left.bind (run row22007Orientation.signs 11 0x21535321502132102153654354323251532143213210))).map Grid.toRows)
private def box22007_3_gram5_run0 : Option (Grid 12) := box22007_3_gram5_run0Rows.map Grid.ofRows
private theorem box22007_3_gram5_run0_eq : (box22007_3_gram4_left.bind (run row22007Orientation.signs 11 0x21535321502132102153654354323251532143213210)) = box22007_3_gram5_run0 := by decide +kernel

private theorem box22007_3_gram5_run : box22007_3_gram4_left.bind (run row22007Orientation.signs 11 0x21535321502132102153654354323251532143213210) = box22007_3_gram5_run0 :=
  box22007_3_gram5_run0_eq

private def box22007_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram5_run0 0 0 0 7 (179025610617201) false).map Grid.toRows)
private def box22007_3_gram5_left : Option (Grid 12) := box22007_3_gram5_leftRows.map Grid.ofRows
private theorem box22007_3_gram5_left_eq : splitChild? row22007Orientation.signs box22007_3_gram5_run0 0 0 0 7 (179025610617201) false = box22007_3_gram5_left := by decide +kernel

private def box22007_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram5_run0 0 0 0 7 (179025610617201) true).map Grid.toRows)
private def box22007_3_gram5_right : Option (Grid 12) := box22007_3_gram5_rightRows.map Grid.ofRows
private theorem box22007_3_gram5_right_eq : splitChild? row22007Orientation.signs box22007_3_gram5_run0 0 0 0 7 (179025610617201) true = box22007_3_gram5_right := by decide +kernel

private def box22007_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram5_left.bind (run row22007Orientation.signs 18 0x904394609043405194609043543242769460746090434051543242769460746065206072))).map Grid.toRows)
private def box22007_3_gram6_run0 : Option (Grid 12) := box22007_3_gram6_run0Rows.map Grid.ofRows
private theorem box22007_3_gram6_run0_eq : (box22007_3_gram5_left.bind (run row22007Orientation.signs 18 0x904394609043405194609043543242769460746090434051543242769460746065206072)) = box22007_3_gram6_run0 := by decide +kernel

private theorem box22007_3_gram6_run : box22007_3_gram5_left.bind (run row22007Orientation.signs 18 0x904394609043405194609043543242769460746090434051543242769460746065206072) = box22007_3_gram6_run0 :=
  box22007_3_gram6_run0_eq

private def box22007_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram6_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box22007_3_gram6_left : Option (Grid 12) := box22007_3_gram6_leftRows.map Grid.ofRows
private theorem box22007_3_gram6_left_eq : splitChild? row22007Orientation.signs box22007_3_gram6_run0 0 0 1 2 (63275064930060) false = box22007_3_gram6_left := by decide +kernel

private def box22007_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram6_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box22007_3_gram6_right : Option (Grid 12) := box22007_3_gram6_rightRows.map Grid.ofRows
private theorem box22007_3_gram6_right_eq : splitChild? row22007Orientation.signs box22007_3_gram6_run0 0 0 1 2 (63275064930060) true = box22007_3_gram6_right := by decide +kernel

private def box22007_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram6_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b032803298718271405154315421532143215021956094604260213065207320632071203210b6958675a354915321539543904386726572634285327532543281328271435132514051543154217321532143215021956094607120))).map Grid.toRows)
private def box22007_3_gram7_run0 : Option (Grid 12) := box22007_3_gram7_run0Rows.map Grid.ofRows
private theorem box22007_3_gram7_run0_eq : (box22007_3_gram6_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b032803298718271405154315421532143215021956094604260213065207320632071203210b6958675a354915321539543904386726572634285327532543281328271435132514051543154217321532143215021956094607120)) = box22007_3_gram7_run0 := by decide +kernel

private def box22007_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram7_run0.bind (run row22007Orientation.signs 31 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b0328032987182714051543154215321432150219560946042602130))).map Grid.toRows)
private def box22007_3_gram7_run32 : Option (Grid 12) := box22007_3_gram7_run32Rows.map Grid.ofRows
private theorem box22007_3_gram7_run32_eq : (box22007_3_gram7_run0.bind (run row22007Orientation.signs 31 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b0328032987182714051543154215321432150219560946042602130)) = box22007_3_gram7_run32 := by decide +kernel

private theorem box22007_3_gram7_run : box22007_3_gram6_left.bind (run row22007Orientation.signs 63 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b032803298718271405154315421532143215021956094604260213065207320632071203210b6958675a354915321539543904386726572634285327532543281328271435132514051543154217321532143215021956094607120) = box22007_3_gram7_run32 :=
  run_from_eq row22007Orientation.signs 32 31 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b032803298718271405154315421532143215021956094604260213065207320632071203210b6958675a354915321539543904386726572634285327532543281328271435132514051543154217321532143215021956094607120 box22007_3_gram7_run0_eq (box22007_3_gram7_run32_eq)

def box22007_3_gram7 : Tree 12 := .close 63 0xb4a0b4909460a086b0958675b065a6848493a0838053954390438532753265328432b032803298718271405154315421532143215021956094604260213065207320632071203210b6958675a354915321539543904386726572634285327532543281328271435132514051543154217321532143215021956094607120
private theorem box22007_3_gram7_checked : box22007_3_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram7_run (by decide +kernel)

private def box22007_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram6_right.bind (run row22007Orientation.signs 31 0x7164904361727164617274604276716461724051542174604276716461724051542143217460427671646172867282714051542153215021746071203210))).map Grid.toRows)
private def box22007_3_gram8_run0 : Option (Grid 12) := box22007_3_gram8_run0Rows.map Grid.ofRows
private theorem box22007_3_gram8_run0_eq : (box22007_3_gram6_right.bind (run row22007Orientation.signs 31 0x7164904361727164617274604276716461724051542174604276716461724051542143217460427671646172867282714051542153215021746071203210)) = box22007_3_gram8_run0 := by decide +kernel

private theorem box22007_3_gram8_run : box22007_3_gram6_right.bind (run row22007Orientation.signs 31 0x7164904361727164617274604276716461724051542174604276716461724051542143217460427671646172867282714051542153215021746071203210) = box22007_3_gram8_run0 :=
  box22007_3_gram8_run0_eq

private def box22007_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram8_run0 0 0 0 7 (165905602542679) false).map Grid.toRows)
private def box22007_3_gram8_left : Option (Grid 12) := box22007_3_gram8_leftRows.map Grid.ofRows
private theorem box22007_3_gram8_left_eq : splitChild? row22007Orientation.signs box22007_3_gram8_run0 0 0 0 7 (165905602542679) false = box22007_3_gram8_left := by decide +kernel

private def box22007_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram8_run0 0 0 0 7 (165905602542679) true).map Grid.toRows)
private def box22007_3_gram8_right : Option (Grid 12) := box22007_3_gram8_rightRows.map Grid.ofRows
private theorem box22007_3_gram8_right_eq : splitChild? row22007Orientation.signs box22007_3_gram8_run0 0 0 0 7 (165905602542679) true = box22007_3_gram8_right := by decide +kernel

private def box22007_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram8_left.bind (run row22007Orientation.signs 32 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a7647164914390436172406281328032867182714051954165415421432197609560946074604260914061406520a087a58640768675a674a7647164917391439043617260728532753254328271405165415421732143219760946074607120))).map Grid.toRows)
private def box22007_3_gram9_run0 : Option (Grid 12) := box22007_3_gram9_run0Rows.map Grid.ofRows
private theorem box22007_3_gram9_run0_eq : (box22007_3_gram8_left.bind (run row22007Orientation.signs 32 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a7647164914390436172406281328032867182714051954165415421432197609560946074604260914061406520a087a58640768675a674a7647164917391439043617260728532753254328271405165415421732143219760946074607120)) = box22007_3_gram9_run0 := by decide +kernel

private def box22007_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram9_run0.bind (run row22007Orientation.signs 32 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a764716491439043617240628132803286718271405195416541542143219760))).map Grid.toRows)
private def box22007_3_gram9_run32 : Option (Grid 12) := box22007_3_gram9_run32Rows.map Grid.ofRows
private theorem box22007_3_gram9_run32_eq : (box22007_3_gram9_run0.bind (run row22007Orientation.signs 32 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a764716491439043617240628132803286718271405195416541542143219760)) = box22007_3_gram9_run32 := by decide +kernel

private def box22007_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram9_run32.bind (run row22007Orientation.signs 7 0xa9b5a58484938532843254329871))).map Grid.toRows)
private def box22007_3_gram9_run64 : Option (Grid 12) := box22007_3_gram9_run64Rows.map Grid.ofRows
private theorem box22007_3_gram9_run64_eq : (box22007_3_gram9_run32.bind (run row22007Orientation.signs 7 0xa9b5a58484938532843254329871)) = box22007_3_gram9_run64 := by decide +kernel

private theorem box22007_3_gram9_run : box22007_3_gram8_left.bind (run row22007Orientation.signs 71 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a7647164914390436172406281328032867182714051954165415421432197609560946074604260914061406520a087a58640768675a674a7647164917391439043617260728532753254328271405165415421732143219760946074607120) = box22007_3_gram9_run64 :=
  run_from_eq row22007Orientation.signs 32 39 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a7647164914390436172406281328032867182714051954165415421432197609560946074604260914061406520a087a58640768675a674a7647164917391439043617260728532753254328271405165415421732143219760946074607120 box22007_3_gram9_run0_eq (run_from_eq row22007Orientation.signs 32 7 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a764716491439043617240628132803286718271405195416541542143219760 box22007_3_gram9_run32_eq (box22007_3_gram9_run64_eq))

def box22007_3_gram9 : Tree 12 := .close 71 0xa9b5a584849385328432543298718271954154214321956094604260a940914054104310a5b9a086a9b5a974a674a7647164914390436172406281328032867182714051954165415421432197609560946074604260914061406520a087a58640768675a674a7647164917391439043617260728532753254328271405165415421732143219760946074607120
private theorem box22007_3_gram9_checked : box22007_3_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram9_run (by decide +kernel)

private def box22007_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram8_right.bind (run row22007Orientation.signs 32 0x40b9b4a8b865b065b8a48493843298718671b690b49097609460b0659043b052853282714051542143214276b695b265716491539560946074606520612095109143904360729460))).map Grid.toRows)
private def box22007_3_gram10_run0 : Option (Grid 12) := box22007_3_gram10_run0Rows.map Grid.ofRows
private theorem box22007_3_gram10_run0_eq : (box22007_3_gram8_right.bind (run row22007Orientation.signs 32 0x40b9b4a8b865b065b8a48493843298718671b690b49097609460b0659043b052853282714051542143214276b695b265716491539560946074606520612095109143904360729460)) = box22007_3_gram10_run0 := by decide +kernel

private def box22007_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram10_run0.bind (run row22007Orientation.signs 4 0x40b9b4a8b865b065))).map Grid.toRows)
private def box22007_3_gram10_run32 : Option (Grid 12) := box22007_3_gram10_run32Rows.map Grid.ofRows
private theorem box22007_3_gram10_run32_eq : (box22007_3_gram10_run0.bind (run row22007Orientation.signs 4 0x40b9b4a8b865b065)) = box22007_3_gram10_run32 := by decide +kernel

private theorem box22007_3_gram10_run : box22007_3_gram8_right.bind (run row22007Orientation.signs 36 0x40b9b4a8b865b065b8a48493843298718671b690b49097609460b0659043b052853282714051542143214276b695b265716491539560946074606520612095109143904360729460) = box22007_3_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 4 0x40b9b4a8b865b065b8a48493843298718671b690b49097609460b0659043b052853282714051542143214276b695b265716491539560946074606520612095109143904360729460 box22007_3_gram10_run0_eq (box22007_3_gram10_run32_eq)

def box22007_3_gram10 : Tree 12 := .close 36 0x40b9b4a8b865b065b8a48493843298718671b690b49097609460b0659043b052853282714051542143214276b695b265716491539560946074606520612095109143904360729460
private theorem box22007_3_gram10_checked : box22007_3_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box22007_3_gram10_run (by decide +kernel)

def box22007_3_gram8 : Tree 12 := .split 31 0x7164904361727164617274604276716461724051542174604276716461724051542143217460427671646172867282714051542153215021746071203210 0 7 (165905602542679) box22007_3_gram9 box22007_3_gram10
private theorem box22007_3_gram8_checked : box22007_3_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram8_run box22007_3_gram8_left_eq box22007_3_gram8_right_eq box22007_3_gram9_checked box22007_3_gram10_checked

def box22007_3_gram6 : Tree 12 := .split 18 0x904394609043405194609043543242769460746090434051543242769460746065206072 1 2 (63275064930060) box22007_3_gram7 box22007_3_gram8
private theorem box22007_3_gram6_checked : box22007_3_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_3_gram6_run box22007_3_gram6_left_eq box22007_3_gram6_right_eq box22007_3_gram7_checked box22007_3_gram8_checked

private def box22007_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram5_right.bind (run row22007Orientation.signs 9 0x813282718132827186726072813282717120))).map Grid.toRows)
private def box22007_3_gram11_run0 : Option (Grid 12) := box22007_3_gram11_run0Rows.map Grid.ofRows
private theorem box22007_3_gram11_run0_eq : (box22007_3_gram5_right.bind (run row22007Orientation.signs 9 0x813282718132827186726072813282717120)) = box22007_3_gram11_run0 := by decide +kernel

private theorem box22007_3_gram11_run : box22007_3_gram5_right.bind (run row22007Orientation.signs 9 0x813282718132827186726072813282717120) = box22007_3_gram11_run0 :=
  box22007_3_gram11_run0_eq

private def box22007_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram11_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box22007_3_gram11_left : Option (Grid 12) := box22007_3_gram11_leftRows.map Grid.ofRows
private theorem box22007_3_gram11_left_eq : splitChild? row22007Orientation.signs box22007_3_gram11_run0 0 0 1 2 (63275064930060) false = box22007_3_gram11_left := by decide +kernel

private def box22007_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram11_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box22007_3_gram11_right : Option (Grid 12) := box22007_3_gram11_rightRows.map Grid.ofRows
private theorem box22007_3_gram11_right_eq : splitChild? row22007Orientation.signs box22007_3_gram11_run0 0 0 1 2 (63275064930060) true = box22007_3_gram11_right := by decide +kernel

private def box22007_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram11_left.bind (run row22007Orientation.signs 32 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a283657285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120))).map Grid.toRows)
private def box22007_3_gram12_run0 : Option (Grid 12) := box22007_3_gram12_run0Rows.map Grid.ofRows
private theorem box22007_3_gram12_run0_eq : (box22007_3_gram11_left.bind (run row22007Orientation.signs 32 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a283657285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120)) = box22007_3_gram12_run0 := by decide +kernel

private def box22007_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram12_run0.bind (run row22007Orientation.signs 21 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a28365728532))).map Grid.toRows)
private def box22007_3_gram12_run32 : Option (Grid 12) := box22007_3_gram12_run32Rows.map Grid.ofRows
private theorem box22007_3_gram12_run32_eq : (box22007_3_gram12_run0.bind (run row22007Orientation.signs 21 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a28365728532)) = box22007_3_gram12_run32 := by decide +kernel

private theorem box22007_3_gram12_run : box22007_3_gram11_left.bind (run row22007Orientation.signs 53 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a283657285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120) = box22007_3_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a283657285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120 box22007_3_gram12_run0_eq (box22007_3_gram12_run32_eq)

def box22007_3_gram12 : Tree 12 := .close 53 0x84a284328271435142515421215071205310321054a842a8a586a2b58675b265a684a584a283657285327532843281328271543154217321532143215021b690213071203210a5868675b065a68421536572715285327532843281328271325173215321432150217120
private theorem box22007_3_gram12_checked : box22007_3_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram12_run (by decide +kernel)

private def box22007_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram11_right.bind (run row22007Orientation.signs 6 0x405165205421532150213210))).map Grid.toRows)
private def box22007_3_gram13_run0 : Option (Grid 12) := box22007_3_gram13_run0Rows.map Grid.ofRows
private theorem box22007_3_gram13_run0_eq : (box22007_3_gram11_right.bind (run row22007Orientation.signs 6 0x405165205421532150213210)) = box22007_3_gram13_run0 := by decide +kernel

private theorem box22007_3_gram13_run : box22007_3_gram11_right.bind (run row22007Orientation.signs 6 0x405165205421532150213210) = box22007_3_gram13_run0 :=
  box22007_3_gram13_run0_eq

private def box22007_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram13_run0 0 0 0 7 (192145618691723) false).map Grid.toRows)
private def box22007_3_gram13_left : Option (Grid 12) := box22007_3_gram13_leftRows.map Grid.ofRows
private theorem box22007_3_gram13_left_eq : splitChild? row22007Orientation.signs box22007_3_gram13_run0 0 0 0 7 (192145618691723) false = box22007_3_gram13_left := by decide +kernel

private def box22007_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram13_run0 0 0 0 7 (192145618691723) true).map Grid.toRows)
private def box22007_3_gram13_right : Option (Grid 12) := box22007_3_gram13_rightRows.map Grid.ofRows
private theorem box22007_3_gram13_right_eq : splitChild? row22007Orientation.signs box22007_3_gram13_run0 0 0 0 7 (192145618691723) true = box22007_3_gram13_right := by decide +kernel

private def box22007_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram13_left.bind (run row22007Orientation.signs 32 0xa586a68442769043853284328132867182714051542143219460746042769043618281328271405154214321946074604276b265813282714051542174606520427660728132827174607120))).map Grid.toRows)
private def box22007_3_gram14_run0 : Option (Grid 12) := box22007_3_gram14_run0Rows.map Grid.ofRows
private theorem box22007_3_gram14_run0_eq : (box22007_3_gram13_left.bind (run row22007Orientation.signs 32 0xa586a68442769043853284328132867182714051542143219460746042769043618281328271405154214321946074604276b265813282714051542174606520427660728132827174607120)) = box22007_3_gram14_run0 := by decide +kernel

private def box22007_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram14_run0.bind (run row22007Orientation.signs 6 0xa586a6844276904385328432))).map Grid.toRows)
private def box22007_3_gram14_run32 : Option (Grid 12) := box22007_3_gram14_run32Rows.map Grid.ofRows
private theorem box22007_3_gram14_run32_eq : (box22007_3_gram14_run0.bind (run row22007Orientation.signs 6 0xa586a6844276904385328432)) = box22007_3_gram14_run32 := by decide +kernel

private theorem box22007_3_gram14_run : box22007_3_gram13_left.bind (run row22007Orientation.signs 38 0xa586a68442769043853284328132867182714051542143219460746042769043618281328271405154214321946074604276b265813282714051542174606520427660728132827174607120) = box22007_3_gram14_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0xa586a68442769043853284328132867182714051542143219460746042769043618281328271405154214321946074604276b265813282714051542174606520427660728132827174607120 box22007_3_gram14_run0_eq (box22007_3_gram14_run32_eq)

private def box22007_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram14_run32 0 0 1 2 (71089674587993) false).map Grid.toRows)
private def box22007_3_gram14_left : Option (Grid 12) := box22007_3_gram14_leftRows.map Grid.ofRows
private theorem box22007_3_gram14_left_eq : splitChild? row22007Orientation.signs box22007_3_gram14_run32 0 0 1 2 (71089674587993) false = box22007_3_gram14_left := by decide +kernel

private def box22007_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram14_run32 0 0 1 2 (71089674587993) true).map Grid.toRows)
private def box22007_3_gram14_right : Option (Grid 12) := box22007_3_gram14_rightRows.map Grid.ofRows
private theorem box22007_3_gram14_right_eq : splitChild? row22007Orientation.signs box22007_3_gram14_run32 0 0 1 2 (71089674587993) true = box22007_3_gram14_right := by decide +kernel

private def box22007_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram14_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a0864276a2b58675b265a065a684a584a284a354a2839043618285327532843281328032867182714051654154217321532143218021502194607460712061203210))).map Grid.toRows)
private def box22007_3_gram15_run0 : Option (Grid 12) := box22007_3_gram15_run0Rows.map Grid.ofRows
private theorem box22007_3_gram15_run0_eq : (box22007_3_gram14_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a0864276a2b58675b265a065a684a584a284a354a2839043618285327532843281328032867182714051654154217321532143218021502194607460712061203210)) = box22007_3_gram15_run0 := by decide +kernel

private def box22007_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram15_run0.bind (run row22007Orientation.signs 20 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a086))).map Grid.toRows)
private def box22007_3_gram15_run32 : Option (Grid 12) := box22007_3_gram15_run32Rows.map Grid.ofRows
private theorem box22007_3_gram15_run32_eq : (box22007_3_gram15_run0.bind (run row22007Orientation.signs 20 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a086)) = box22007_3_gram15_run32 := by decide +kernel

private theorem box22007_3_gram15_run : box22007_3_gram14_left.bind (run row22007Orientation.signs 52 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a0864276a2b58675b265a065a684a584a284a354a2839043618285327532843281328032867182714051654154217321532143218021502194607460712061203210) = box22007_3_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a0864276a2b58675b265a065a684a584a284a354a2839043618285327532843281328032867182714051654154217321532143218021502194607460712061203210 box22007_3_gram15_run0_eq (box22007_3_gram15_run32_eq)

def box22007_3_gram15 : Tree 12 := .close 52 0x40a9a086a9b5a065a5439043a38286718271405154214321802195609460a940a640a3406520a0864276a2b58675b265a065a684a584a284a354a2839043618285327532843281328032867182714051654154217321532143218021502194607460712061203210
private theorem box22007_3_gram15_checked : box22007_3_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram15_run (by decide +kernel)

private def box22007_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram14_right.bind (run row22007Orientation.signs 27 0xa0b9a086b065a065b690a940a640a086b695b065a684a06495439043b052803286718271405154214321502195609460712061203210))).map Grid.toRows)
private def box22007_3_gram16_run0 : Option (Grid 12) := box22007_3_gram16_run0Rows.map Grid.ofRows
private theorem box22007_3_gram16_run0_eq : (box22007_3_gram14_right.bind (run row22007Orientation.signs 27 0xa0b9a086b065a065b690a940a640a086b695b065a684a06495439043b052803286718271405154214321502195609460712061203210)) = box22007_3_gram16_run0 := by decide +kernel

private theorem box22007_3_gram16_run : box22007_3_gram14_right.bind (run row22007Orientation.signs 27 0xa0b9a086b065a065b690a940a640a086b695b065a684a06495439043b052803286718271405154214321502195609460712061203210) = box22007_3_gram16_run0 :=
  box22007_3_gram16_run0_eq

def box22007_3_gram16 : Tree 12 := .close 27 0xa0b9a086b065a065b690a940a640a086b695b065a684a06495439043b052803286718271405154214321502195609460712061203210
private theorem box22007_3_gram16_checked : box22007_3_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box22007_3_gram16_run (by decide +kernel)

def box22007_3_gram14 : Tree 12 := .split 38 0xa586a68442769043853284328132867182714051542143219460746042769043618281328271405154214321946074604276b265813282714051542174606520427660728132827174607120 1 2 (71089674587993) box22007_3_gram15 box22007_3_gram16
private theorem box22007_3_gram14_checked : box22007_3_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box22007_3_gram14_run box22007_3_gram14_left_eq box22007_3_gram14_right_eq box22007_3_gram15_checked box22007_3_gram16_checked

private def box22007_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram13_right.bind (run row22007Orientation.signs 32 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a34285328432813282714051432194607460a586547642768675b265b065a684a28390438532843281328271405143219460746065205476867560728532753281328271745173217120))).map Grid.toRows)
private def box22007_3_gram17_run0 : Option (Grid 12) := box22007_3_gram17_run0Rows.map Grid.ofRows
private theorem box22007_3_gram17_run0_eq : (box22007_3_gram13_right.bind (run row22007Orientation.signs 32 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a34285328432813282714051432194607460a586547642768675b265b065a684a28390438532843281328271405143219460746065205476867560728532753281328271745173217120)) = box22007_3_gram17_run0 := by decide +kernel

private def box22007_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram17_run0.bind (run row22007Orientation.signs 32 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a3428532843281328271))).map Grid.toRows)
private def box22007_3_gram17_run32 : Option (Grid 12) := box22007_3_gram17_run32Rows.map Grid.ofRows
private theorem box22007_3_gram17_run32_eq : (box22007_3_gram17_run0.bind (run row22007Orientation.signs 32 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a3428532843281328271)) = box22007_3_gram17_run32 := by decide +kernel

private def box22007_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram17_run32.bind (run row22007Orientation.signs 22 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283))).map Grid.toRows)
private def box22007_3_gram17_run64 : Option (Grid 12) := box22007_3_gram17_run64Rows.map Grid.ofRows
private theorem box22007_3_gram17_run64_eq : (box22007_3_gram17_run32.bind (run row22007Orientation.signs 22 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283)) = box22007_3_gram17_run64 := by decide +kernel

private theorem box22007_3_gram17_run : box22007_3_gram13_right.bind (run row22007Orientation.signs 86 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a34285328432813282714051432194607460a586547642768675b265b065a684a28390438532843281328271405143219460746065205476867560728532753281328271745173217120) = box22007_3_gram17_run64 :=
  run_from_eq row22007Orientation.signs 32 54 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a34285328432813282714051432194607460a586547642768675b265b065a684a28390438532843281328271405143219460746065205476867560728532753281328271745173217120 box22007_3_gram17_run0_eq (run_from_eq row22007Orientation.signs 32 22 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a3428532843281328271 box22007_3_gram17_run32_eq (box22007_3_gram17_run64_eq))

def box22007_3_gram17 : Tree 12 := .close 86 0x814384a243a281a2a382a182a142843242a882a442a3a253a243a382a253a243a3828271a321a2b5b265a283a18281328271a321b690a586a2b58675a684a2839043a182a3428532843281328271852143219460a5864276a2b58675a684a2839043a34285328432813282714051432194607460a586547642768675b265b065a684a28390438532843281328271405143219460746065205476867560728532753281328271745173217120
private theorem box22007_3_gram17_checked : box22007_3_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box22007_3_gram17_run (by decide +kernel)

def box22007_3_gram13 : Tree 12 := .split 6 0x405165205421532150213210 0 7 (192145618691723) box22007_3_gram14 box22007_3_gram17
private theorem box22007_3_gram13_checked : box22007_3_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram13_run box22007_3_gram13_left_eq box22007_3_gram13_right_eq box22007_3_gram14_checked box22007_3_gram17_checked

def box22007_3_gram11 : Tree 12 := .split 9 0x813282718132827186726072813282717120 1 2 (63275064930060) box22007_3_gram12 box22007_3_gram13
private theorem box22007_3_gram11_checked : box22007_3_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram11_run box22007_3_gram11_left_eq box22007_3_gram11_right_eq box22007_3_gram12_checked box22007_3_gram13_checked

def box22007_3_gram5 : Tree 12 := .split 11 0x21535321502132102153654354323251532143213210 0 7 (179025610617201) box22007_3_gram6 box22007_3_gram11
theorem box22007_3_gram5_checked : box22007_3_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_3_gram5_run box22007_3_gram5_left_eq box22007_3_gram5_right_eq box22007_3_gram6_checked box22007_3_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
