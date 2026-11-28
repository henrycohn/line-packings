module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22007_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box22007_1_start : Option (Grid 12) := box22007_1_startRows.map Grid.ofRows
private theorem box22007_1_start_eq : (some (angleStart row22007Pattern row22007Cuts (204157319045446, 204526754952379))) = box22007_1_start := by decide +kernel

private def box22007_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_start.bind (run row22007Orientation.signs 4 0x7064853174909460))).map Grid.toRows)
private def box22007_1_gram0_run0 : Option (Grid 12) := box22007_1_gram0_run0Rows.map Grid.ofRows
private theorem box22007_1_gram0_run0_eq : (box22007_1_start.bind (run row22007Orientation.signs 4 0x7064853174909460)) = box22007_1_gram0_run0 := by decide +kernel

private theorem box22007_1_gram0_run : box22007_1_start.bind (run row22007Orientation.signs 4 0x7064853174909460) = box22007_1_gram0_run0 :=
  box22007_1_gram0_run0_eq

private def box22007_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram0_run0 0 0 0 7 (154221816306058) false).map Grid.toRows)
private def box22007_1_gram0_left : Option (Grid 12) := box22007_1_gram0_leftRows.map Grid.ofRows
private theorem box22007_1_gram0_left_eq : splitChild? row22007Orientation.signs box22007_1_gram0_run0 0 0 0 7 (154221816306058) false = box22007_1_gram0_left := by decide +kernel

private def box22007_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram0_run0 0 0 0 7 (154221816306058) true).map Grid.toRows)
private def box22007_1_gram0_right : Option (Grid 12) := box22007_1_gram0_rightRows.map Grid.ofRows
private theorem box22007_1_gram0_right_eq : splitChild? row22007Orientation.signs box22007_1_gram0_run0 0 0 0 7 (154221816306058) true = box22007_1_gram0_right := by decide +kernel

private def box22007_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram0_left.bind (run row22007Orientation.signs 32 0x5421426021405410421021536072406270423251405154315421532143215021214021303210427621536072406274603210706460724062213032107064215360724062213032107064215360727460213032104076706421536072))).map Grid.toRows)
private def box22007_1_gram1_run0 : Option (Grid 12) := box22007_1_gram1_run0Rows.map Grid.ofRows
private theorem box22007_1_gram1_run0_eq : (box22007_1_gram0_left.bind (run row22007Orientation.signs 32 0x5421426021405410421021536072406270423251405154315421532143215021214021303210427621536072406274603210706460724062213032107064215360724062213032107064215360727460213032104076706421536072)) = box22007_1_gram1_run0 := by decide +kernel

private def box22007_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram1_run0.bind (run row22007Orientation.signs 14 0x54214260214054104210215360724062704232514051543154215321))).map Grid.toRows)
private def box22007_1_gram1_run32 : Option (Grid 12) := box22007_1_gram1_run32Rows.map Grid.ofRows
private theorem box22007_1_gram1_run32_eq : (box22007_1_gram1_run0.bind (run row22007Orientation.signs 14 0x54214260214054104210215360724062704232514051543154215321)) = box22007_1_gram1_run32 := by decide +kernel

private theorem box22007_1_gram1_run : box22007_1_gram0_left.bind (run row22007Orientation.signs 46 0x5421426021405410421021536072406270423251405154315421532143215021214021303210427621536072406274603210706460724062213032107064215360724062213032107064215360727460213032104076706421536072) = box22007_1_gram1_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0x5421426021405410421021536072406270423251405154315421532143215021214021303210427621536072406274603210706460724062213032107064215360724062213032107064215360727460213032104076706421536072 box22007_1_gram1_run0_eq (box22007_1_gram1_run32_eq)

def box22007_1_gram1 : Tree 12 := .close 46 0x5421426021405410421021536072406270423251405154315421532143215021214021303210427621536072406274603210706460724062213032107064215360724062213032107064215360727460213032104076706421536072
private theorem box22007_1_gram1_checked : box22007_1_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram1_run (by decide +kernel)

private def box22007_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram0_right.bind (run row22007Orientation.signs 2 0x21302153))).map Grid.toRows)
private def box22007_1_gram2_run0 : Option (Grid 12) := box22007_1_gram2_run0Rows.map Grid.ofRows
private theorem box22007_1_gram2_run0_eq : (box22007_1_gram0_right.bind (run row22007Orientation.signs 2 0x21302153)) = box22007_1_gram2_run0 := by decide +kernel

private theorem box22007_1_gram2_run : box22007_1_gram0_right.bind (run row22007Orientation.signs 2 0x21302153) = box22007_1_gram2_run0 :=
  box22007_1_gram2_run0_eq

private def box22007_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram2_run0 0 0 1 2 (77388515825662) false).map Grid.toRows)
private def box22007_1_gram2_left : Option (Grid 12) := box22007_1_gram2_leftRows.map Grid.ofRows
private theorem box22007_1_gram2_left_eq : splitChild? row22007Orientation.signs box22007_1_gram2_run0 0 0 1 2 (77388515825662) false = box22007_1_gram2_left := by decide +kernel

private def box22007_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram2_run0 0 0 1 2 (77388515825662) true).map Grid.toRows)
private def box22007_1_gram2_right : Option (Grid 12) := box22007_1_gram2_rightRows.map Grid.ofRows
private theorem box22007_1_gram2_right_eq : splitChild? row22007Orientation.signs box22007_1_gram2_run0 0 0 1 2 (77388515825662) true = box22007_1_gram2_right := by decide +kernel

private def box22007_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram2_left.bind (run row22007Orientation.signs 13 0x3210215353214321502174203210215365425432532143213210))).map Grid.toRows)
private def box22007_1_gram3_run0 : Option (Grid 12) := box22007_1_gram3_run0Rows.map Grid.ofRows
private theorem box22007_1_gram3_run0_eq : (box22007_1_gram2_left.bind (run row22007Orientation.signs 13 0x3210215353214321502174203210215365425432532143213210)) = box22007_1_gram3_run0 := by decide +kernel

private theorem box22007_1_gram3_run : box22007_1_gram2_left.bind (run row22007Orientation.signs 13 0x3210215353214321502174203210215365425432532143213210) = box22007_1_gram3_run0 :=
  box22007_1_gram3_run0_eq

private def box22007_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram3_run0 0 0 0 7 (179374285629218) false).map Grid.toRows)
private def box22007_1_gram3_left : Option (Grid 12) := box22007_1_gram3_leftRows.map Grid.ofRows
private theorem box22007_1_gram3_left_eq : splitChild? row22007Orientation.signs box22007_1_gram3_run0 0 0 0 7 (179374285629218) false = box22007_1_gram3_left := by decide +kernel

private def box22007_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram3_run0 0 0 0 7 (179374285629218) true).map Grid.toRows)
private def box22007_1_gram3_right : Option (Grid 12) := box22007_1_gram3_rightRows.map Grid.ofRows
private theorem box22007_1_gram3_right_eq : splitChild? row22007Orientation.signs box22007_1_gram3_run0 0 0 0 7 (179374285629218) true = box22007_1_gram3_right := by decide +kernel

private def box22007_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram3_left.bind (run row22007Orientation.signs 20 0x90434051946090435432946042769043946074604051543242767460405190435432427674606072))).map Grid.toRows)
private def box22007_1_gram4_run0 : Option (Grid 12) := box22007_1_gram4_run0Rows.map Grid.ofRows
private theorem box22007_1_gram4_run0_eq : (box22007_1_gram3_left.bind (run row22007Orientation.signs 20 0x90434051946090435432946042769043946074604051543242767460405190435432427674606072)) = box22007_1_gram4_run0 := by decide +kernel

private theorem box22007_1_gram4_run : box22007_1_gram3_left.bind (run row22007Orientation.signs 20 0x90434051946090435432946042769043946074604051543242767460405190435432427674606072) = box22007_1_gram4_run0 :=
  box22007_1_gram4_run0_eq

private def box22007_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram4_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box22007_1_gram4_left : Option (Grid 12) := box22007_1_gram4_leftRows.map Grid.ofRows
private theorem box22007_1_gram4_left_eq : splitChild? row22007Orientation.signs box22007_1_gram4_run0 0 0 1 2 (61636226976986) false = box22007_1_gram4_left := by decide +kernel

private def box22007_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram4_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box22007_1_gram4_right : Option (Grid 12) := box22007_1_gram4_rightRows.map Grid.ofRows
private theorem box22007_1_gram4_right_eq : splitChild? row22007Orientation.signs box22007_1_gram4_run0 0 0 1 2 (61636226976986) true = box22007_1_gram4_right := by decide +kernel

private def box22007_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram4_left.bind (run row22007Orientation.signs 32 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260215075206520632071203210b6958675a35421539543904386726572634285327532653254328271435132514051543154217321532143215021946063407120))).map Grid.toRows)
private def box22007_1_gram5_run0 : Option (Grid 12) := box22007_1_gram5_run0Rows.map Grid.ofRows
private theorem box22007_1_gram5_run0_eq : (box22007_1_gram4_left.bind (run row22007Orientation.signs 32 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260215075206520632071203210b6958675a35421539543904386726572634285327532653254328271435132514051543154217321532143215021946063407120)) = box22007_1_gram5_run0 := by decide +kernel

private def box22007_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram5_run0.bind (run row22007Orientation.signs 26 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260))).map Grid.toRows)
private def box22007_1_gram5_run32 : Option (Grid 12) := box22007_1_gram5_run32Rows.map Grid.ofRows
private theorem box22007_1_gram5_run32_eq : (box22007_1_gram5_run0.bind (run row22007Orientation.signs 26 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260)) = box22007_1_gram5_run32 := by decide +kernel

private theorem box22007_1_gram5_run : box22007_1_gram4_left.bind (run row22007Orientation.signs 58 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260215075206520632071203210b6958675a35421539543904386726572634285327532653254328271435132514051543154217321532143215021946063407120) = box22007_1_gram5_run32 :=
  run_from_eq row22007Orientation.signs 32 26 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260215075206520632071203210b6958675a35421539543904386726572634285327532653254328271435132514051543154217321532143215021946063407120 box22007_1_gram5_run0_eq (box22007_1_gram5_run32_eq)

def box22007_1_gram5 : Tree 12 := .close 58 0xb4a0b490a086b0958675b065a684a0838053954390438532653284325432b0328032827140515421532143215021956094604260215075206520632071203210b6958675a35421539543904386726572634285327532653254328271435132514051543154217321532143215021946063407120
private theorem box22007_1_gram5_checked : box22007_1_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram5_run (by decide +kernel)

private def box22007_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram4_right.bind (run row22007Orientation.signs 32 0x71649043617254328132827140515421427671646172813282717460716461727164617240515421427671646172746071648672617282714051542153214321502171203210))).map Grid.toRows)
private def box22007_1_gram6_run0 : Option (Grid 12) := box22007_1_gram6_run0Rows.map Grid.ofRows
private theorem box22007_1_gram6_run0_eq : (box22007_1_gram4_right.bind (run row22007Orientation.signs 32 0x71649043617254328132827140515421427671646172813282717460716461727164617240515421427671646172746071648672617282714051542153214321502171203210)) = box22007_1_gram6_run0 := by decide +kernel

private def box22007_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram6_run0.bind (run row22007Orientation.signs 3 0x716490436172))).map Grid.toRows)
private def box22007_1_gram6_run32 : Option (Grid 12) := box22007_1_gram6_run32Rows.map Grid.ofRows
private theorem box22007_1_gram6_run32_eq : (box22007_1_gram6_run0.bind (run row22007Orientation.signs 3 0x716490436172)) = box22007_1_gram6_run32 := by decide +kernel

private theorem box22007_1_gram6_run : box22007_1_gram4_right.bind (run row22007Orientation.signs 35 0x71649043617254328132827140515421427671646172813282717460716461727164617240515421427671646172746071648672617282714051542153214321502171203210) = box22007_1_gram6_run32 :=
  run_from_eq row22007Orientation.signs 32 3 0x71649043617254328132827140515421427671646172813282717460716461727164617240515421427671646172746071648672617282714051542153214321502171203210 box22007_1_gram6_run0_eq (box22007_1_gram6_run32_eq)

private def box22007_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram6_run32 0 0 0 7 (166798050967638) false).map Grid.toRows)
private def box22007_1_gram6_left : Option (Grid 12) := box22007_1_gram6_leftRows.map Grid.ofRows
private theorem box22007_1_gram6_left_eq : splitChild? row22007Orientation.signs box22007_1_gram6_run32 0 0 0 7 (166798050967638) false = box22007_1_gram6_left := by decide +kernel

private def box22007_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram6_run32 0 0 0 7 (166798050967638) true).map Grid.toRows)
private def box22007_1_gram6_right : Option (Grid 12) := box22007_1_gram6_rightRows.map Grid.ofRows
private theorem box22007_1_gram6_right_eq : splitChild? row22007Orientation.signs box22007_1_gram6_run32 0 0 0 7 (166798050967638) true = box22007_1_gram6_right := by decide +kernel

private def box22007_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram6_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b5a974a674a764904340628532867195718271654143219760956094607460426091406140a5864076a674a7647164914390436172607285327532813286718271654173214321946074607120))).map Grid.toRows)
private def box22007_1_gram7_run0 : Option (Grid 12) := box22007_1_gram7_run0Rows.map Grid.ofRows
private theorem box22007_1_gram7_run0_eq : (box22007_1_gram6_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b5a974a674a764904340628532867195718271654143219760956094607460426091406140a5864076a674a7647164914390436172607285327532813286718271654173214321946074607120)) = box22007_1_gram7_run0 := by decide +kernel

private def box22007_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram7_run0.bind (run row22007Orientation.signs 11 0x659095baa5b9a586a9b5a974a674a764904340628532))).map Grid.toRows)
private def box22007_1_gram7_run32 : Option (Grid 12) := box22007_1_gram7_run32Rows.map Grid.ofRows
private theorem box22007_1_gram7_run32_eq : (box22007_1_gram7_run0.bind (run row22007Orientation.signs 11 0x659095baa5b9a586a9b5a974a674a764904340628532)) = box22007_1_gram7_run32 := by decide +kernel

private theorem box22007_1_gram7_run : box22007_1_gram6_left.bind (run row22007Orientation.signs 43 0x659095baa5b9a586a9b5a974a674a764904340628532867195718271654143219760956094607460426091406140a5864076a674a7647164914390436172607285327532813286718271654173214321946074607120) = box22007_1_gram7_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0x659095baa5b9a586a9b5a974a674a764904340628532867195718271654143219760956094607460426091406140a5864076a674a7647164914390436172607285327532813286718271654173214321946074607120 box22007_1_gram7_run0_eq (box22007_1_gram7_run32_eq)

def box22007_1_gram7 : Tree 12 := .close 43 0x659095baa5b9a586a9b5a974a674a764904340628532867195718271654143219760956094607460426091406140a5864076a674a7647164914390436172607285327532813286718271654173214321946074607120
private theorem box22007_1_gram7_checked : box22007_1_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram7_run (by decide +kernel)

private def box22007_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram6_right.bind (run row22007Orientation.signs 25 0x86b5b685b8a4849385328432987186718271b690b4909760b06571649043b052b695b2659560946065206120951091436072))).map Grid.toRows)
private def box22007_1_gram8_run0 : Option (Grid 12) := box22007_1_gram8_run0Rows.map Grid.ofRows
private theorem box22007_1_gram8_run0_eq : (box22007_1_gram6_right.bind (run row22007Orientation.signs 25 0x86b5b685b8a4849385328432987186718271b690b4909760b06571649043b052b695b2659560946065206120951091436072)) = box22007_1_gram8_run0 := by decide +kernel

private theorem box22007_1_gram8_run : box22007_1_gram6_right.bind (run row22007Orientation.signs 25 0x86b5b685b8a4849385328432987186718271b690b4909760b06571649043b052b695b2659560946065206120951091436072) = box22007_1_gram8_run0 :=
  box22007_1_gram8_run0_eq

def box22007_1_gram8 : Tree 12 := .close 25 0x86b5b685b8a4849385328432987186718271b690b4909760b06571649043b052b695b2659560946065206120951091436072
private theorem box22007_1_gram8_checked : box22007_1_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box22007_1_gram8_run (by decide +kernel)

def box22007_1_gram6 : Tree 12 := .split 35 0x71649043617254328132827140515421427671646172813282717460716461727164617240515421427671646172746071648672617282714051542153214321502171203210 0 7 (166798050967638) box22007_1_gram7 box22007_1_gram8
private theorem box22007_1_gram6_checked : box22007_1_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram6_run box22007_1_gram6_left_eq box22007_1_gram6_right_eq box22007_1_gram7_checked box22007_1_gram8_checked

def box22007_1_gram4 : Tree 12 := .split 20 0x90434051946090435432946042769043946074604051543242767460405190435432427674606072 1 2 (61636226976986) box22007_1_gram5 box22007_1_gram6
private theorem box22007_1_gram4_checked : box22007_1_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_1_gram4_run box22007_1_gram4_left_eq box22007_1_gram4_right_eq box22007_1_gram5_checked box22007_1_gram6_checked

private def box22007_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram3_right.bind (run row22007Orientation.signs 4 0x8672607282717120))).map Grid.toRows)
private def box22007_1_gram9_run0 : Option (Grid 12) := box22007_1_gram9_run0Rows.map Grid.ofRows
private theorem box22007_1_gram9_run0_eq : (box22007_1_gram3_right.bind (run row22007Orientation.signs 4 0x8672607282717120)) = box22007_1_gram9_run0 := by decide +kernel

private theorem box22007_1_gram9_run : box22007_1_gram3_right.bind (run row22007Orientation.signs 4 0x8672607282717120) = box22007_1_gram9_run0 :=
  box22007_1_gram9_run0_eq

private def box22007_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram9_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box22007_1_gram9_left : Option (Grid 12) := box22007_1_gram9_leftRows.map Grid.ofRows
private theorem box22007_1_gram9_left_eq : splitChild? row22007Orientation.signs box22007_1_gram9_run0 0 0 1 2 (61636226976986) false = box22007_1_gram9_left := by decide +kernel

private def box22007_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram9_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box22007_1_gram9_right : Option (Grid 12) := box22007_1_gram9_rightRows.map Grid.ofRows
private theorem box22007_1_gram9_right_eq : splitChild? row22007Orientation.signs box22007_1_gram9_run0 0 0 1 2 (61636226976986) true = box22007_1_gram9_right := by decide +kernel

private def box22007_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram9_left.bind (run row22007Orientation.signs 32 0x5421215054a842a884a6a586a2b5a6858675b265a684a584853284328271532143215021b6902150652071203210a5868675b065a684215365727152853275328432543281328271325173215321432150217120))).map Grid.toRows)
private def box22007_1_gram10_run0 : Option (Grid 12) := box22007_1_gram10_run0Rows.map Grid.ofRows
private theorem box22007_1_gram10_run0_eq : (box22007_1_gram9_left.bind (run row22007Orientation.signs 32 0x5421215054a842a884a6a586a2b5a6858675b265a684a584853284328271532143215021b6902150652071203210a5868675b065a684215365727152853275328432543281328271325173215321432150217120)) = box22007_1_gram10_run0 := by decide +kernel

private def box22007_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram10_run0.bind (run row22007Orientation.signs 10 0x5421215054a842a884a6a586a2b5a6858675b265))).map Grid.toRows)
private def box22007_1_gram10_run32 : Option (Grid 12) := box22007_1_gram10_run32Rows.map Grid.ofRows
private theorem box22007_1_gram10_run32_eq : (box22007_1_gram10_run0.bind (run row22007Orientation.signs 10 0x5421215054a842a884a6a586a2b5a6858675b265)) = box22007_1_gram10_run32 := by decide +kernel

private theorem box22007_1_gram10_run : box22007_1_gram9_left.bind (run row22007Orientation.signs 42 0x5421215054a842a884a6a586a2b5a6858675b265a684a584853284328271532143215021b6902150652071203210a5868675b065a684215365727152853275328432543281328271325173215321432150217120) = box22007_1_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 10 0x5421215054a842a884a6a586a2b5a6858675b265a684a584853284328271532143215021b6902150652071203210a5868675b065a684215365727152853275328432543281328271325173215321432150217120 box22007_1_gram10_run0_eq (box22007_1_gram10_run32_eq)

def box22007_1_gram10 : Tree 12 := .close 42 0x5421215054a842a884a6a586a2b5a6858675b265a684a584853284328271532143215021b6902150652071203210a5868675b065a684215365727152853275328432543281328271325173215321432150217120
private theorem box22007_1_gram10_checked : box22007_1_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram10_run (by decide +kernel)

private def box22007_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram9_right.bind (run row22007Orientation.signs 19 0x8675904381324051946054764051746065209043853275325421732153214321502171203210))).map Grid.toRows)
private def box22007_1_gram11_run0 : Option (Grid 12) := box22007_1_gram11_run0Rows.map Grid.ofRows
private theorem box22007_1_gram11_run0_eq : (box22007_1_gram9_right.bind (run row22007Orientation.signs 19 0x8675904381324051946054764051746065209043853275325421732153214321502171203210)) = box22007_1_gram11_run0 := by decide +kernel

private theorem box22007_1_gram11_run : box22007_1_gram9_right.bind (run row22007Orientation.signs 19 0x8675904381324051946054764051746065209043853275325421732153214321502171203210) = box22007_1_gram11_run0 :=
  box22007_1_gram11_run0_eq

private def box22007_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram11_run0 0 0 0 7 (191950520290798) false).map Grid.toRows)
private def box22007_1_gram11_left : Option (Grid 12) := box22007_1_gram11_leftRows.map Grid.ofRows
private theorem box22007_1_gram11_left_eq : splitChild? row22007Orientation.signs box22007_1_gram11_run0 0 0 0 7 (191950520290798) false = box22007_1_gram11_left := by decide +kernel

private def box22007_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram11_run0 0 0 0 7 (191950520290798) true).map Grid.toRows)
private def box22007_1_gram11_right : Option (Grid 12) := box22007_1_gram11_rightRows.map Grid.ofRows
private theorem box22007_1_gram11_right_eq : splitChild? row22007Orientation.signs box22007_1_gram11_run0 0 0 0 7 (191950520290798) true = box22007_1_gram11_right := by decide +kernel

private def box22007_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram11_left.bind (run row22007Orientation.signs 32 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b69590436182b052813282714051542143219560946074604276b2659043813282714051542143219460746065206120427690436182607281328271946074607120))).map Grid.toRows)
private def box22007_1_gram12_run0 : Option (Grid 12) := box22007_1_gram12_run0Rows.map Grid.ofRows
private theorem box22007_1_gram12_run0_eq : (box22007_1_gram11_left.bind (run row22007Orientation.signs 32 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b69590436182b052813282714051542143219560946074604276b2659043813282714051542143219460746065206120427690436182607281328271946074607120)) = box22007_1_gram12_run0 := by decide +kernel

private def box22007_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram12_run0.bind (run row22007Orientation.signs 21 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b695))).map Grid.toRows)
private def box22007_1_gram12_run32 : Option (Grid 12) := box22007_1_gram12_run32Rows.map Grid.ofRows
private theorem box22007_1_gram12_run32_eq : (box22007_1_gram12_run0.bind (run row22007Orientation.signs 21 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b695)) = box22007_1_gram12_run32 := by decide +kernel

private theorem box22007_1_gram12_run : box22007_1_gram11_left.bind (run row22007Orientation.signs 53 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b69590436182b052813282714051542143219560946074604276b2659043813282714051542143219460746065206120427690436182607281328271946074607120) = box22007_1_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b69590436182b052813282714051542143219560946074604276b2659043813282714051542143219460746065206120427690436182607281328271946074607120 box22007_1_gram12_run0_eq (box22007_1_gram12_run32_eq)

def box22007_1_gram12 : Tree 12 := .close 53 0xb8a4b49084bab4a8b865b065b690b4909460b0659043853284328671827140515421432194604276b69590436182b052813282714051542143219560946074604276b2659043813282714051542143219460746065206120427690436182607281328271946074607120
private theorem box22007_1_gram12_checked : box22007_1_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram12_run (by decide +kernel)

private def box22007_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram11_right.bind (run row22007Orientation.signs 32 0xa253a243a382a253a243a3828271a321a186a2b58675b265a684a283618285328432813282716520a5868675a684617260728532753284328132827173217120))).map Grid.toRows)
private def box22007_1_gram13_run0 : Option (Grid 12) := box22007_1_gram13_run0Rows.map Grid.ofRows
private theorem box22007_1_gram13_run0_eq : (box22007_1_gram11_right.bind (run row22007Orientation.signs 32 0xa253a243a382a253a243a3828271a321a186a2b58675b265a684a283618285328432813282716520a5868675a684617260728532753284328132827173217120)) = box22007_1_gram13_run0 := by decide +kernel

private theorem box22007_1_gram13_run : box22007_1_gram11_right.bind (run row22007Orientation.signs 32 0xa253a243a382a253a243a3828271a321a186a2b58675b265a684a283618285328432813282716520a5868675a684617260728532753284328132827173217120) = box22007_1_gram13_run0 :=
  box22007_1_gram13_run0_eq

def box22007_1_gram13 : Tree 12 := .close 32 0xa253a243a382a253a243a3828271a321a186a2b58675b265a684a283618285328432813282716520a5868675a684617260728532753284328132827173217120
private theorem box22007_1_gram13_checked : box22007_1_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box22007_1_gram13_run (by decide +kernel)

def box22007_1_gram11 : Tree 12 := .split 19 0x8675904381324051946054764051746065209043853275325421732153214321502171203210 0 7 (191950520290798) box22007_1_gram12 box22007_1_gram13
private theorem box22007_1_gram11_checked : box22007_1_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram11_run box22007_1_gram11_left_eq box22007_1_gram11_right_eq box22007_1_gram12_checked box22007_1_gram13_checked

def box22007_1_gram9 : Tree 12 := .split 4 0x8672607282717120 1 2 (61636226976986) box22007_1_gram10 box22007_1_gram11
private theorem box22007_1_gram9_checked : box22007_1_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram9_run box22007_1_gram9_left_eq box22007_1_gram9_right_eq box22007_1_gram10_checked box22007_1_gram11_checked

def box22007_1_gram3 : Tree 12 := .split 13 0x3210215353214321502174203210215365425432532143213210 0 7 (179374285629218) box22007_1_gram4 box22007_1_gram9
private theorem box22007_1_gram3_checked : box22007_1_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_1_gram3_run box22007_1_gram3_left_eq box22007_1_gram3_right_eq box22007_1_gram4_checked box22007_1_gram9_checked

private def box22007_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram2_right.bind (run row22007Orientation.signs 12 0x502121303210213032102130632032106542543221303210))).map Grid.toRows)
private def box22007_1_gram14_run0 : Option (Grid 12) := box22007_1_gram14_run0Rows.map Grid.ofRows
private theorem box22007_1_gram14_run0_eq : (box22007_1_gram2_right.bind (run row22007Orientation.signs 12 0x502121303210213032102130632032106542543221303210)) = box22007_1_gram14_run0 := by decide +kernel

private theorem box22007_1_gram14_run : box22007_1_gram2_right.bind (run row22007Orientation.signs 12 0x502121303210213032102130632032106542543221303210) = box22007_1_gram14_run0 :=
  box22007_1_gram14_run0_eq

private def box22007_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram14_run0 0 0 0 7 (179374285629218) false).map Grid.toRows)
private def box22007_1_gram14_left : Option (Grid 12) := box22007_1_gram14_leftRows.map Grid.ofRows
private theorem box22007_1_gram14_left_eq : splitChild? row22007Orientation.signs box22007_1_gram14_run0 0 0 0 7 (179374285629218) false = box22007_1_gram14_left := by decide +kernel

private def box22007_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram14_run0 0 0 0 7 (179374285629218) true).map Grid.toRows)
private def box22007_1_gram14_right : Option (Grid 12) := box22007_1_gram14_rightRows.map Grid.ofRows
private theorem box22007_1_gram14_right_eq : splitChild? row22007Orientation.signs box22007_1_gram14_run0 0 0 0 7 (179374285629218) true = box22007_1_gram14_right := by decide +kernel

private def box22007_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram14_left.bind (run row22007Orientation.signs 18 0x405154324321427674604051542142767460405165415421617254328672607282717120))).map Grid.toRows)
private def box22007_1_gram15_run0 : Option (Grid 12) := box22007_1_gram15_run0Rows.map Grid.ofRows
private theorem box22007_1_gram15_run0_eq : (box22007_1_gram14_left.bind (run row22007Orientation.signs 18 0x405154324321427674604051542142767460405165415421617254328672607282717120)) = box22007_1_gram15_run0 := by decide +kernel

private theorem box22007_1_gram15_run : box22007_1_gram14_left.bind (run row22007Orientation.signs 18 0x405154324321427674604051542142767460405165415421617254328672607282717120) = box22007_1_gram15_run0 :=
  box22007_1_gram15_run0_eq

private def box22007_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram15_run0 0 0 0 7 (166798050967638) false).map Grid.toRows)
private def box22007_1_gram15_left : Option (Grid 12) := box22007_1_gram15_leftRows.map Grid.ofRows
private theorem box22007_1_gram15_left_eq : splitChild? row22007Orientation.signs box22007_1_gram15_run0 0 0 0 7 (166798050967638) false = box22007_1_gram15_left := by decide +kernel

private def box22007_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram15_run0 0 0 0 7 (166798050967638) true).map Grid.toRows)
private def box22007_1_gram15_right : Option (Grid 12) := box22007_1_gram15_rightRows.map Grid.ofRows
private theorem box22007_1_gram15_right_eq : splitChild? row22007Orientation.signs box22007_1_gram15_run0 0 0 0 7 (166798050967638) true = box22007_1_gram15_right := by decide +kernel

private def box22007_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram15_left.bind (run row22007Orientation.signs 5 0x42104276407660727460))).map Grid.toRows)
private def box22007_1_gram16_run0 : Option (Grid 12) := box22007_1_gram16_run0Rows.map Grid.ofRows
private theorem box22007_1_gram16_run0_eq : (box22007_1_gram15_left.bind (run row22007Orientation.signs 5 0x42104276407660727460)) = box22007_1_gram16_run0 := by decide +kernel

private theorem box22007_1_gram16_run : box22007_1_gram15_left.bind (run row22007Orientation.signs 5 0x42104276407660727460) = box22007_1_gram16_run0 :=
  box22007_1_gram16_run0_eq

def box22007_1_gram16 : Tree 12 := .close 5 0x42104276407660727460
private theorem box22007_1_gram16_checked : box22007_1_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram16_run (by decide +kernel)

private def box22007_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram15_right.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086a674a7648132803286718571537182714051542194607460a0874276a76471649043813282714051542143219460746042606520612060728132803273207120))).map Grid.toRows)
private def box22007_1_gram17_run0 : Option (Grid 12) := box22007_1_gram17_run0Rows.map Grid.ofRows
private theorem box22007_1_gram17_run0_eq : (box22007_1_gram15_right.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086a674a7648132803286718571537182714051542194607460a0874276a76471649043813282714051542143219460746042606520612060728132803273207120)) = box22007_1_gram17_run0 := by decide +kernel

private def box22007_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram17_run0.bind (run row22007Orientation.signs 31 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086))).map Grid.toRows)
private def box22007_1_gram17_run32 : Option (Grid 12) := box22007_1_gram17_run32Rows.map Grid.ofRows
private theorem box22007_1_gram17_run32_eq : (box22007_1_gram17_run0.bind (run row22007Orientation.signs 31 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086)) = box22007_1_gram17_run32 := by decide +kernel

private theorem box22007_1_gram17_run : box22007_1_gram15_right.bind (run row22007Orientation.signs 63 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086a674a7648132803286718571537182714051542194607460a0874276a76471649043813282714051542143219460746042606520612060728132803273207120) = box22007_1_gram17_run32 :=
  run_from_eq row22007Orientation.signs 32 31 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086a674a7648132803286718571537182714051542194607460a0874276a76471649043813282714051542143219460746042606520612060728132803273207120 box22007_1_gram17_run0_eq (box22007_1_gram17_run32_eq)

def box22007_1_gram17 : Tree 12 := .close 63 0xa9b5a560a940a64095baa5b9a586a086a9b5a06586718571a05140515421a940a64095baa586a186a0864276a15485325432956094607460a940a640a086a674a7648132803286718571537182714051542194607460a0874276a76471649043813282714051542143219460746042606520612060728132803273207120
private theorem box22007_1_gram17_checked : box22007_1_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box22007_1_gram17_run (by decide +kernel)

def box22007_1_gram15 : Tree 12 := .split 18 0x405154324321427674604051542142767460405165415421617254328672607282717120 0 7 (166798050967638) box22007_1_gram16 box22007_1_gram17
private theorem box22007_1_gram15_checked : box22007_1_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box22007_1_gram15_run box22007_1_gram15_left_eq box22007_1_gram15_right_eq box22007_1_gram16_checked box22007_1_gram17_checked

private def box22007_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram14_right.bind (run row22007Orientation.signs 4 0x8632827173207120))).map Grid.toRows)
private def box22007_1_gram18_run0 : Option (Grid 12) := box22007_1_gram18_run0Rows.map Grid.ofRows
private theorem box22007_1_gram18_run0_eq : (box22007_1_gram14_right.bind (run row22007Orientation.signs 4 0x8632827173207120)) = box22007_1_gram18_run0 := by decide +kernel

private theorem box22007_1_gram18_run : box22007_1_gram14_right.bind (run row22007Orientation.signs 4 0x8632827173207120) = box22007_1_gram18_run0 :=
  box22007_1_gram18_run0_eq

private def box22007_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram18_run0 0 0 0 7 (191950520290798) false).map Grid.toRows)
private def box22007_1_gram18_left : Option (Grid 12) := box22007_1_gram18_leftRows.map Grid.ofRows
private theorem box22007_1_gram18_left_eq : splitChild? row22007Orientation.signs box22007_1_gram18_run0 0 0 0 7 (191950520290798) false = box22007_1_gram18_left := by decide +kernel

private def box22007_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram18_run0 0 0 0 7 (191950520290798) true).map Grid.toRows)
private def box22007_1_gram18_right : Option (Grid 12) := box22007_1_gram18_rightRows.map Grid.ofRows
private theorem box22007_1_gram18_right_eq : splitChild? row22007Orientation.signs box22007_1_gram18_run0 0 0 0 7 (191950520290798) true = box22007_1_gram18_right := by decide +kernel

private def box22007_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram18_left.bind (run row22007Orientation.signs 8 0x42769043432194607460637260725432))).map Grid.toRows)
private def box22007_1_gram19_run0 : Option (Grid 12) := box22007_1_gram19_run0Rows.map Grid.ofRows
private theorem box22007_1_gram19_run0_eq : (box22007_1_gram18_left.bind (run row22007Orientation.signs 8 0x42769043432194607460637260725432)) = box22007_1_gram19_run0 := by decide +kernel

private theorem box22007_1_gram19_run : box22007_1_gram18_left.bind (run row22007Orientation.signs 8 0x42769043432194607460637260725432) = box22007_1_gram19_run0 :=
  box22007_1_gram19_run0_eq

private def box22007_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram19_run0 0 0 1 2 (87725499357933) false).map Grid.toRows)
private def box22007_1_gram19_left : Option (Grid 12) := box22007_1_gram19_leftRows.map Grid.ofRows
private theorem box22007_1_gram19_left_eq : splitChild? row22007Orientation.signs box22007_1_gram19_run0 0 0 1 2 (87725499357933) false = box22007_1_gram19_left := by decide +kernel

private def box22007_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram19_run0 0 0 1 2 (87725499357933) true).map Grid.toRows)
private def box22007_1_gram19_right : Option (Grid 12) := box22007_1_gram19_rightRows.map Grid.ofRows
private theorem box22007_1_gram19_right_eq : splitChild? row22007Orientation.signs box22007_1_gram19_run0 0 0 1 2 (87725499357933) true = box22007_1_gram19_right := by decide +kernel

private def box22007_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram19_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032987186718271a051405154214321946042606520a586a186a684a154916391439043853284328132867182714051654154215321432150216320712061203210))).map Grid.toRows)
private def box22007_1_gram20_run0 : Option (Grid 12) := box22007_1_gram20_run0Rows.map Grid.ofRows
private theorem box22007_1_gram20_run0_eq : (box22007_1_gram19_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032987186718271a051405154214321946042606520a586a186a684a154916391439043853284328132867182714051654154215321432150216320712061203210)) = box22007_1_gram20_run0 := by decide +kernel

private def box22007_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram20_run0.bind (run row22007Orientation.signs 21 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032))).map Grid.toRows)
private def box22007_1_gram20_run32 : Option (Grid 12) := box22007_1_gram20_run32Rows.map Grid.ofRows
private theorem box22007_1_gram20_run32_eq : (box22007_1_gram20_run0.bind (run row22007Orientation.signs 21 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032)) = box22007_1_gram20_run32 := by decide +kernel

private theorem box22007_1_gram20_run : box22007_1_gram19_left.bind (run row22007Orientation.signs 53 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032987186718271a051405154214321946042606520a586a186a684a154916391439043853284328132867182714051654154215321432150216320712061203210) = box22007_1_gram20_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032987186718271a051405154214321946042606520a586a186a684a154916391439043853284328132867182714051654154215321432150216320712061203210 box22007_1_gram20_run0_eq (box22007_1_gram20_run32_eq)

def box22007_1_gram20 : Tree 12 := .close 53 0x40a9a086a9b5a06580328271a56095609460a940a6409510a086a065a684849391439043843281328032987186718271a051405154214321946042606520a586a186a684a154916391439043853284328132867182714051654154215321432150216320712061203210
private theorem box22007_1_gram20_checked : box22007_1_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram20_run (by decide +kernel)

private def box22007_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram19_right.bind (run row22007Orientation.signs 32 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021502195609460426095402130652071203210a186b265a68490436372653284328132867182714051654154217321532143215021946021306320712061203210))).map Grid.toRows)
private def box22007_1_gram21_run0 : Option (Grid 12) := box22007_1_gram21_run0Rows.map Grid.ofRows
private theorem box22007_1_gram21_run0_eq : (box22007_1_gram19_right.bind (run row22007Orientation.signs 32 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021502195609460426095402130652071203210a186b265a68490436372653284328132867182714051654154217321532143215021946021306320712061203210)) = box22007_1_gram21_run0 := by decide +kernel

private def box22007_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram21_run0.bind (run row22007Orientation.signs 27 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021))).map Grid.toRows)
private def box22007_1_gram21_run32 : Option (Grid 12) := box22007_1_gram21_run32Rows.map Grid.ofRows
private theorem box22007_1_gram21_run32_eq : (box22007_1_gram21_run0.bind (run row22007Orientation.signs 27 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021)) = box22007_1_gram21_run32 := by decide +kernel

private theorem box22007_1_gram21_run : box22007_1_gram19_right.bind (run row22007Orientation.signs 59 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021502195609460426095402130652071203210a186b265a68490436372653284328132867182714051654154217321532143215021946021306320712061203210) = box22007_1_gram21_run32 :=
  run_from_eq row22007Orientation.signs 32 27 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021502195609460426095402130652071203210a186b265a68490436372653284328132867182714051654154217321532143215021946021306320712061203210 box22007_1_gram21_run0_eq (box22007_1_gram21_run32_eq)

def box22007_1_gram21 : Tree 12 := .close 59 0x60b5b0a4a05440515421b690b490a56094604260a640a086b695b065a6849043b05265328432803286718271a0514051542143218021502195609460426095402130652071203210a186b265a68490436372653284328132867182714051654154217321532143215021946021306320712061203210
private theorem box22007_1_gram21_checked : box22007_1_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box22007_1_gram21_run (by decide +kernel)

def box22007_1_gram19 : Tree 12 := .split 8 0x42769043432194607460637260725432 1 2 (87725499357933) box22007_1_gram20 box22007_1_gram21
private theorem box22007_1_gram19_checked : box22007_1_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box22007_1_gram19_run box22007_1_gram19_left_eq box22007_1_gram19_right_eq box22007_1_gram20_checked box22007_1_gram21_checked

private def box22007_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram18_right.bind (run row22007Orientation.signs 12 0x427694607460405154328132827143216372607273207120))).map Grid.toRows)
private def box22007_1_gram22_run0 : Option (Grid 12) := box22007_1_gram22_run0Rows.map Grid.ofRows
private theorem box22007_1_gram22_run0_eq : (box22007_1_gram18_right.bind (run row22007Orientation.signs 12 0x427694607460405154328132827143216372607273207120)) = box22007_1_gram22_run0 := by decide +kernel

private theorem box22007_1_gram22_run : box22007_1_gram18_right.bind (run row22007Orientation.signs 12 0x427694607460405154328132827143216372607273207120) = box22007_1_gram22_run0 :=
  box22007_1_gram22_run0_eq

private def box22007_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram22_run0 0 0 1 2 (87725499357933) false).map Grid.toRows)
private def box22007_1_gram22_left : Option (Grid 12) := box22007_1_gram22_leftRows.map Grid.ofRows
private theorem box22007_1_gram22_left_eq : splitChild? row22007Orientation.signs box22007_1_gram22_run0 0 0 1 2 (87725499357933) false = box22007_1_gram22_left := by decide +kernel

private def box22007_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_1_gram22_run0 0 0 1 2 (87725499357933) true).map Grid.toRows)
private def box22007_1_gram22_right : Option (Grid 12) := box22007_1_gram22_rightRows.map Grid.ofRows
private theorem box22007_1_gram22_right_eq : splitChild? row22007Orientation.signs box22007_1_gram22_run0 0 0 1 2 (87725499357933) true = box22007_1_gram22_right := by decide +kernel

private def box22007_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram22_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065a6849043618284328132803286718271a051946074606520a586a186a684a1549043617285326532843281328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_1_gram23_run0 : Option (Grid 12) := box22007_1_gram23_run0Rows.map Grid.ofRows
private theorem box22007_1_gram23_run0_eq : (box22007_1_gram22_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065a6849043618284328132803286718271a051946074606520a586a186a684a1549043617285326532843281328671827140515421532143215021712061203210)) = box22007_1_gram23_run0 := by decide +kernel

private def box22007_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram23_run0.bind (run row22007Orientation.signs 17 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065))).map Grid.toRows)
private def box22007_1_gram23_run32 : Option (Grid 12) := box22007_1_gram23_run32Rows.map Grid.ofRows
private theorem box22007_1_gram23_run32_eq : (box22007_1_gram23_run0.bind (run row22007Orientation.signs 17 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065)) = box22007_1_gram23_run32 := by decide +kernel

private theorem box22007_1_gram23_run : box22007_1_gram22_left.bind (run row22007Orientation.signs 49 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065a6849043618284328132803286718271a051946074606520a586a186a684a1549043617285326532843281328671827140515421532143215021712061203210) = box22007_1_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 17 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065a6849043618284328132803286718271a051946074606520a586a186a684a1549043617285326532843281328671827140515421532143215021712061203210 box22007_1_gram23_run0_eq (box22007_1_gram23_run32_eq)

def box22007_1_gram23 : Tree 12 := .close 49 0x40a9a086a9b5a06580328671827140515421a56095609460a940a640a0864276a065a6849043618284328132803286718271a051946074606520a586a186a684a1549043617285326532843281328671827140515421532143215021712061203210
private theorem box22007_1_gram23_checked : box22007_1_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box22007_1_gram23_run (by decide +kernel)

private def box22007_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram22_right.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271a05140515421732153214321802150219460213071203210a586a186b265a6846372617285326532843281328671827153214321402121306320712061203210))).map Grid.toRows)
private def box22007_1_gram24_run0 : Option (Grid 12) := box22007_1_gram24_run0Rows.map Grid.ofRows
private theorem box22007_1_gram24_run0_eq : (box22007_1_gram22_right.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271a05140515421732153214321802150219460213071203210a586a186b265a6846372617285326532843281328671827153214321402121306320712061203210)) = box22007_1_gram24_run0 := by decide +kernel

private def box22007_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_1_gram24_run0.bind (run row22007Orientation.signs 19 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271))).map Grid.toRows)
private def box22007_1_gram24_run32 : Option (Grid 12) := box22007_1_gram24_run32Rows.map Grid.ofRows
private theorem box22007_1_gram24_run32_eq : (box22007_1_gram24_run0.bind (run row22007Orientation.signs 19 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271)) = box22007_1_gram24_run32 := by decide +kernel

private theorem box22007_1_gram24_run : box22007_1_gram22_right.bind (run row22007Orientation.signs 51 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271a05140515421732153214321802150219460213071203210a586a186b265a6846372617285326532843281328671827153214321402121306320712061203210) = box22007_1_gram24_run32 :=
  run_from_eq row22007Orientation.signs 32 19 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271a05140515421732153214321802150219460213071203210a586a186b265a6846372617285326532843281328671827153214321402121306320712061203210 box22007_1_gram24_run0_eq (box22007_1_gram24_run32_eq)

def box22007_1_gram24 : Tree 12 := .close 51 0xb4a0b4909460a086a685b065a065a684b69390436372b352b052853265328432803286718271a05140515421732153214321802150219460213071203210a586a186b265a6846372617285326532843281328671827153214321402121306320712061203210
private theorem box22007_1_gram24_checked : box22007_1_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box22007_1_gram24_run (by decide +kernel)

def box22007_1_gram22 : Tree 12 := .split 12 0x427694607460405154328132827143216372607273207120 1 2 (87725499357933) box22007_1_gram23 box22007_1_gram24
private theorem box22007_1_gram22_checked : box22007_1_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram22_run box22007_1_gram22_left_eq box22007_1_gram22_right_eq box22007_1_gram23_checked box22007_1_gram24_checked

def box22007_1_gram18 : Tree 12 := .split 4 0x8632827173207120 0 7 (191950520290798) box22007_1_gram19 box22007_1_gram22
private theorem box22007_1_gram18_checked : box22007_1_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram18_run box22007_1_gram18_left_eq box22007_1_gram18_right_eq box22007_1_gram19_checked box22007_1_gram22_checked

def box22007_1_gram14 : Tree 12 := .split 12 0x502121303210213032102130632032106542543221303210 0 7 (179374285629218) box22007_1_gram15 box22007_1_gram18
private theorem box22007_1_gram14_checked : box22007_1_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram14_run box22007_1_gram14_left_eq box22007_1_gram14_right_eq box22007_1_gram15_checked box22007_1_gram18_checked

def box22007_1_gram2 : Tree 12 := .split 2 0x21302153 1 2 (77388515825662) box22007_1_gram3 box22007_1_gram14
private theorem box22007_1_gram2_checked : box22007_1_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_1_gram2_run box22007_1_gram2_left_eq box22007_1_gram2_right_eq box22007_1_gram3_checked box22007_1_gram14_checked

def box22007_1_gram0 : Tree 12 := .split 4 0x7064853174909460 0 7 (154221816306058) box22007_1_gram1 box22007_1_gram2
private theorem box22007_1_gram0_checked : box22007_1_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_1_start = true :=
  Tree.checkToFrom_split_eq box22007_1_gram0_run box22007_1_gram0_left_eq box22007_1_gram0_right_eq box22007_1_gram1_checked box22007_1_gram2_checked

def box22007_1 : CoherenceTree 12 := .box box22007_1_gram0

theorem box22007_1_checked : box22007_1.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box22007_1_gram0)
    box22007_1_start_eq box22007_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
