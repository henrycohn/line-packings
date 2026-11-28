module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27788_11_start : Option (Grid 12) := box27788_11_startRows.map Grid.ofRows
private theorem box27788_11_start_eq : (some (angleStart row27788Pattern row27788Cuts (207851678114774, 208221114021707))) = box27788_11_start := by decide +kernel

private def box27788_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_start.bind (run row27788Orientation.signs 4 0x3210704243902130))).map Grid.toRows)
private def box27788_11_gram0_run0 : Option (Grid 12) := box27788_11_gram0_run0Rows.map Grid.ofRows
private theorem box27788_11_gram0_run0_eq : (box27788_11_start.bind (run row27788Orientation.signs 4 0x3210704243902130)) = box27788_11_gram0_run0 := by decide +kernel

private theorem box27788_11_gram0_run : box27788_11_start.bind (run row27788Orientation.signs 4 0x3210704243902130) = box27788_11_gram0_run0 :=
  box27788_11_gram0_run0_eq

private def box27788_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram0_run0 0 0 4 8 (-108658253590622) false).map Grid.toRows)
private def box27788_11_gram0_left : Option (Grid 12) := box27788_11_gram0_leftRows.map Grid.ofRows
private theorem box27788_11_gram0_left_eq : splitChild? row27788Orientation.signs box27788_11_gram0_run0 0 0 4 8 (-108658253590622) false = box27788_11_gram0_left := by decide +kernel

private def box27788_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram0_run0 0 0 4 8 (-108658253590622) true).map Grid.toRows)
private def box27788_11_gram0_right : Option (Grid 12) := box27788_11_gram0_rightRows.map Grid.ofRows
private theorem box27788_11_gram0_right_eq : splitChild? row27788Orientation.signs box27788_11_gram0_run0 0 0 4 8 (-108658253590622) true = box27788_11_gram0_right := by decide +kernel

private def box27788_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram0_left.bind (run row27788Orientation.signs 8 0xb37192302130b1943240b49891434381))).map Grid.toRows)
private def box27788_11_gram1_run0 : Option (Grid 12) := box27788_11_gram1_run0Rows.map Grid.ofRows
private theorem box27788_11_gram1_run0_eq : (box27788_11_gram0_left.bind (run row27788Orientation.signs 8 0xb37192302130b1943240b49891434381)) = box27788_11_gram1_run0 := by decide +kernel

private theorem box27788_11_gram1_run : box27788_11_gram0_left.bind (run row27788Orientation.signs 8 0xb37192302130b1943240b49891434381) = box27788_11_gram1_run0 :=
  box27788_11_gram1_run0_eq

private def box27788_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram1_run0 0 0 3 4 (93732730871744) false).map Grid.toRows)
private def box27788_11_gram1_left : Option (Grid 12) := box27788_11_gram1_leftRows.map Grid.ofRows
private theorem box27788_11_gram1_left_eq : splitChild? row27788Orientation.signs box27788_11_gram1_run0 0 0 3 4 (93732730871744) false = box27788_11_gram1_left := by decide +kernel

private def box27788_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram1_run0 0 0 3 4 (93732730871744) true).map Grid.toRows)
private def box27788_11_gram1_right : Option (Grid 12) := box27788_11_gram1_rightRows.map Grid.ofRows
private theorem box27788_11_gram1_right_eq : splitChild? row27788Orientation.signs box27788_11_gram1_run0 0 0 3 4 (93732730871744) true = box27788_11_gram1_right := by decide +kernel

private def box27788_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram1_left.bind (run row27788Orientation.signs 30 0x97428430213092b780939843914390439742b2814031439092403240213092b79742b28140314390924032402130b194924391439043923140313240))).map Grid.toRows)
private def box27788_11_gram2_run0 : Option (Grid 12) := box27788_11_gram2_run0Rows.map Grid.ofRows
private theorem box27788_11_gram2_run0_eq : (box27788_11_gram1_left.bind (run row27788Orientation.signs 30 0x97428430213092b780939843914390439742b2814031439092403240213092b79742b28140314390924032402130b194924391439043923140313240)) = box27788_11_gram2_run0 := by decide +kernel

private theorem box27788_11_gram2_run : box27788_11_gram1_left.bind (run row27788Orientation.signs 30 0x97428430213092b780939843914390439742b2814031439092403240213092b79742b28140314390924032402130b194924391439043923140313240) = box27788_11_gram2_run0 :=
  box27788_11_gram2_run0_eq

private def box27788_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram2_run0 0 0 4 8 (-143622292788594) false).map Grid.toRows)
private def box27788_11_gram2_left : Option (Grid 12) := box27788_11_gram2_leftRows.map Grid.ofRows
private theorem box27788_11_gram2_left_eq : splitChild? row27788Orientation.signs box27788_11_gram2_run0 0 0 4 8 (-143622292788594) false = box27788_11_gram2_left := by decide +kernel

private def box27788_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram2_run0 0 0 4 8 (-143622292788594) true).map Grid.toRows)
private def box27788_11_gram2_right : Option (Grid 12) := box27788_11_gram2_rightRows.map Grid.ofRows
private theorem box27788_11_gram2_right_eq : splitChild? row27788Orientation.signs box27788_11_gram2_run0 0 0 4 8 (-143622292788594) true = box27788_11_gram2_right := by decide +kernel

private def box27788_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram2_left.bind (run row27788Orientation.signs 13 0x941040b9b072b2819031b498b198829481947094978491849841))).map Grid.toRows)
private def box27788_11_gram3_run0 : Option (Grid 12) := box27788_11_gram3_run0Rows.map Grid.ofRows
private theorem box27788_11_gram3_run0_eq : (box27788_11_gram2_left.bind (run row27788Orientation.signs 13 0x941040b9b072b2819031b498b198829481947094978491849841)) = box27788_11_gram3_run0 := by decide +kernel

private theorem box27788_11_gram3_run : box27788_11_gram2_left.bind (run row27788Orientation.signs 13 0x941040b9b072b2819031b498b198829481947094978491849841) = box27788_11_gram3_run0 :=
  box27788_11_gram3_run0_eq

def box27788_11_gram3 : Tree 12 := .close 13 0x941040b9b072b2819031b498b198829481947094978491849841
private theorem box27788_11_gram3_checked : box27788_11_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_11_gram3_run (by decide +kernel)

private def box27788_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram2_right.bind (run row27788Orientation.signs 6 0x92b79742b07192b770949784))).map Grid.toRows)
private def box27788_11_gram4_run0 : Option (Grid 12) := box27788_11_gram4_run0Rows.map Grid.ofRows
private theorem box27788_11_gram4_run0_eq : (box27788_11_gram2_right.bind (run row27788Orientation.signs 6 0x92b79742b07192b770949784)) = box27788_11_gram4_run0 := by decide +kernel

private theorem box27788_11_gram4_run : box27788_11_gram2_right.bind (run row27788Orientation.signs 6 0x92b79742b07192b770949784) = box27788_11_gram4_run0 :=
  box27788_11_gram4_run0_eq

private def box27788_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram4_run0 0 0 3 4 (72546729962873) false).map Grid.toRows)
private def box27788_11_gram4_left : Option (Grid 12) := box27788_11_gram4_leftRows.map Grid.ofRows
private theorem box27788_11_gram4_left_eq : splitChild? row27788Orientation.signs box27788_11_gram4_run0 0 0 3 4 (72546729962873) false = box27788_11_gram4_left := by decide +kernel

private def box27788_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram4_run0 0 0 3 4 (72546729962873) true).map Grid.toRows)
private def box27788_11_gram4_right : Option (Grid 12) := box27788_11_gram4_rightRows.map Grid.ofRows
private theorem box27788_11_gram4_right_eq : splitChild? row27788Orientation.signs box27788_11_gram4_run0 0 0 3 4 (72546729962873) true = box27788_11_gram4_right := by decide +kernel

private def box27788_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram4_left.bind (run row27788Orientation.signs 16 0xb490b420b2949043b0727032b28182718231439032402140b094709440939043))).map Grid.toRows)
private def box27788_11_gram5_run0 : Option (Grid 12) := box27788_11_gram5_run0Rows.map Grid.ofRows
private theorem box27788_11_gram5_run0_eq : (box27788_11_gram4_left.bind (run row27788Orientation.signs 16 0xb490b420b2949043b0727032b28182718231439032402140b094709440939043)) = box27788_11_gram5_run0 := by decide +kernel

private theorem box27788_11_gram5_run : box27788_11_gram4_left.bind (run row27788Orientation.signs 16 0xb490b420b2949043b0727032b28182718231439032402140b094709440939043) = box27788_11_gram5_run0 :=
  box27788_11_gram5_run0_eq

def box27788_11_gram5 : Tree 12 := .close 16 0xb490b420b2949043b0727032b28182718231439032402140b094709440939043
private theorem box27788_11_gram5_checked : box27788_11_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_11_gram5_run (by decide +kernel)

private def box27788_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram4_right.bind (run row27788Orientation.signs 16 0x40b9b07270424290b42092b7b2947094b243b072974292403240b394b0944031))).map Grid.toRows)
private def box27788_11_gram6_run0 : Option (Grid 12) := box27788_11_gram6_run0Rows.map Grid.ofRows
private theorem box27788_11_gram6_run0_eq : (box27788_11_gram4_right.bind (run row27788Orientation.signs 16 0x40b9b07270424290b42092b7b2947094b243b072974292403240b394b0944031)) = box27788_11_gram6_run0 := by decide +kernel

private theorem box27788_11_gram6_run : box27788_11_gram4_right.bind (run row27788Orientation.signs 16 0x40b9b07270424290b42092b7b2947094b243b072974292403240b394b0944031) = box27788_11_gram6_run0 :=
  box27788_11_gram6_run0_eq

def box27788_11_gram6 : Tree 12 := .close 16 0x40b9b07270424290b42092b7b2947094b243b072974292403240b394b0944031
private theorem box27788_11_gram6_checked : box27788_11_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_11_gram6_run (by decide +kernel)

def box27788_11_gram4 : Tree 12 := .split 6 0x92b79742b07192b770949784 3 4 (72546729962873) box27788_11_gram5 box27788_11_gram6
private theorem box27788_11_gram4_checked : box27788_11_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_11_gram4_run box27788_11_gram4_left_eq box27788_11_gram4_right_eq box27788_11_gram5_checked box27788_11_gram6_checked

def box27788_11_gram2 : Tree 12 := .split 30 0x97428430213092b780939843914390439742b2814031439092403240213092b79742b28140314390924032402130b194924391439043923140313240 4 8 (-143622292788594) box27788_11_gram3 box27788_11_gram4
private theorem box27788_11_gram2_checked : box27788_11_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_11_gram2_run box27788_11_gram2_left_eq box27788_11_gram2_right_eq box27788_11_gram3_checked box27788_11_gram4_checked

private def box27788_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram1_right.bind (run row27788Orientation.signs 32 0x40b9b07270424290b42092b7b2947094b0729742b281213092b77094978482439742b28182719240324084302130b194b0949184b083b173804373429231403132408430))).map Grid.toRows)
private def box27788_11_gram7_run0 : Option (Grid 12) := box27788_11_gram7_run0Rows.map Grid.ofRows
private theorem box27788_11_gram7_run0_eq : (box27788_11_gram1_right.bind (run row27788Orientation.signs 32 0x40b9b07270424290b42092b7b2947094b0729742b281213092b77094978482439742b28182719240324084302130b194b0949184b083b173804373429231403132408430)) = box27788_11_gram7_run0 := by decide +kernel

private def box27788_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram7_run0.bind (run row27788Orientation.signs 2 0x40b9b072))).map Grid.toRows)
private def box27788_11_gram7_run32 : Option (Grid 12) := box27788_11_gram7_run32Rows.map Grid.ofRows
private theorem box27788_11_gram7_run32_eq : (box27788_11_gram7_run0.bind (run row27788Orientation.signs 2 0x40b9b072)) = box27788_11_gram7_run32 := by decide +kernel

private theorem box27788_11_gram7_run : box27788_11_gram1_right.bind (run row27788Orientation.signs 34 0x40b9b07270424290b42092b7b2947094b0729742b281213092b77094978482439742b28182719240324084302130b194b0949184b083b173804373429231403132408430) = box27788_11_gram7_run32 :=
  run_from_eq row27788Orientation.signs 32 2 0x40b9b07270424290b42092b7b2947094b0729742b281213092b77094978482439742b28182719240324084302130b194b0949184b083b173804373429231403132408430 box27788_11_gram7_run0_eq (box27788_11_gram7_run32_eq)

def box27788_11_gram7 : Tree 12 := .close 34 0x40b9b07270424290b42092b7b2947094b0729742b281213092b77094978482439742b28182719240324084302130b194b0949184b083b173804373429231403132408430
private theorem box27788_11_gram7_checked : box27788_11_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_11_gram7_run (by decide +kernel)

def box27788_11_gram1 : Tree 12 := .split 8 0xb37192302130b1943240b49891434381 3 4 (93732730871744) box27788_11_gram2 box27788_11_gram7
private theorem box27788_11_gram1_checked : box27788_11_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_11_gram1_run box27788_11_gram1_left_eq box27788_11_gram1_right_eq box27788_11_gram2_checked box27788_11_gram7_checked

private def box27788_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_11_gram8_run0 : Option (Grid 12) := box27788_11_gram8_run0Rows.map Grid.ofRows
private theorem box27788_11_gram8_run0_eq : (box27788_11_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_11_gram8_run0 := by decide +kernel

private theorem box27788_11_gram8_run : box27788_11_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_11_gram8_run0 :=
  box27788_11_gram8_run0_eq

private def box27788_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram8_run0 0 0 3 4 (125411814921599) false).map Grid.toRows)
private def box27788_11_gram8_left : Option (Grid 12) := box27788_11_gram8_leftRows.map Grid.ofRows
private theorem box27788_11_gram8_left_eq : splitChild? row27788Orientation.signs box27788_11_gram8_run0 0 0 3 4 (125411814921599) false = box27788_11_gram8_left := by decide +kernel

private def box27788_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram8_run0 0 0 3 4 (125411814921599) true).map Grid.toRows)
private def box27788_11_gram8_right : Option (Grid 12) := box27788_11_gram8_rightRows.map Grid.ofRows
private theorem box27788_11_gram8_right_eq : splitChild? row27788Orientation.signs box27788_11_gram8_run0 0 0 3 4 (125411814921599) true = box27788_11_gram8_right := by decide +kernel

private def box27788_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27788_11_gram9_run0 : Option (Grid 12) := box27788_11_gram9_run0Rows.map Grid.ofRows
private theorem box27788_11_gram9_run0_eq : (box27788_11_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240)) = box27788_11_gram9_run0 := by decide +kernel

private theorem box27788_11_gram9_run : box27788_11_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240) = box27788_11_gram9_run0 :=
  box27788_11_gram9_run0_eq

private def box27788_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram9_run0 0 0 4 8 (-69141171256692) false).map Grid.toRows)
private def box27788_11_gram9_left : Option (Grid 12) := box27788_11_gram9_leftRows.map Grid.ofRows
private theorem box27788_11_gram9_left_eq : splitChild? row27788Orientation.signs box27788_11_gram9_run0 0 0 4 8 (-69141171256692) false = box27788_11_gram9_left := by decide +kernel

private def box27788_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram9_run0 0 0 4 8 (-69141171256692) true).map Grid.toRows)
private def box27788_11_gram9_right : Option (Grid 12) := box27788_11_gram9_rightRows.map Grid.ofRows
private theorem box27788_11_gram9_right_eq : splitChild? row27788Orientation.signs box27788_11_gram9_run0 0 0 4 8 (-69141171256692) true = box27788_11_gram9_right := by decide +kernel

private def box27788_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram9_left.bind (run row27788Orientation.signs 4 0xba74a78497848274))).map Grid.toRows)
private def box27788_11_gram10_run0 : Option (Grid 12) := box27788_11_gram10_run0Rows.map Grid.ofRows
private theorem box27788_11_gram10_run0_eq : (box27788_11_gram9_left.bind (run row27788Orientation.signs 4 0xba74a78497848274)) = box27788_11_gram10_run0 := by decide +kernel

private theorem box27788_11_gram10_run : box27788_11_gram9_left.bind (run row27788Orientation.signs 4 0xba74a78497848274) = box27788_11_gram10_run0 :=
  box27788_11_gram10_run0_eq

private def box27788_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram10_run0 0 0 3 4 (87241604492386) false).map Grid.toRows)
private def box27788_11_gram10_left : Option (Grid 12) := box27788_11_gram10_leftRows.map Grid.ofRows
private theorem box27788_11_gram10_left_eq : splitChild? row27788Orientation.signs box27788_11_gram10_run0 0 0 3 4 (87241604492386) false = box27788_11_gram10_left := by decide +kernel

private def box27788_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram10_run0 0 0 3 4 (87241604492386) true).map Grid.toRows)
private def box27788_11_gram10_right : Option (Grid 12) := box27788_11_gram10_rightRows.map Grid.ofRows
private theorem box27788_11_gram10_right_eq : splitChild? row27788Orientation.signs box27788_11_gram10_run0 0 0 3 4 (87241604492386) true = box27788_11_gram10_right := by decide +kernel

private def box27788_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram10_left.bind (run row27788Orientation.signs 32 0x94b0b490b420b294b094b072b420b294b0947094b07297429240b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390b2a992b7a287b28482439043974292403240409392439231))).map Grid.toRows)
private def box27788_11_gram11_run0 : Option (Grid 12) := box27788_11_gram11_run0Rows.map Grid.ofRows
private theorem box27788_11_gram11_run0_eq : (box27788_11_gram10_left.bind (run row27788Orientation.signs 32 0x94b0b490b420b294b094b072b420b294b0947094b07297429240b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390b2a992b7a287b28482439043974292403240409392439231)) = box27788_11_gram11_run0 := by decide +kernel

private def box27788_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram11_run0.bind (run row27788Orientation.signs 10 0x94b0b490b420b294b094b072b420b294b0947094))).map Grid.toRows)
private def box27788_11_gram11_run32 : Option (Grid 12) := box27788_11_gram11_run32Rows.map Grid.ofRows
private theorem box27788_11_gram11_run32_eq : (box27788_11_gram11_run0.bind (run row27788Orientation.signs 10 0x94b0b490b420b294b094b072b420b294b0947094)) = box27788_11_gram11_run32 := by decide +kernel

private theorem box27788_11_gram11_run : box27788_11_gram10_left.bind (run row27788Orientation.signs 42 0x94b0b490b420b294b094b072b420b294b0947094b07297429240b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390b2a992b7a287b28482439043974292403240409392439231) = box27788_11_gram11_run32 :=
  run_from_eq row27788Orientation.signs 32 10 0x94b0b490b420b294b094b072b420b294b0947094b07297429240b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390b2a992b7a287b28482439043974292403240409392439231 box27788_11_gram11_run0_eq (box27788_11_gram11_run32_eq)

def box27788_11_gram11 : Tree 12 := .close 42 0x94b0b490b420b294b094b072b420b294b0947094b07297429240b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390b2a992b7a287b28482439043974292403240409392439231
private theorem box27788_11_gram11_checked : box27788_11_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27788_11_gram11_run (by decide +kernel)

private def box27788_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram10_right.bind (run row27788Orientation.signs 17 0x40b9b072b420b294b0947094b0729742b2a992b7a2877094b2849742924092314031))).map Grid.toRows)
private def box27788_11_gram12_run0 : Option (Grid 12) := box27788_11_gram12_run0Rows.map Grid.ofRows
private theorem box27788_11_gram12_run0_eq : (box27788_11_gram10_right.bind (run row27788Orientation.signs 17 0x40b9b072b420b294b0947094b0729742b2a992b7a2877094b2849742924092314031)) = box27788_11_gram12_run0 := by decide +kernel

private theorem box27788_11_gram12_run : box27788_11_gram10_right.bind (run row27788Orientation.signs 17 0x40b9b072b420b294b0947094b0729742b2a992b7a2877094b2849742924092314031) = box27788_11_gram12_run0 :=
  box27788_11_gram12_run0_eq

def box27788_11_gram12 : Tree 12 := .close 17 0x40b9b072b420b294b0947094b0729742b2a992b7a2877094b2849742924092314031
private theorem box27788_11_gram12_checked : box27788_11_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_11_gram12_run (by decide +kernel)

def box27788_11_gram10 : Tree 12 := .split 4 0xba74a78497848274 3 4 (87241604492386) box27788_11_gram11 box27788_11_gram12
private theorem box27788_11_gram10_checked : box27788_11_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_11_gram10_run box27788_11_gram10_left_eq box27788_11_gram10_right_eq box27788_11_gram11_checked box27788_11_gram12_checked

private def box27788_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram9_right.bind (run row27788Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27788_11_gram13_run0 : Option (Grid 12) := box27788_11_gram13_run0Rows.map Grid.ofRows
private theorem box27788_11_gram13_run0_eq : (box27788_11_gram9_right.bind (run row27788Orientation.signs 3 0xa78484a7a784)) = box27788_11_gram13_run0 := by decide +kernel

private theorem box27788_11_gram13_run : box27788_11_gram9_right.bind (run row27788Orientation.signs 3 0xa78484a7a784) = box27788_11_gram13_run0 :=
  box27788_11_gram13_run0_eq

def box27788_11_gram13 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27788_11_gram13_checked : box27788_11_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_11_gram13_run (by decide +kernel)

def box27788_11_gram9 : Tree 12 := .split 4 0x9230213091433240 4 8 (-69141171256692) box27788_11_gram10 box27788_11_gram13
private theorem box27788_11_gram9_checked : box27788_11_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_11_gram9_run box27788_11_gram9_left_eq box27788_11_gram9_right_eq box27788_11_gram10_checked box27788_11_gram13_checked

private theorem box27788_11_gram14_run : box27788_11_gram8_right.bind (run row27788Orientation.signs 0 0x0) = box27788_11_gram8_right :=
  run_from_zero row27788Orientation.signs 0 box27788_11_gram8_right

private def box27788_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram8_right 0 0 4 8 (-69141171256692) false).map Grid.toRows)
private def box27788_11_gram14_left : Option (Grid 12) := box27788_11_gram14_leftRows.map Grid.ofRows
private theorem box27788_11_gram14_left_eq : splitChild? row27788Orientation.signs box27788_11_gram8_right 0 0 4 8 (-69141171256692) false = box27788_11_gram14_left := by decide +kernel

private def box27788_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram8_right 0 0 4 8 (-69141171256692) true).map Grid.toRows)
private def box27788_11_gram14_right : Option (Grid 12) := box27788_11_gram14_rightRows.map Grid.ofRows
private theorem box27788_11_gram14_right_eq : splitChild? row27788Orientation.signs box27788_11_gram8_right 0 0 4 8 (-69141171256692) true = box27788_11_gram14_right := by decide +kernel

private def box27788_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram14_left.bind (run row27788Orientation.signs 5 0xb0834031b39480434381))).map Grid.toRows)
private def box27788_11_gram15_run0 : Option (Grid 12) := box27788_11_gram15_run0Rows.map Grid.ofRows
private theorem box27788_11_gram15_run0_eq : (box27788_11_gram14_left.bind (run row27788Orientation.signs 5 0xb0834031b39480434381)) = box27788_11_gram15_run0 := by decide +kernel

private theorem box27788_11_gram15_run : box27788_11_gram14_left.bind (run row27788Orientation.signs 5 0xb0834031b39480434381) = box27788_11_gram15_run0 :=
  box27788_11_gram15_run0_eq

private def box27788_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram15_run0 0 0 3 4 (148783572403086) false).map Grid.toRows)
private def box27788_11_gram15_left : Option (Grid 12) := box27788_11_gram15_leftRows.map Grid.ofRows
private theorem box27788_11_gram15_left_eq : splitChild? row27788Orientation.signs box27788_11_gram15_run0 0 0 3 4 (148783572403086) false = box27788_11_gram15_left := by decide +kernel

private def box27788_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_11_gram15_run0 0 0 3 4 (148783572403086) true).map Grid.toRows)
private def box27788_11_gram15_right : Option (Grid 12) := box27788_11_gram15_rightRows.map Grid.ofRows
private theorem box27788_11_gram15_right_eq : splitChild? row27788Orientation.signs box27788_11_gram15_run0 0 0 3 4 (148783572403086) true = box27788_11_gram15_right := by decide +kernel

private def box27788_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram15_left.bind (run row27788Orientation.signs 16 0xb0727042b28182314231703132402130b194b094914321439043734240313240))).map Grid.toRows)
private def box27788_11_gram16_run0 : Option (Grid 12) := box27788_11_gram16_run0Rows.map Grid.ofRows
private theorem box27788_11_gram16_run0_eq : (box27788_11_gram15_left.bind (run row27788Orientation.signs 16 0xb0727042b28182314231703132402130b194b094914321439043734240313240)) = box27788_11_gram16_run0 := by decide +kernel

private theorem box27788_11_gram16_run : box27788_11_gram15_left.bind (run row27788Orientation.signs 16 0xb0727042b28182314231703132402130b194b094914321439043734240313240) = box27788_11_gram16_run0 :=
  box27788_11_gram16_run0_eq

def box27788_11_gram16 : Tree 12 := .close 16 0xb0727042b28182314231703132402130b194b094914321439043734240313240
private theorem box27788_11_gram16_checked : box27788_11_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27788_11_gram16_run (by decide +kernel)

private def box27788_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram15_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_11_gram17_run0 : Option (Grid 12) := box27788_11_gram17_run0Rows.map Grid.ofRows
private theorem box27788_11_gram17_run0_eq : (box27788_11_gram15_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_11_gram17_run0 := by decide +kernel

private theorem box27788_11_gram17_run : box27788_11_gram15_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_11_gram17_run0 :=
  box27788_11_gram17_run0_eq

def box27788_11_gram17 : Tree 12 := .close 1 0x8043
private theorem box27788_11_gram17_checked : box27788_11_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27788_11_gram17_run (by decide +kernel)

def box27788_11_gram15 : Tree 12 := .split 5 0xb0834031b39480434381 3 4 (148783572403086) box27788_11_gram16 box27788_11_gram17
private theorem box27788_11_gram15_checked : box27788_11_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27788_11_gram15_run box27788_11_gram15_left_eq box27788_11_gram15_right_eq box27788_11_gram16_checked box27788_11_gram17_checked

private def box27788_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_11_gram14_right.bind (run row27788Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27788_11_gram18_run0 : Option (Grid 12) := box27788_11_gram18_run0Rows.map Grid.ofRows
private theorem box27788_11_gram18_run0_eq : (box27788_11_gram14_right.bind (run row27788Orientation.signs 3 0xa78484a7a784)) = box27788_11_gram18_run0 := by decide +kernel

private theorem box27788_11_gram18_run : box27788_11_gram14_right.bind (run row27788Orientation.signs 3 0xa78484a7a784) = box27788_11_gram18_run0 :=
  box27788_11_gram18_run0_eq

def box27788_11_gram18 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27788_11_gram18_checked : box27788_11_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27788_11_gram18_run (by decide +kernel)

def box27788_11_gram14 : Tree 12 := .split 0 0x0 4 8 (-69141171256692) box27788_11_gram15 box27788_11_gram18
private theorem box27788_11_gram14_checked : box27788_11_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_11_gram14_run box27788_11_gram14_left_eq box27788_11_gram14_right_eq box27788_11_gram15_checked box27788_11_gram18_checked

def box27788_11_gram8 : Tree 12 := .split 1 0xb487 3 4 (125411814921599) box27788_11_gram9 box27788_11_gram14
private theorem box27788_11_gram8_checked : box27788_11_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_11_gram8_run box27788_11_gram8_left_eq box27788_11_gram8_right_eq box27788_11_gram9_checked box27788_11_gram14_checked

def box27788_11_gram0 : Tree 12 := .split 4 0x3210704243902130 4 8 (-108658253590622) box27788_11_gram1 box27788_11_gram8
private theorem box27788_11_gram0_checked : box27788_11_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_11_start = true :=
  Tree.checkToFrom_split_eq box27788_11_gram0_run box27788_11_gram0_left_eq box27788_11_gram0_right_eq box27788_11_gram1_checked box27788_11_gram8_checked

def box27788_11 : CoherenceTree 12 := .box box27788_11_gram0

theorem box27788_11_checked : box27788_11.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27788_11_gram0)
    box27788_11_start_eq box27788_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
