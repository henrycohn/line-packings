module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10530_8_start : Option (Grid 12) := box10530_8_startRows.map Grid.ofRows
private theorem box10530_8_start_eq : (some (angleStart row10530Pattern row10530Cuts (208590549928640, 208959985835573))) = box10530_8_start := by decide +kernel

private def box10530_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_start.bind (run row10530Orientation.signs 2 0x98a692a6))).map Grid.toRows)
private def box10530_8_gram0_run0 : Option (Grid 12) := box10530_8_gram0_run0Rows.map Grid.ofRows
private theorem box10530_8_gram0_run0_eq : (box10530_8_start.bind (run row10530Orientation.signs 2 0x98a692a6)) = box10530_8_gram0_run0 := by decide +kernel

private theorem box10530_8_gram0_run : box10530_8_start.bind (run row10530Orientation.signs 2 0x98a692a6) = box10530_8_gram0_run0 :=
  box10530_8_gram0_run0_eq

private def box10530_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram0_run0 0 0 3 9 (-118321138968951) false).map Grid.toRows)
private def box10530_8_gram0_left : Option (Grid 12) := box10530_8_gram0_leftRows.map Grid.ofRows
private theorem box10530_8_gram0_left_eq : splitChild? row10530Orientation.signs box10530_8_gram0_run0 0 0 3 9 (-118321138968951) false = box10530_8_gram0_left := by decide +kernel

private def box10530_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram0_run0 0 0 3 9 (-118321138968951) true).map Grid.toRows)
private def box10530_8_gram0_right : Option (Grid 12) := box10530_8_gram0_rightRows.map Grid.ofRows
private theorem box10530_8_gram0_right_eq : splitChild? row10530Orientation.signs box10530_8_gram0_run0 0 0 3 9 (-118321138968951) true = box10530_8_gram0_right := by decide +kernel

private def box10530_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_8_gram1_run0 : Option (Grid 12) := box10530_8_gram1_run0Rows.map Grid.ofRows
private theorem box10530_8_gram1_run0_eq : (box10530_8_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_8_gram1_run0 := by decide +kernel

private theorem box10530_8_gram1_run : box10530_8_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_8_gram1_run0 :=
  box10530_8_gram1_run0_eq

def box10530_8_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_8_gram1_checked : box10530_8_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_8_gram1_run (by decide +kernel)

private def box10530_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram0_right.bind (run row10530Orientation.signs 7 0x4031438043104031438043104031))).map Grid.toRows)
private def box10530_8_gram2_run0 : Option (Grid 12) := box10530_8_gram2_run0Rows.map Grid.ofRows
private theorem box10530_8_gram2_run0_eq : (box10530_8_gram0_right.bind (run row10530Orientation.signs 7 0x4031438043104031438043104031)) = box10530_8_gram2_run0 := by decide +kernel

private theorem box10530_8_gram2_run : box10530_8_gram0_right.bind (run row10530Orientation.signs 7 0x4031438043104031438043104031) = box10530_8_gram2_run0 :=
  box10530_8_gram2_run0_eq

private def box10530_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram2_run0 0 0 3 4 (99131397433980) false).map Grid.toRows)
private def box10530_8_gram2_left : Option (Grid 12) := box10530_8_gram2_leftRows.map Grid.ofRows
private theorem box10530_8_gram2_left_eq : splitChild? row10530Orientation.signs box10530_8_gram2_run0 0 0 3 4 (99131397433980) false = box10530_8_gram2_left := by decide +kernel

private def box10530_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram2_run0 0 0 3 4 (99131397433980) true).map Grid.toRows)
private def box10530_8_gram2_right : Option (Grid 12) := box10530_8_gram2_rightRows.map Grid.ofRows
private theorem box10530_8_gram2_right_eq : splitChild? row10530Orientation.signs box10530_8_gram2_run0 0 0 3 4 (99131397433980) true = box10530_8_gram2_right := by decide +kernel

private def box10530_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram2_left.bind (run row10530Orientation.signs 17 0x64834031438040314380b376b673b64340314380b384a384b3746483814340314380))).map Grid.toRows)
private def box10530_8_gram3_run0 : Option (Grid 12) := box10530_8_gram3_run0Rows.map Grid.ofRows
private theorem box10530_8_gram3_run0_eq : (box10530_8_gram2_left.bind (run row10530Orientation.signs 17 0x64834031438040314380b376b673b64340314380b384a384b3746483814340314380)) = box10530_8_gram3_run0 := by decide +kernel

private theorem box10530_8_gram3_run : box10530_8_gram2_left.bind (run row10530Orientation.signs 17 0x64834031438040314380b376b673b64340314380b384a384b3746483814340314380) = box10530_8_gram3_run0 :=
  box10530_8_gram3_run0_eq

private def box10530_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram3_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
private def box10530_8_gram3_left : Option (Grid 12) := box10530_8_gram3_leftRows.map Grid.ofRows
private theorem box10530_8_gram3_left_eq : splitChild? row10530Orientation.signs box10530_8_gram3_run0 0 0 3 9 (-73001715535640) false = box10530_8_gram3_left := by decide +kernel

private def box10530_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram3_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
private def box10530_8_gram3_right : Option (Grid 12) := box10530_8_gram3_rightRows.map Grid.ofRows
private theorem box10530_8_gram3_right_eq : splitChild? row10530Orientation.signs box10530_8_gram3_run0 0 0 3 9 (-73001715535640) true = box10530_8_gram3_right := by decide +kernel

private def box10530_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram3_left.bind (run row10530Orientation.signs 10 0x6032213076913260618460847693649361939263))).map Grid.toRows)
private def box10530_8_gram4_run0 : Option (Grid 12) := box10530_8_gram4_run0Rows.map Grid.ofRows
private theorem box10530_8_gram4_run0_eq : (box10530_8_gram3_left.bind (run row10530Orientation.signs 10 0x6032213076913260618460847693649361939263)) = box10530_8_gram4_run0 := by decide +kernel

private theorem box10530_8_gram4_run : box10530_8_gram3_left.bind (run row10530Orientation.signs 10 0x6032213076913260618460847693649361939263) = box10530_8_gram4_run0 :=
  box10530_8_gram4_run0_eq

private def box10530_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram4_run0 0 0 3 4 (75475717222724) false).map Grid.toRows)
private def box10530_8_gram4_left : Option (Grid 12) := box10530_8_gram4_leftRows.map Grid.ofRows
private theorem box10530_8_gram4_left_eq : splitChild? row10530Orientation.signs box10530_8_gram4_run0 0 0 3 4 (75475717222724) false = box10530_8_gram4_left := by decide +kernel

private def box10530_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_8_gram4_run0 0 0 3 4 (75475717222724) true).map Grid.toRows)
private def box10530_8_gram4_right : Option (Grid 12) := box10530_8_gram4_rightRows.map Grid.ofRows
private theorem box10530_8_gram4_right_eq : splitChild? row10530Orientation.signs box10530_8_gram4_run0 0 0 3 4 (75475717222724) true = box10530_8_gram4_right := by decide +kernel

private def box10530_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram4_left.bind (run row10530Orientation.signs 5 0x60744083607376437043))).map Grid.toRows)
private def box10530_8_gram5_run0 : Option (Grid 12) := box10530_8_gram5_run0Rows.map Grid.ofRows
private theorem box10530_8_gram5_run0_eq : (box10530_8_gram4_left.bind (run row10530Orientation.signs 5 0x60744083607376437043)) = box10530_8_gram5_run0 := by decide +kernel

private theorem box10530_8_gram5_run : box10530_8_gram4_left.bind (run row10530Orientation.signs 5 0x60744083607376437043) = box10530_8_gram5_run0 :=
  box10530_8_gram5_run0_eq

def box10530_8_gram5 : Tree 12 := .close 5 0x60744083607376437043
private theorem box10530_8_gram5_checked : box10530_8_gram5.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10530_8_gram5_run (by decide +kernel)

private def box10530_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram4_right.bind (run row10530Orientation.signs 32 0x60426432603232614231603140312130321043764276217663746174647374637263716376436470617076407240213063203210427621766174607471837263706360326470746076403240213087a94296607498737063874360327691647061708740324042104296607464937063704360434031))).map Grid.toRows)
private def box10530_8_gram6_run0 : Option (Grid 12) := box10530_8_gram6_run0Rows.map Grid.ofRows
private theorem box10530_8_gram6_run0_eq : (box10530_8_gram4_right.bind (run row10530Orientation.signs 32 0x60426432603232614231603140312130321043764276217663746174647374637263716376436470617076407240213063203210427621766174607471837263706360326470746076403240213087a94296607498737063874360327691647061708740324042104296607464937063704360434031)) = box10530_8_gram6_run0 := by decide +kernel

private def box10530_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram6_run0.bind (run row10530Orientation.signs 27 0x604264326032326142316031403121303210437642762176637461746473746372637163764364706170764072402130632032104276))).map Grid.toRows)
private def box10530_8_gram6_run32 : Option (Grid 12) := box10530_8_gram6_run32Rows.map Grid.ofRows
private theorem box10530_8_gram6_run32_eq : (box10530_8_gram6_run0.bind (run row10530Orientation.signs 27 0x604264326032326142316031403121303210437642762176637461746473746372637163764364706170764072402130632032104276)) = box10530_8_gram6_run32 := by decide +kernel

private theorem box10530_8_gram6_run : box10530_8_gram4_right.bind (run row10530Orientation.signs 59 0x60426432603232614231603140312130321043764276217663746174647374637263716376436470617076407240213063203210427621766174607471837263706360326470746076403240213087a94296607498737063874360327691647061708740324042104296607464937063704360434031) = box10530_8_gram6_run32 :=
  run_from_eq row10530Orientation.signs 32 27 0x60426432603232614231603140312130321043764276217663746174647374637263716376436470617076407240213063203210427621766174607471837263706360326470746076403240213087a94296607498737063874360327691647061708740324042104296607464937063704360434031 box10530_8_gram6_run0_eq (box10530_8_gram6_run32_eq)

def box10530_8_gram6 : Tree 12 := .close 59 0x60426432603232614231603140312130321043764276217663746174647374637263716376436470617076407240213063203210427621766174607471837263706360326470746076403240213087a94296607498737063874360327691647061708740324042104296607464937063704360434031
private theorem box10530_8_gram6_checked : box10530_8_gram6.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box10530_8_gram6_run (by decide +kernel)

def box10530_8_gram4 : Tree 12 := .split 10 0x6032213076913260618460847693649361939263 3 4 (75475717222724) box10530_8_gram5 box10530_8_gram6
private theorem box10530_8_gram4_checked : box10530_8_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box10530_8_gram4_run box10530_8_gram4_left_eq box10530_8_gram4_right_eq box10530_8_gram5_checked box10530_8_gram6_checked

private def box10530_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram3_right.bind (run row10530Orientation.signs 32 0x40737063764360327691647160313260613063b8b376617464936483b673b64376436043603276913260613063b8b3766184769364936483b673b643764360436032326063b860a8b376a083b643a06260323260a394a3646493))).map Grid.toRows)
private def box10530_8_gram7_run0 : Option (Grid 12) := box10530_8_gram7_run0Rows.map Grid.ofRows
private theorem box10530_8_gram7_run0_eq : (box10530_8_gram3_right.bind (run row10530Orientation.signs 32 0x40737063764360327691647160313260613063b8b376617464936483b673b64376436043603276913260613063b8b3766184769364936483b673b643764360436032326063b860a8b376a083b643a06260323260a394a3646493)) = box10530_8_gram7_run0 := by decide +kernel

private def box10530_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram7_run0.bind (run row10530Orientation.signs 13 0x40737063764360327691647160313260613063b8b37661746493))).map Grid.toRows)
private def box10530_8_gram7_run32 : Option (Grid 12) := box10530_8_gram7_run32Rows.map Grid.ofRows
private theorem box10530_8_gram7_run32_eq : (box10530_8_gram7_run0.bind (run row10530Orientation.signs 13 0x40737063764360327691647160313260613063b8b37661746493)) = box10530_8_gram7_run32 := by decide +kernel

private theorem box10530_8_gram7_run : box10530_8_gram3_right.bind (run row10530Orientation.signs 45 0x40737063764360327691647160313260613063b8b376617464936483b673b64376436043603276913260613063b8b3766184769364936483b673b643764360436032326063b860a8b376a083b643a06260323260a394a3646493) = box10530_8_gram7_run32 :=
  run_from_eq row10530Orientation.signs 32 13 0x40737063764360327691647160313260613063b8b376617464936483b673b64376436043603276913260613063b8b3766184769364936483b673b643764360436032326063b860a8b376a083b643a06260323260a394a3646493 box10530_8_gram7_run0_eq (box10530_8_gram7_run32_eq)

def box10530_8_gram7 : Tree 12 := .close 45 0x40737063764360327691647160313260613063b8b376617464936483b673b64376436043603276913260613063b8b3766184769364936483b673b643764360436032326063b860a8b376a083b643a06260323260a394a3646493
private theorem box10530_8_gram7_checked : box10530_8_gram7.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box10530_8_gram7_run (by decide +kernel)

def box10530_8_gram3 : Tree 12 := .split 17 0x64834031438040314380b376b673b64340314380b384a384b3746483814340314380 3 9 (-73001715535640) box10530_8_gram4 box10530_8_gram7
private theorem box10530_8_gram3_checked : box10530_8_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box10530_8_gram3_run box10530_8_gram3_left_eq box10530_8_gram3_right_eq box10530_8_gram4_checked box10530_8_gram7_checked

private def box10530_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram2_right.bind (run row10530Orientation.signs 32 0x60426032326142314260213063203210427621766184608471837263874376434031648064707460326076402130632043106487429660848743814380437043603276914031647061703260874076304310618460848143714380437043603240313260431060846032403132604310649340314310))).map Grid.toRows)
private def box10530_8_gram8_run0 : Option (Grid 12) := box10530_8_gram8_run0Rows.map Grid.ofRows
private theorem box10530_8_gram8_run0_eq : (box10530_8_gram2_right.bind (run row10530Orientation.signs 32 0x60426032326142314260213063203210427621766184608471837263874376434031648064707460326076402130632043106487429660848743814380437043603276914031647061703260874076304310618460848143714380437043603240313260431060846032403132604310649340314310)) = box10530_8_gram8_run0 := by decide +kernel

private def box10530_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_8_gram8_run0.bind (run row10530Orientation.signs 27 0x604260323261423142602130632032104276217661846084718372638743764340316480647074603260764021306320431064874296))).map Grid.toRows)
private def box10530_8_gram8_run32 : Option (Grid 12) := box10530_8_gram8_run32Rows.map Grid.ofRows
private theorem box10530_8_gram8_run32_eq : (box10530_8_gram8_run0.bind (run row10530Orientation.signs 27 0x604260323261423142602130632032104276217661846084718372638743764340316480647074603260764021306320431064874296)) = box10530_8_gram8_run32 := by decide +kernel

private theorem box10530_8_gram8_run : box10530_8_gram2_right.bind (run row10530Orientation.signs 59 0x60426032326142314260213063203210427621766184608471837263874376434031648064707460326076402130632043106487429660848743814380437043603276914031647061703260874076304310618460848143714380437043603240313260431060846032403132604310649340314310) = box10530_8_gram8_run32 :=
  run_from_eq row10530Orientation.signs 32 27 0x60426032326142314260213063203210427621766184608471837263874376434031648064707460326076402130632043106487429660848743814380437043603276914031647061703260874076304310618460848143714380437043603240313260431060846032403132604310649340314310 box10530_8_gram8_run0_eq (box10530_8_gram8_run32_eq)

def box10530_8_gram8 : Tree 12 := .close 59 0x60426032326142314260213063203210427621766184608471837263874376434031648064707460326076402130632043106487429660848743814380437043603276914031647061703260874076304310618460848143714380437043603240313260431060846032403132604310649340314310
private theorem box10530_8_gram8_checked : box10530_8_gram8.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_8_gram8_run (by decide +kernel)

def box10530_8_gram2 : Tree 12 := .split 7 0x4031438043104031438043104031 3 4 (99131397433980) box10530_8_gram3 box10530_8_gram8
private theorem box10530_8_gram2_checked : box10530_8_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_8_gram2_run box10530_8_gram2_left_eq box10530_8_gram2_right_eq box10530_8_gram3_checked box10530_8_gram8_checked

def box10530_8_gram0 : Tree 12 := .split 2 0x98a692a6 3 9 (-118321138968951) box10530_8_gram1 box10530_8_gram2
private theorem box10530_8_gram0_checked : box10530_8_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_8_start = true :=
  Tree.checkToFrom_split_eq box10530_8_gram0_run box10530_8_gram0_left_eq box10530_8_gram0_right_eq box10530_8_gram1_checked box10530_8_gram2_checked

def box10530_8 : CoherenceTree 12 := .box box10530_8_gram0

theorem box10530_8_checked : box10530_8.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10530_8_gram0)
    box10530_8_start_eq box10530_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
