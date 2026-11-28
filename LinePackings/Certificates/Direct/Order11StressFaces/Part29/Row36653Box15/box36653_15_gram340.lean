module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram340_run : box36653_15_gram312_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram312_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram312_right

private def box36653_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram312_right 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram340_left : Option (Grid 11) := box36653_15_gram340_leftRows.map Grid.ofRows
private theorem box36653_15_gram340_left_eq : splitChild? row36653Orientation.signs box36653_15_gram312_right 0 0 0 8 (78309170554478) false = box36653_15_gram340_left := by decide +kernel

private def box36653_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram312_right 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram340_right : Option (Grid 11) := box36653_15_gram340_rightRows.map Grid.ofRows
private theorem box36653_15_gram340_right_eq : splitChild? row36653Orientation.signs box36653_15_gram312_right 0 0 0 8 (78309170554478) true = box36653_15_gram340_right := by decide +kernel

private theorem box36653_15_gram341_run : box36653_15_gram340_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram340_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram340_left

private def box36653_15_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram340_left 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram341_left : Option (Grid 11) := box36653_15_gram341_leftRows.map Grid.ofRows
private theorem box36653_15_gram341_left_eq : splitChild? row36653Orientation.signs box36653_15_gram340_left 0 0 5 8 (-127423732327198) false = box36653_15_gram341_left := by decide +kernel

private def box36653_15_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram340_left 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram341_right : Option (Grid 11) := box36653_15_gram341_rightRows.map Grid.ofRows
private theorem box36653_15_gram341_right_eq : splitChild? row36653Orientation.signs box36653_15_gram340_left 0 0 5 8 (-127423732327198) true = box36653_15_gram341_right := by decide +kernel

private def box36653_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram341_left.bind (run row36653Orientation.signs 3 0x408540516580))).map Grid.toRows)
private def box36653_15_gram342_run0 : Option (Grid 11) := box36653_15_gram342_run0Rows.map Grid.ofRows
private theorem box36653_15_gram342_run0_eq : (box36653_15_gram341_left.bind (run row36653Orientation.signs 3 0x408540516580)) = box36653_15_gram342_run0 := by decide +kernel

private theorem box36653_15_gram342_run : box36653_15_gram341_left.bind (run row36653Orientation.signs 3 0x408540516580) = box36653_15_gram342_run0 :=
  box36653_15_gram342_run0_eq

private def box36653_15_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram342_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram342_left : Option (Grid 11) := box36653_15_gram342_leftRows.map Grid.ofRows
private theorem box36653_15_gram342_left_eq : splitChild? row36653Orientation.signs box36653_15_gram342_run0 0 0 0 5 (188816934543098) false = box36653_15_gram342_left := by decide +kernel

private def box36653_15_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram342_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram342_right : Option (Grid 11) := box36653_15_gram342_rightRows.map Grid.ofRows
private theorem box36653_15_gram342_right_eq : splitChild? row36653Orientation.signs box36653_15_gram342_run0 0 0 0 5 (188816934543098) true = box36653_15_gram342_right := by decide +kernel

private def box36653_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram342_left.bind (run row36653Orientation.signs 8 0x61206453605240515480438065206052405154806520531061846052318081502150))).map Grid.toRows)
private def box36653_15_gram343_run0 : Option (Grid 11) := box36653_15_gram343_run0Rows.map Grid.ofRows
private theorem box36653_15_gram343_run0_eq : (box36653_15_gram342_left.bind (run row36653Orientation.signs 8 0x61206453605240515480438065206052405154806520531061846052318081502150)) = box36653_15_gram343_run0 := by decide +kernel

private def box36653_15_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram343_run0.bind (run row36653Orientation.signs 8 0x612064536052405154804380652060524051))).map Grid.toRows)
private def box36653_15_gram343_run8 : Option (Grid 11) := box36653_15_gram343_run8Rows.map Grid.ofRows
private theorem box36653_15_gram343_run8_eq : (box36653_15_gram343_run0.bind (run row36653Orientation.signs 8 0x612064536052405154804380652060524051)) = box36653_15_gram343_run8 := by decide +kernel

private def box36653_15_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram343_run8.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_15_gram343_run16 : Option (Grid 11) := box36653_15_gram343_run16Rows.map Grid.ofRows
private theorem box36653_15_gram343_run16_eq : (box36653_15_gram343_run8.bind (run row36653Orientation.signs 1 0x6120)) = box36653_15_gram343_run16 := by decide +kernel

private theorem box36653_15_gram343_run : box36653_15_gram342_left.bind (run row36653Orientation.signs 17 0x61206453605240515480438065206052405154806520531061846052318081502150) = box36653_15_gram343_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x61206453605240515480438065206052405154806520531061846052318081502150 box36653_15_gram343_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x612064536052405154804380652060524051 box36653_15_gram343_run8_eq (box36653_15_gram343_run16_eq))

private def box36653_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram343_run16 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram343_left : Option (Grid 11) := box36653_15_gram343_leftRows.map Grid.ofRows
private theorem box36653_15_gram343_left_eq : splitChild? row36653Orientation.signs box36653_15_gram343_run16 0 0 0 8 (66030530111298) false = box36653_15_gram343_left := by decide +kernel

private def box36653_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram343_run16 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram343_right : Option (Grid 11) := box36653_15_gram343_rightRows.map Grid.ofRows
private theorem box36653_15_gram343_right_eq : splitChild? row36653Orientation.signs box36653_15_gram343_run16 0 0 0 8 (66030530111298) true = box36653_15_gram343_right := by decide +kernel

private def box36653_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram343_left.bind (run row36653Orientation.signs 8 0x856065206084645340515410531040866431438031808150))).map Grid.toRows)
private def box36653_15_gram344_run0 : Option (Grid 11) := box36653_15_gram344_run0Rows.map Grid.ofRows
private theorem box36653_15_gram344_run0_eq : (box36653_15_gram343_left.bind (run row36653Orientation.signs 8 0x856065206084645340515410531040866431438031808150)) = box36653_15_gram344_run0 := by decide +kernel

private def box36653_15_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram344_run0.bind (run row36653Orientation.signs 4 0x8560652060846453))).map Grid.toRows)
private def box36653_15_gram344_run8 : Option (Grid 11) := box36653_15_gram344_run8Rows.map Grid.ofRows
private theorem box36653_15_gram344_run8_eq : (box36653_15_gram344_run0.bind (run row36653Orientation.signs 4 0x8560652060846453)) = box36653_15_gram344_run8 := by decide +kernel

private theorem box36653_15_gram344_run : box36653_15_gram343_left.bind (run row36653Orientation.signs 12 0x856065206084645340515410531040866431438031808150) = box36653_15_gram344_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x856065206084645340515410531040866431438031808150 box36653_15_gram344_run0_eq (box36653_15_gram344_run8_eq)

def box36653_15_gram344 : Tree 11 := .close 12 0x856065206084645340515410531040866431438031808150
private theorem box36653_15_gram344_checked : box36653_15_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram343_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram344_run (by decide +kernel)

private def box36653_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram343_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150))).map Grid.toRows)
private def box36653_15_gram345_run0 : Option (Grid 11) := box36653_15_gram345_run0Rows.map Grid.ofRows
private theorem box36653_15_gram345_run0_eq : (box36653_15_gram343_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150)) = box36653_15_gram345_run0 := by decide +kernel

private theorem box36653_15_gram345_run : box36653_15_gram343_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150) = box36653_15_gram345_run0 :=
  box36653_15_gram345_run0_eq

def box36653_15_gram345 : Tree 11 := .close 8 0x50414086605264316580438031808150
private theorem box36653_15_gram345_checked : box36653_15_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram345_run (by decide +kernel)

def box36653_15_gram343 : Tree 11 := .split 17 0x61206453605240515480438065206052405154806520531061846052318081502150 0 8 (66030530111298) box36653_15_gram344 box36653_15_gram345
private theorem box36653_15_gram343_checked : box36653_15_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram342_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram343_run box36653_15_gram343_left_eq box36653_15_gram343_right_eq box36653_15_gram344_checked box36653_15_gram345_checked

private def box36653_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram342_right.bind (run row36653Orientation.signs 8 0x5041408664536052548043806520532032106052405165805480318081502150))).map Grid.toRows)
private def box36653_15_gram346_run0 : Option (Grid 11) := box36653_15_gram346_run0Rows.map Grid.ofRows
private theorem box36653_15_gram346_run0_eq : (box36653_15_gram342_right.bind (run row36653Orientation.signs 8 0x5041408664536052548043806520532032106052405165805480318081502150)) = box36653_15_gram346_run0 := by decide +kernel

private def box36653_15_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram346_run0.bind (run row36653Orientation.signs 8 0x50414086645360525480438065205320))).map Grid.toRows)
private def box36653_15_gram346_run8 : Option (Grid 11) := box36653_15_gram346_run8Rows.map Grid.ofRows
private theorem box36653_15_gram346_run8_eq : (box36653_15_gram346_run0.bind (run row36653Orientation.signs 8 0x50414086645360525480438065205320)) = box36653_15_gram346_run8 := by decide +kernel

private theorem box36653_15_gram346_run : box36653_15_gram342_right.bind (run row36653Orientation.signs 16 0x5041408664536052548043806520532032106052405165805480318081502150) = box36653_15_gram346_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5041408664536052548043806520532032106052405165805480318081502150 box36653_15_gram346_run0_eq (box36653_15_gram346_run8_eq)

def box36653_15_gram346 : Tree 11 := .close 16 0x5041408664536052548043806520532032106052405165805480318081502150
private theorem box36653_15_gram346_checked : box36653_15_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram342_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram346_run (by decide +kernel)

def box36653_15_gram342 : Tree 11 := .split 3 0x408540516580 0 5 (188816934543098) box36653_15_gram343 box36653_15_gram346
private theorem box36653_15_gram342_checked : box36653_15_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram341_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram342_run box36653_15_gram342_left_eq box36653_15_gram342_right_eq box36653_15_gram343_checked box36653_15_gram346_checked

private theorem box36653_15_gram347_run : box36653_15_gram341_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram341_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram341_right

private def box36653_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram341_right 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram347_left : Option (Grid 11) := box36653_15_gram347_leftRows.map Grid.ofRows
private theorem box36653_15_gram347_left_eq : splitChild? row36653Orientation.signs box36653_15_gram341_right 0 0 0 5 (188816934543098) false = box36653_15_gram347_left := by decide +kernel

private def box36653_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram341_right 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram347_right : Option (Grid 11) := box36653_15_gram347_rightRows.map Grid.ofRows
private theorem box36653_15_gram347_right_eq : splitChild? row36653Orientation.signs box36653_15_gram341_right 0 0 0 5 (188816934543098) true = box36653_15_gram347_right := by decide +kernel

private def box36653_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram347_left.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_15_gram348_run0 : Option (Grid 11) := box36653_15_gram348_run0Rows.map Grid.ofRows
private theorem box36653_15_gram348_run0_eq : (box36653_15_gram347_left.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_15_gram348_run0 := by decide +kernel

private theorem box36653_15_gram348_run : box36653_15_gram347_left.bind (run row36653Orientation.signs 2 0x42512150) = box36653_15_gram348_run0 :=
  box36653_15_gram348_run0_eq

private def box36653_15_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram348_run0 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram348_left : Option (Grid 11) := box36653_15_gram348_leftRows.map Grid.ofRows
private theorem box36653_15_gram348_left_eq : splitChild? row36653Orientation.signs box36653_15_gram348_run0 0 0 0 8 (66030530111298) false = box36653_15_gram348_left := by decide +kernel

private def box36653_15_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram348_run0 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram348_right : Option (Grid 11) := box36653_15_gram348_rightRows.map Grid.ofRows
private theorem box36653_15_gram348_right_eq : splitChild? row36653Orientation.signs box36653_15_gram348_run0 0 0 0 8 (66030530111298) true = box36653_15_gram348_right := by decide +kernel

private def box36653_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram348_left.bind (run row36653Orientation.signs 8 0x43804051548040515480405154806120603240515310321031808150))).map Grid.toRows)
private def box36653_15_gram349_run0 : Option (Grid 11) := box36653_15_gram349_run0Rows.map Grid.ofRows
private theorem box36653_15_gram349_run0_eq : (box36653_15_gram348_left.bind (run row36653Orientation.signs 8 0x43804051548040515480405154806120603240515310321031808150)) = box36653_15_gram349_run0 := by decide +kernel

private def box36653_15_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram349_run0.bind (run row36653Orientation.signs 6 0x438040515480405154804051))).map Grid.toRows)
private def box36653_15_gram349_run8 : Option (Grid 11) := box36653_15_gram349_run8Rows.map Grid.ofRows
private theorem box36653_15_gram349_run8_eq : (box36653_15_gram349_run0.bind (run row36653Orientation.signs 6 0x438040515480405154804051)) = box36653_15_gram349_run8 := by decide +kernel

private theorem box36653_15_gram349_run : box36653_15_gram348_left.bind (run row36653Orientation.signs 14 0x43804051548040515480405154806120603240515310321031808150) = box36653_15_gram349_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43804051548040515480405154806120603240515310321031808150 box36653_15_gram349_run0_eq (box36653_15_gram349_run8_eq)

private def box36653_15_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram349_run8 0 0 5 8 (-115145091884018) false).map Grid.toRows)
private def box36653_15_gram349_left : Option (Grid 11) := box36653_15_gram349_leftRows.map Grid.ofRows
private theorem box36653_15_gram349_left_eq : splitChild? row36653Orientation.signs box36653_15_gram349_run8 0 0 5 8 (-115145091884018) false = box36653_15_gram349_left := by decide +kernel

private def box36653_15_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram349_run8 0 0 5 8 (-115145091884018) true).map Grid.toRows)
private def box36653_15_gram349_right : Option (Grid 11) := box36653_15_gram349_rightRows.map Grid.ofRows
private theorem box36653_15_gram349_right_eq : splitChild? row36653Orientation.signs box36653_15_gram349_run8 0 0 5 8 (-115145091884018) true = box36653_15_gram349_right := by decide +kernel

private def box36653_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram349_left.bind (run row36653Orientation.signs 8 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a285618464536582658054805380318082508150))).map Grid.toRows)
private def box36653_15_gram350_run0 : Option (Grid 11) := box36653_15_gram350_run0Rows.map Grid.ofRows
private theorem box36653_15_gram350_run0_eq : (box36653_15_gram349_left.bind (run row36653Orientation.signs 8 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a285618464536582658054805380318082508150)) = box36653_15_gram350_run0 := by decide +kernel

private def box36653_15_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram350_run0.bind (run row36653Orientation.signs 8 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a2856184))).map Grid.toRows)
private def box36653_15_gram350_run8 : Option (Grid 11) := box36653_15_gram350_run8Rows.map Grid.ofRows
private theorem box36653_15_gram350_run8_eq : (box36653_15_gram350_run0.bind (run row36653Orientation.signs 8 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a2856184)) = box36653_15_gram350_run8 := by decide +kernel

private def box36653_15_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram350_run8.bind (run row36653Orientation.signs 8 0x3210218681a5a1856184318464a2a162816261523261))).map Grid.toRows)
private def box36653_15_gram350_run16 : Option (Grid 11) := box36653_15_gram350_run16Rows.map Grid.ofRows
private theorem box36653_15_gram350_run16_eq : (box36653_15_gram350_run8.bind (run row36653Orientation.signs 8 0x3210218681a5a1856184318464a2a162816261523261)) = box36653_15_gram350_run16 := by decide +kernel

private def box36653_15_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram350_run16.bind (run row36653Orientation.signs 3 0x3210218681a5))).map Grid.toRows)
private def box36653_15_gram350_run24 : Option (Grid 11) := box36653_15_gram350_run24Rows.map Grid.ofRows
private theorem box36653_15_gram350_run24_eq : (box36653_15_gram350_run16.bind (run row36653Orientation.signs 3 0x3210218681a5)) = box36653_15_gram350_run24 := by decide +kernel

private theorem box36653_15_gram350_run : box36653_15_gram349_left.bind (run row36653Orientation.signs 27 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a285618464536582658054805380318082508150) = box36653_15_gram350_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a285618464536582658054805380318082508150 box36653_15_gram350_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a2856184 box36653_15_gram350_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x3210218681a5a1856184318464a2a162816261523261 box36653_15_gram350_run16_eq (box36653_15_gram350_run24_eq)))

def box36653_15_gram350 : Tree 11 := .close 27 0x3210218681a5a1856184318464a2a16281626152326165314231432143a64286a685a285618464536582658054805380318082508150
private theorem box36653_15_gram350_checked : box36653_15_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram349_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram350_run (by decide +kernel)

private def box36653_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram349_right.bind (run row36653Orientation.signs 8 0x218681a561a2a162a685a285a185618464536582538082508150))).map Grid.toRows)
private def box36653_15_gram351_run0 : Option (Grid 11) := box36653_15_gram351_run0Rows.map Grid.ofRows
private theorem box36653_15_gram351_run0_eq : (box36653_15_gram349_right.bind (run row36653Orientation.signs 8 0x218681a561a2a162a685a285a185618464536582538082508150)) = box36653_15_gram351_run0 := by decide +kernel

private def box36653_15_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram351_run0.bind (run row36653Orientation.signs 5 0x218681a561a2a162a685))).map Grid.toRows)
private def box36653_15_gram351_run8 : Option (Grid 11) := box36653_15_gram351_run8Rows.map Grid.ofRows
private theorem box36653_15_gram351_run8_eq : (box36653_15_gram351_run0.bind (run row36653Orientation.signs 5 0x218681a561a2a162a685)) = box36653_15_gram351_run8 := by decide +kernel

private theorem box36653_15_gram351_run : box36653_15_gram349_right.bind (run row36653Orientation.signs 13 0x218681a561a2a162a685a285a185618464536582538082508150) = box36653_15_gram351_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x218681a561a2a162a685a285a185618464536582538082508150 box36653_15_gram351_run0_eq (box36653_15_gram351_run8_eq)

def box36653_15_gram351 : Tree 11 := .close 13 0x218681a561a2a162a685a285a185618464536582538082508150
private theorem box36653_15_gram351_checked : box36653_15_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram349_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram351_run (by decide +kernel)

def box36653_15_gram349 : Tree 11 := .split 14 0x43804051548040515480405154806120603240515310321031808150 5 8 (-115145091884018) box36653_15_gram350 box36653_15_gram351
private theorem box36653_15_gram349_checked : box36653_15_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram348_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram349_run box36653_15_gram349_left_eq box36653_15_gram349_right_eq box36653_15_gram350_checked box36653_15_gram351_checked

private def box36653_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram348_right.bind (run row36653Orientation.signs 8 0x5480438061206032405154805310405131808150))).map Grid.toRows)
private def box36653_15_gram352_run0 : Option (Grid 11) := box36653_15_gram352_run0Rows.map Grid.ofRows
private theorem box36653_15_gram352_run0_eq : (box36653_15_gram348_right.bind (run row36653Orientation.signs 8 0x5480438061206032405154805310405131808150)) = box36653_15_gram352_run0 := by decide +kernel

private def box36653_15_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram352_run0.bind (run row36653Orientation.signs 2 0x54804380))).map Grid.toRows)
private def box36653_15_gram352_run8 : Option (Grid 11) := box36653_15_gram352_run8Rows.map Grid.ofRows
private theorem box36653_15_gram352_run8_eq : (box36653_15_gram352_run0.bind (run row36653Orientation.signs 2 0x54804380)) = box36653_15_gram352_run8 := by decide +kernel

private theorem box36653_15_gram352_run : box36653_15_gram348_right.bind (run row36653Orientation.signs 10 0x5480438061206032405154805310405131808150) = box36653_15_gram352_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5480438061206032405154805310405131808150 box36653_15_gram352_run0_eq (box36653_15_gram352_run8_eq)

private def box36653_15_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram352_run8 0 0 5 8 (-115145091884018) false).map Grid.toRows)
private def box36653_15_gram352_left : Option (Grid 11) := box36653_15_gram352_leftRows.map Grid.ofRows
private theorem box36653_15_gram352_left_eq : splitChild? row36653Orientation.signs box36653_15_gram352_run8 0 0 5 8 (-115145091884018) false = box36653_15_gram352_left := by decide +kernel

private def box36653_15_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram352_run8 0 0 5 8 (-115145091884018) true).map Grid.toRows)
private def box36653_15_gram352_right : Option (Grid 11) := box36653_15_gram352_rightRows.map Grid.ofRows
private theorem box36653_15_gram352_right_eq : splitChild? row36653Orientation.signs box36653_15_gram352_run8 0 0 5 8 (-115145091884018) true = box36653_15_gram352_right := by decide +kernel

private def box36653_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram352_left.bind (run row36653Orientation.signs 8 0x218661848162613232616431326061206184645365826052658054805380318082508150))).map Grid.toRows)
private def box36653_15_gram353_run0 : Option (Grid 11) := box36653_15_gram353_run0Rows.map Grid.ofRows
private theorem box36653_15_gram353_run0_eq : (box36653_15_gram352_left.bind (run row36653Orientation.signs 8 0x218661848162613232616431326061206184645365826052658054805380318082508150)) = box36653_15_gram353_run0 := by decide +kernel

private def box36653_15_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram353_run0.bind (run row36653Orientation.signs 8 0x2186618481626132326164313260612061846453))).map Grid.toRows)
private def box36653_15_gram353_run8 : Option (Grid 11) := box36653_15_gram353_run8Rows.map Grid.ofRows
private theorem box36653_15_gram353_run8_eq : (box36653_15_gram353_run0.bind (run row36653Orientation.signs 8 0x2186618481626132326164313260612061846453)) = box36653_15_gram353_run8 := by decide +kernel

private def box36653_15_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram353_run8.bind (run row36653Orientation.signs 2 0x21866184))).map Grid.toRows)
private def box36653_15_gram353_run16 : Option (Grid 11) := box36653_15_gram353_run16Rows.map Grid.ofRows
private theorem box36653_15_gram353_run16_eq : (box36653_15_gram353_run8.bind (run row36653Orientation.signs 2 0x21866184)) = box36653_15_gram353_run16 := by decide +kernel

private theorem box36653_15_gram353_run : box36653_15_gram352_left.bind (run row36653Orientation.signs 18 0x218661848162613232616431326061206184645365826052658054805380318082508150) = box36653_15_gram353_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x218661848162613232616431326061206184645365826052658054805380318082508150 box36653_15_gram353_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x2186618481626132326164313260612061846453 box36653_15_gram353_run8_eq (box36653_15_gram353_run16_eq))

def box36653_15_gram353 : Tree 11 := .close 18 0x218661848162613232616431326061206184645365826052658054805380318082508150
private theorem box36653_15_gram353_checked : box36653_15_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram352_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram353_run (by decide +kernel)

private def box36653_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram352_right.bind (run row36653Orientation.signs 8 0x108440a28162a052a261a6214286a685a285a185a0856184645361536582538082508150))).map Grid.toRows)
private def box36653_15_gram354_run0 : Option (Grid 11) := box36653_15_gram354_run0Rows.map Grid.ofRows
private theorem box36653_15_gram354_run0_eq : (box36653_15_gram352_right.bind (run row36653Orientation.signs 8 0x108440a28162a052a261a6214286a685a285a185a0856184645361536582538082508150)) = box36653_15_gram354_run0 := by decide +kernel

private def box36653_15_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram354_run0.bind (run row36653Orientation.signs 8 0x108440a28162a052a261a6214286a685a285a185))).map Grid.toRows)
private def box36653_15_gram354_run8 : Option (Grid 11) := box36653_15_gram354_run8Rows.map Grid.ofRows
private theorem box36653_15_gram354_run8_eq : (box36653_15_gram354_run0.bind (run row36653Orientation.signs 8 0x108440a28162a052a261a6214286a685a285a185)) = box36653_15_gram354_run8 := by decide +kernel

private def box36653_15_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram354_run8.bind (run row36653Orientation.signs 2 0x108440a2))).map Grid.toRows)
private def box36653_15_gram354_run16 : Option (Grid 11) := box36653_15_gram354_run16Rows.map Grid.ofRows
private theorem box36653_15_gram354_run16_eq : (box36653_15_gram354_run8.bind (run row36653Orientation.signs 2 0x108440a2)) = box36653_15_gram354_run16 := by decide +kernel

private theorem box36653_15_gram354_run : box36653_15_gram352_right.bind (run row36653Orientation.signs 18 0x108440a28162a052a261a6214286a685a285a185a0856184645361536582538082508150) = box36653_15_gram354_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x108440a28162a052a261a6214286a685a285a185a0856184645361536582538082508150 box36653_15_gram354_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x108440a28162a052a261a6214286a685a285a185 box36653_15_gram354_run8_eq (box36653_15_gram354_run16_eq))

def box36653_15_gram354 : Tree 11 := .close 18 0x108440a28162a052a261a6214286a685a285a185a0856184645361536582538082508150
private theorem box36653_15_gram354_checked : box36653_15_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram352_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram354_run (by decide +kernel)

def box36653_15_gram352 : Tree 11 := .split 10 0x5480438061206032405154805310405131808150 5 8 (-115145091884018) box36653_15_gram353 box36653_15_gram354
private theorem box36653_15_gram352_checked : box36653_15_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram348_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram352_run box36653_15_gram352_left_eq box36653_15_gram352_right_eq box36653_15_gram353_checked box36653_15_gram354_checked

def box36653_15_gram348 : Tree 11 := .split 2 0x42512150 0 8 (66030530111298) box36653_15_gram349 box36653_15_gram352
private theorem box36653_15_gram348_checked : box36653_15_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram347_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram348_run box36653_15_gram348_left_eq box36653_15_gram348_right_eq box36653_15_gram349_checked box36653_15_gram352_checked

private def box36653_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram347_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram355_run0 : Option (Grid 11) := box36653_15_gram355_run0Rows.map Grid.ofRows
private theorem box36653_15_gram355_run0_eq : (box36653_15_gram347_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram355_run0 := by decide +kernel

private theorem box36653_15_gram355_run : box36653_15_gram347_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram355_run0 :=
  box36653_15_gram355_run0_eq

private def box36653_15_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram355_run0 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram355_left : Option (Grid 11) := box36653_15_gram355_leftRows.map Grid.ofRows
private theorem box36653_15_gram355_left_eq : splitChild? row36653Orientation.signs box36653_15_gram355_run0 0 0 0 8 (66030530111298) false = box36653_15_gram355_left := by decide +kernel

private def box36653_15_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram355_run0 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram355_right : Option (Grid 11) := box36653_15_gram355_rightRows.map Grid.ofRows
private theorem box36653_15_gram355_right_eq : splitChild? row36653Orientation.signs box36653_15_gram355_run0 0 0 0 8 (66030530111298) true = box36653_15_gram355_right := by decide +kernel

private def box36653_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram355_left.bind (run row36653Orientation.signs 8 0x42514051548043806120603240515480652040515480405154805310405131808150))).map Grid.toRows)
private def box36653_15_gram356_run0 : Option (Grid 11) := box36653_15_gram356_run0Rows.map Grid.ofRows
private theorem box36653_15_gram356_run0_eq : (box36653_15_gram355_left.bind (run row36653Orientation.signs 8 0x42514051548043806120603240515480652040515480405154805310405131808150)) = box36653_15_gram356_run0 := by decide +kernel

private def box36653_15_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram356_run0.bind (run row36653Orientation.signs 8 0x425140515480438061206032405154806520))).map Grid.toRows)
private def box36653_15_gram356_run8 : Option (Grid 11) := box36653_15_gram356_run8Rows.map Grid.ofRows
private theorem box36653_15_gram356_run8_eq : (box36653_15_gram356_run0.bind (run row36653Orientation.signs 8 0x425140515480438061206032405154806520)) = box36653_15_gram356_run8 := by decide +kernel

private def box36653_15_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram356_run8.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_15_gram356_run16 : Option (Grid 11) := box36653_15_gram356_run16Rows.map Grid.ofRows
private theorem box36653_15_gram356_run16_eq : (box36653_15_gram356_run8.bind (run row36653Orientation.signs 1 0x4251)) = box36653_15_gram356_run16 := by decide +kernel

private theorem box36653_15_gram356_run : box36653_15_gram355_left.bind (run row36653Orientation.signs 17 0x42514051548043806120603240515480652040515480405154805310405131808150) = box36653_15_gram356_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x42514051548043806120603240515480652040515480405154805310405131808150 box36653_15_gram356_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x425140515480438061206032405154806520 box36653_15_gram356_run8_eq (box36653_15_gram356_run16_eq))

private def box36653_15_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram356_run16 0 0 5 8 (-115145091884018) false).map Grid.toRows)
private def box36653_15_gram356_left : Option (Grid 11) := box36653_15_gram356_leftRows.map Grid.ofRows
private theorem box36653_15_gram356_left_eq : splitChild? row36653Orientation.signs box36653_15_gram356_run16 0 0 5 8 (-115145091884018) false = box36653_15_gram356_left := by decide +kernel

private def box36653_15_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram356_run16 0 0 5 8 (-115145091884018) true).map Grid.toRows)
private def box36653_15_gram356_right : Option (Grid 11) := box36653_15_gram356_rightRows.map Grid.ofRows
private theorem box36653_15_gram356_right_eq : splitChild? row36653Orientation.signs box36653_15_gram356_run16 0 0 5 8 (-115145091884018) true = box36653_15_gram356_right := by decide +kernel

private def box36653_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram356_left.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a354645360525480538043806520531040856052405165805480318082508150))).map Grid.toRows)
private def box36653_15_gram357_run0 : Option (Grid 11) := box36653_15_gram357_run0Rows.map Grid.ofRows
private theorem box36653_15_gram357_run0_eq : (box36653_15_gram356_left.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a354645360525480538043806520531040856052405165805480318082508150)) = box36653_15_gram357_run0 := by decide +kernel

private def box36653_15_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram357_run0.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a3546453605254805380438065205310))).map Grid.toRows)
private def box36653_15_gram357_run8 : Option (Grid 11) := box36653_15_gram357_run8Rows.map Grid.ofRows
private theorem box36653_15_gram357_run8_eq : (box36653_15_gram357_run0.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a3546453605254805380438065205310)) = box36653_15_gram357_run8 := by decide +kernel

private def box36653_15_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram357_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184))).map Grid.toRows)
private def box36653_15_gram357_run16 : Option (Grid 11) := box36653_15_gram357_run16Rows.map Grid.ofRows
private theorem box36653_15_gram357_run16_eq : (box36653_15_gram357_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184)) = box36653_15_gram357_run16 := by decide +kernel

private def box36653_15_gram357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram357_run16.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531))).map Grid.toRows)
private def box36653_15_gram357_run24 : Option (Grid 11) := box36653_15_gram357_run24Rows.map Grid.ofRows
private theorem box36653_15_gram357_run24_eq : (box36653_15_gram357_run16.bind (run row36653Orientation.signs 8 0x42104286218640866184608464538253816260524052326140516531)) = box36653_15_gram357_run24 := by decide +kernel

private def box36653_15_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram357_run24.bind (run row36653Orientation.signs 6 0x421042862186408661846084))).map Grid.toRows)
private def box36653_15_gram357_run32 : Option (Grid 11) := box36653_15_gram357_run32Rows.map Grid.ofRows
private theorem box36653_15_gram357_run32_eq : (box36653_15_gram357_run24.bind (run row36653Orientation.signs 6 0x421042862186408661846084)) = box36653_15_gram357_run32 := by decide +kernel

private theorem box36653_15_gram357_run : box36653_15_gram356_left.bind (run row36653Orientation.signs 38 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a354645360525480538043806520531040856052405165805480318082508150) = box36653_15_gram357_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a354645360525480538043806520531040856052405165805480318082508150 box36653_15_gram357_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a3546453605254805380438065205310 box36653_15_gram357_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184 box36653_15_gram357_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x42104286218640866184608464538253816260524052326140516531 box36653_15_gram357_run24_eq (box36653_15_gram357_run32_eq))))

def box36653_15_gram357 : Tree 11 := .close 38 0x42104286218640866184608464538253816260524052326140516531543143216520612053a84286a3856184a354645360525480538043806520531040856052405165805480318082508150
private theorem box36653_15_gram357_checked : box36653_15_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram356_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram357_run (by decide +kernel)

private def box36653_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram356_right.bind (run row36653Orientation.signs 8 0x8140408664a240a281626152a052605265314286a685a285a0856184645361536582423153803280318082508150))).map Grid.toRows)
private def box36653_15_gram358_run0 : Option (Grid 11) := box36653_15_gram358_run0Rows.map Grid.ofRows
private theorem box36653_15_gram358_run0_eq : (box36653_15_gram356_right.bind (run row36653Orientation.signs 8 0x8140408664a240a281626152a052605265314286a685a285a0856184645361536582423153803280318082508150)) = box36653_15_gram358_run0 := by decide +kernel

private def box36653_15_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram358_run0.bind (run row36653Orientation.signs 8 0x8140408664a240a281626152a052605265314286a685a285a08561846453))).map Grid.toRows)
private def box36653_15_gram358_run8 : Option (Grid 11) := box36653_15_gram358_run8Rows.map Grid.ofRows
private theorem box36653_15_gram358_run8_eq : (box36653_15_gram358_run0.bind (run row36653Orientation.signs 8 0x8140408664a240a281626152a052605265314286a685a285a08561846453)) = box36653_15_gram358_run8 := by decide +kernel

private def box36653_15_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram358_run8.bind (run row36653Orientation.signs 7 0x8140408664a240a281626152a052))).map Grid.toRows)
private def box36653_15_gram358_run16 : Option (Grid 11) := box36653_15_gram358_run16Rows.map Grid.ofRows
private theorem box36653_15_gram358_run16_eq : (box36653_15_gram358_run8.bind (run row36653Orientation.signs 7 0x8140408664a240a281626152a052)) = box36653_15_gram358_run16 := by decide +kernel

private theorem box36653_15_gram358_run : box36653_15_gram356_right.bind (run row36653Orientation.signs 23 0x8140408664a240a281626152a052605265314286a685a285a0856184645361536582423153803280318082508150) = box36653_15_gram358_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x8140408664a240a281626152a052605265314286a685a285a0856184645361536582423153803280318082508150 box36653_15_gram358_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x8140408664a240a281626152a052605265314286a685a285a08561846453 box36653_15_gram358_run8_eq (box36653_15_gram358_run16_eq))

def box36653_15_gram358 : Tree 11 := .close 23 0x8140408664a240a281626152a052605265314286a685a285a0856184645361536582423153803280318082508150
private theorem box36653_15_gram358_checked : box36653_15_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram356_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram358_run (by decide +kernel)

def box36653_15_gram356 : Tree 11 := .split 17 0x42514051548043806120603240515480652040515480405154805310405131808150 5 8 (-115145091884018) box36653_15_gram357 box36653_15_gram358
private theorem box36653_15_gram356_checked : box36653_15_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram355_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram356_run box36653_15_gram356_left_eq box36653_15_gram356_right_eq box36653_15_gram357_checked box36653_15_gram358_checked

private def box36653_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram355_right.bind (run row36653Orientation.signs 8 0x405154803260605240515480652060526520645360524051548043806520531040856184605240516580538031808150))).map Grid.toRows)
private def box36653_15_gram359_run0 : Option (Grid 11) := box36653_15_gram359_run0Rows.map Grid.ofRows
private theorem box36653_15_gram359_run0_eq : (box36653_15_gram355_right.bind (run row36653Orientation.signs 8 0x405154803260605240515480652060526520645360524051548043806520531040856184605240516580538031808150)) = box36653_15_gram359_run0 := by decide +kernel

private def box36653_15_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram359_run0.bind (run row36653Orientation.signs 8 0x4051548032606052405154806520605265206453605240515480438065205310))).map Grid.toRows)
private def box36653_15_gram359_run8 : Option (Grid 11) := box36653_15_gram359_run8Rows.map Grid.ofRows
private theorem box36653_15_gram359_run8_eq : (box36653_15_gram359_run0.bind (run row36653Orientation.signs 8 0x4051548032606052405154806520605265206453605240515480438065205310)) = box36653_15_gram359_run8 := by decide +kernel

private def box36653_15_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram359_run8.bind (run row36653Orientation.signs 8 0x40515480326060524051548065206052))).map Grid.toRows)
private def box36653_15_gram359_run16 : Option (Grid 11) := box36653_15_gram359_run16Rows.map Grid.ofRows
private theorem box36653_15_gram359_run16_eq : (box36653_15_gram359_run8.bind (run row36653Orientation.signs 8 0x40515480326060524051548065206052)) = box36653_15_gram359_run16 := by decide +kernel

private theorem box36653_15_gram359_run : box36653_15_gram355_right.bind (run row36653Orientation.signs 24 0x405154803260605240515480652060526520645360524051548043806520531040856184605240516580538031808150) = box36653_15_gram359_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x405154803260605240515480652060526520645360524051548043806520531040856184605240516580538031808150 box36653_15_gram359_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4051548032606052405154806520605265206453605240515480438065205310 box36653_15_gram359_run8_eq (box36653_15_gram359_run16_eq))

private def box36653_15_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram359_run16 0 0 5 8 (-115145091884018) false).map Grid.toRows)
private def box36653_15_gram359_left : Option (Grid 11) := box36653_15_gram359_leftRows.map Grid.ofRows
private theorem box36653_15_gram359_left_eq : splitChild? row36653Orientation.signs box36653_15_gram359_run16 0 0 5 8 (-115145091884018) false = box36653_15_gram359_left := by decide +kernel

private def box36653_15_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram359_run16 0 0 5 8 (-115145091884018) true).map Grid.toRows)
private def box36653_15_gram359_right : Option (Grid 11) := box36653_15_gram359_rightRows.map Grid.ofRows
private theorem box36653_15_gram359_right_eq : splitChild? row36653Orientation.signs box36653_15_gram359_run16 0 0 5 8 (-115145091884018) true = box36653_15_gram359_right := by decide +kernel

private def box36653_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram359_left.bind (run row36653Orientation.signs 8 0x50424251405150415410428640864085645360524051658054805380438082506520))).map Grid.toRows)
private def box36653_15_gram360_run0 : Option (Grid 11) := box36653_15_gram360_run0Rows.map Grid.ofRows
private theorem box36653_15_gram360_run0_eq : (box36653_15_gram359_left.bind (run row36653Orientation.signs 8 0x50424251405150415410428640864085645360524051658054805380438082506520)) = box36653_15_gram360_run0 := by decide +kernel

private def box36653_15_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram360_run0.bind (run row36653Orientation.signs 8 0x504242514051504154104286408640856453))).map Grid.toRows)
private def box36653_15_gram360_run8 : Option (Grid 11) := box36653_15_gram360_run8Rows.map Grid.ofRows
private theorem box36653_15_gram360_run8_eq : (box36653_15_gram360_run0.bind (run row36653Orientation.signs 8 0x504242514051504154104286408640856453)) = box36653_15_gram360_run8 := by decide +kernel

private def box36653_15_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram360_run8.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_15_gram360_run16 : Option (Grid 11) := box36653_15_gram360_run16Rows.map Grid.ofRows
private theorem box36653_15_gram360_run16_eq : (box36653_15_gram360_run8.bind (run row36653Orientation.signs 1 0x5042)) = box36653_15_gram360_run16 := by decide +kernel

private theorem box36653_15_gram360_run : box36653_15_gram359_left.bind (run row36653Orientation.signs 17 0x50424251405150415410428640864085645360524051658054805380438082506520) = box36653_15_gram360_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50424251405150415410428640864085645360524051658054805380438082506520 box36653_15_gram360_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504242514051504154104286408640856453 box36653_15_gram360_run8_eq (box36653_15_gram360_run16_eq))

def box36653_15_gram360 : Tree 11 := .close 17 0x50424251405150415410428640864085645360524051658054805380438082506520
private theorem box36653_15_gram360_checked : box36653_15_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram359_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram360_run (by decide +kernel)

private def box36653_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram359_right.bind (run row36653Orientation.signs 8 0x421042862186408661846084406381626052613232616531643143215380612042866184605264314380318082508150652061204210))).map Grid.toRows)
private def box36653_15_gram361_run0 : Option (Grid 11) := box36653_15_gram361_run0Rows.map Grid.ofRows
private theorem box36653_15_gram361_run0_eq : (box36653_15_gram359_right.bind (run row36653Orientation.signs 8 0x421042862186408661846084406381626052613232616531643143215380612042866184605264314380318082508150652061204210)) = box36653_15_gram361_run0 := by decide +kernel

private def box36653_15_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram361_run0.bind (run row36653Orientation.signs 8 0x4210428621864086618460844063816260526132326165316431432153806120428661846052))).map Grid.toRows)
private def box36653_15_gram361_run8 : Option (Grid 11) := box36653_15_gram361_run8Rows.map Grid.ofRows
private theorem box36653_15_gram361_run8_eq : (box36653_15_gram361_run0.bind (run row36653Orientation.signs 8 0x4210428621864086618460844063816260526132326165316431432153806120428661846052)) = box36653_15_gram361_run8 := by decide +kernel

private def box36653_15_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram361_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184608440638162605261323261))).map Grid.toRows)
private def box36653_15_gram361_run16 : Option (Grid 11) := box36653_15_gram361_run16Rows.map Grid.ofRows
private theorem box36653_15_gram361_run16_eq : (box36653_15_gram361_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184608440638162605261323261)) = box36653_15_gram361_run16 := by decide +kernel

private def box36653_15_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram361_run16.bind (run row36653Orientation.signs 3 0x421042862186))).map Grid.toRows)
private def box36653_15_gram361_run24 : Option (Grid 11) := box36653_15_gram361_run24Rows.map Grid.ofRows
private theorem box36653_15_gram361_run24_eq : (box36653_15_gram361_run16.bind (run row36653Orientation.signs 3 0x421042862186)) = box36653_15_gram361_run24 := by decide +kernel

private theorem box36653_15_gram361_run : box36653_15_gram359_right.bind (run row36653Orientation.signs 27 0x421042862186408661846084406381626052613232616531643143215380612042866184605264314380318082508150652061204210) = box36653_15_gram361_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x421042862186408661846084406381626052613232616531643143215380612042866184605264314380318082508150652061204210 box36653_15_gram361_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4210428621864086618460844063816260526132326165316431432153806120428661846052 box36653_15_gram361_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x42104286218640866184608440638162605261323261 box36653_15_gram361_run16_eq (box36653_15_gram361_run24_eq)))

def box36653_15_gram361 : Tree 11 := .close 27 0x421042862186408661846084406381626052613232616531643143215380612042866184605264314380318082508150652061204210
private theorem box36653_15_gram361_checked : box36653_15_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram359_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram361_run (by decide +kernel)

def box36653_15_gram359 : Tree 11 := .split 24 0x405154803260605240515480652060526520645360524051548043806520531040856184605240516580538031808150 5 8 (-115145091884018) box36653_15_gram360 box36653_15_gram361
private theorem box36653_15_gram359_checked : box36653_15_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram355_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram359_run box36653_15_gram359_left_eq box36653_15_gram359_right_eq box36653_15_gram360_checked box36653_15_gram361_checked

def box36653_15_gram355 : Tree 11 := .split 1 0x2150 0 8 (66030530111298) box36653_15_gram356 box36653_15_gram359
private theorem box36653_15_gram355_checked : box36653_15_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram347_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram355_run box36653_15_gram355_left_eq box36653_15_gram355_right_eq box36653_15_gram356_checked box36653_15_gram359_checked

def box36653_15_gram347 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram348 box36653_15_gram355
private theorem box36653_15_gram347_checked : box36653_15_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram341_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram347_run box36653_15_gram347_left_eq box36653_15_gram347_right_eq box36653_15_gram348_checked box36653_15_gram355_checked

def box36653_15_gram341 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram342 box36653_15_gram347
private theorem box36653_15_gram341_checked : box36653_15_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram340_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram341_run box36653_15_gram341_left_eq box36653_15_gram341_right_eq box36653_15_gram342_checked box36653_15_gram347_checked

private def box36653_15_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram340_right.bind (run row36653Orientation.signs 8 0x60524051548043803260652060524051548065204085605240516580))).map Grid.toRows)
private def box36653_15_gram362_run0 : Option (Grid 11) := box36653_15_gram362_run0Rows.map Grid.ofRows
private theorem box36653_15_gram362_run0_eq : (box36653_15_gram340_right.bind (run row36653Orientation.signs 8 0x60524051548043803260652060524051548065204085605240516580)) = box36653_15_gram362_run0 := by decide +kernel

private def box36653_15_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram362_run0.bind (run row36653Orientation.signs 6 0x605240515480438032606520))).map Grid.toRows)
private def box36653_15_gram362_run8 : Option (Grid 11) := box36653_15_gram362_run8Rows.map Grid.ofRows
private theorem box36653_15_gram362_run8_eq : (box36653_15_gram362_run0.bind (run row36653Orientation.signs 6 0x605240515480438032606520)) = box36653_15_gram362_run8 := by decide +kernel

private theorem box36653_15_gram362_run : box36653_15_gram340_right.bind (run row36653Orientation.signs 14 0x60524051548043803260652060524051548065204085605240516580) = box36653_15_gram362_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60524051548043803260652060524051548065204085605240516580 box36653_15_gram362_run0_eq (box36653_15_gram362_run8_eq)

private def box36653_15_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram362_run8 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram362_left : Option (Grid 11) := box36653_15_gram362_leftRows.map Grid.ofRows
private theorem box36653_15_gram362_left_eq : splitChild? row36653Orientation.signs box36653_15_gram362_run8 0 0 5 8 (-127423732327198) false = box36653_15_gram362_left := by decide +kernel

private def box36653_15_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram362_run8 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram362_right : Option (Grid 11) := box36653_15_gram362_rightRows.map Grid.ofRows
private theorem box36653_15_gram362_right_eq : splitChild? row36653Orientation.signs box36653_15_gram362_run8 0 0 5 8 (-127423732327198) true = box36653_15_gram362_right := by decide +kernel

private def box36653_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram362_left.bind (run row36653Orientation.signs 8 0x40866084605264806430652040856052405165805480))).map Grid.toRows)
private def box36653_15_gram363_run0 : Option (Grid 11) := box36653_15_gram363_run0Rows.map Grid.ofRows
private theorem box36653_15_gram363_run0_eq : (box36653_15_gram362_left.bind (run row36653Orientation.signs 8 0x40866084605264806430652040856052405165805480)) = box36653_15_gram363_run0 := by decide +kernel

private def box36653_15_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram363_run0.bind (run row36653Orientation.signs 3 0x408660846052))).map Grid.toRows)
private def box36653_15_gram363_run8 : Option (Grid 11) := box36653_15_gram363_run8Rows.map Grid.ofRows
private theorem box36653_15_gram363_run8_eq : (box36653_15_gram363_run0.bind (run row36653Orientation.signs 3 0x408660846052)) = box36653_15_gram363_run8 := by decide +kernel

private theorem box36653_15_gram363_run : box36653_15_gram362_left.bind (run row36653Orientation.signs 11 0x40866084605264806430652040856052405165805480) = box36653_15_gram363_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40866084605264806430652040856052405165805480 box36653_15_gram363_run0_eq (box36653_15_gram363_run8_eq)

def box36653_15_gram363 : Tree 11 := .close 11 0x40866084605264806430652040856052405165805480
private theorem box36653_15_gram363_checked : box36653_15_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram362_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram363_run (by decide +kernel)

private def box36653_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram362_right.bind (run row36653Orientation.signs 4 0x6052652060526520))).map Grid.toRows)
private def box36653_15_gram364_run0 : Option (Grid 11) := box36653_15_gram364_run0Rows.map Grid.ofRows
private theorem box36653_15_gram364_run0_eq : (box36653_15_gram362_right.bind (run row36653Orientation.signs 4 0x6052652060526520)) = box36653_15_gram364_run0 := by decide +kernel

private theorem box36653_15_gram364_run : box36653_15_gram362_right.bind (run row36653Orientation.signs 4 0x6052652060526520) = box36653_15_gram364_run0 :=
  box36653_15_gram364_run0_eq

private def box36653_15_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram364_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram364_left : Option (Grid 11) := box36653_15_gram364_leftRows.map Grid.ofRows
private theorem box36653_15_gram364_left_eq : splitChild? row36653Orientation.signs box36653_15_gram364_run0 0 0 0 5 (188816934543098) false = box36653_15_gram364_left := by decide +kernel

private def box36653_15_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram364_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram364_right : Option (Grid 11) := box36653_15_gram364_rightRows.map Grid.ofRows
private theorem box36653_15_gram364_right_eq : splitChild? row36653Orientation.signs box36653_15_gram364_run0 0 0 0 5 (188816934543098) true = box36653_15_gram364_right := by decide +kernel

private def box36653_15_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram364_left.bind (run row36653Orientation.signs 8 0x6120326031206453605240515480326065205320321061846052405154803180815021506520))).map Grid.toRows)
private def box36653_15_gram365_run0 : Option (Grid 11) := box36653_15_gram365_run0Rows.map Grid.ofRows
private theorem box36653_15_gram365_run0_eq : (box36653_15_gram364_left.bind (run row36653Orientation.signs 8 0x6120326031206453605240515480326065205320321061846052405154803180815021506520)) = box36653_15_gram365_run0 := by decide +kernel

private def box36653_15_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram365_run0.bind (run row36653Orientation.signs 8 0x61203260312064536052405154803260652053203210))).map Grid.toRows)
private def box36653_15_gram365_run8 : Option (Grid 11) := box36653_15_gram365_run8Rows.map Grid.ofRows
private theorem box36653_15_gram365_run8_eq : (box36653_15_gram365_run0.bind (run row36653Orientation.signs 8 0x61203260312064536052405154803260652053203210)) = box36653_15_gram365_run8 := by decide +kernel

private def box36653_15_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram365_run8.bind (run row36653Orientation.signs 3 0x612032603120))).map Grid.toRows)
private def box36653_15_gram365_run16 : Option (Grid 11) := box36653_15_gram365_run16Rows.map Grid.ofRows
private theorem box36653_15_gram365_run16_eq : (box36653_15_gram365_run8.bind (run row36653Orientation.signs 3 0x612032603120)) = box36653_15_gram365_run16 := by decide +kernel

private theorem box36653_15_gram365_run : box36653_15_gram364_left.bind (run row36653Orientation.signs 19 0x6120326031206453605240515480326065205320321061846052405154803180815021506520) = box36653_15_gram365_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6120326031206453605240515480326065205320321061846052405154803180815021506520 box36653_15_gram365_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x61203260312064536052405154803260652053203210 box36653_15_gram365_run8_eq (box36653_15_gram365_run16_eq))

private def box36653_15_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram365_run16 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram365_left : Option (Grid 11) := box36653_15_gram365_leftRows.map Grid.ofRows
private theorem box36653_15_gram365_left_eq : splitChild? row36653Orientation.signs box36653_15_gram365_run16 0 0 0 8 (90587810997658) false = box36653_15_gram365_left := by decide +kernel

private def box36653_15_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram365_run16 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram365_right : Option (Grid 11) := box36653_15_gram365_rightRows.map Grid.ofRows
private theorem box36653_15_gram365_right_eq : splitChild? row36653Orientation.signs box36653_15_gram365_run16 0 0 0 8 (90587810997658) true = box36653_15_gram365_right := by decide +kernel

private def box36653_15_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram365_left.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a285618440516431548053804380318082508150))).map Grid.toRows)
private def box36653_15_gram366_run0 : Option (Grid 11) := box36653_15_gram366_run0Rows.map Grid.ofRows
private theorem box36653_15_gram366_run0_eq : (box36653_15_gram365_left.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a285618440516431548053804380318082508150)) = box36653_15_gram366_run0 := by decide +kernel

private def box36653_15_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run0.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a2856184))).map Grid.toRows)
private def box36653_15_gram366_run8 : Option (Grid 11) := box36653_15_gram366_run8Rows.map Grid.ofRows
private theorem box36653_15_gram366_run8_eq : (box36653_15_gram366_run0.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a2856184)) = box36653_15_gram366_run8 := by decide +kernel

private def box36653_15_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run8.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321))).map Grid.toRows)
private def box36653_15_gram366_run16 : Option (Grid 11) := box36653_15_gram366_run16Rows.map Grid.ofRows
private theorem box36653_15_gram366_run16_eq : (box36653_15_gram366_run8.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321)) = box36653_15_gram366_run16 := by decide +kernel

private def box36653_15_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run16.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184))).map Grid.toRows)
private def box36653_15_gram366_run24 : Option (Grid 11) := box36653_15_gram366_run24Rows.map Grid.ofRows
private theorem box36653_15_gram366_run24_eq : (box36653_15_gram366_run16.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184)) = box36653_15_gram366_run24 := by decide +kernel

private def box36653_15_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run24.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a051))).map Grid.toRows)
private def box36653_15_gram366_run32 : Option (Grid 11) := box36653_15_gram366_run32Rows.map Grid.ofRows
private theorem box36653_15_gram366_run32_eq : (box36653_15_gram366_run24.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a051)) = box36653_15_gram366_run32 := by decide +kernel

private def box36653_15_gram366_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run32.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8))).map Grid.toRows)
private def box36653_15_gram366_run40 : Option (Grid 11) := box36653_15_gram366_run40Rows.map Grid.ofRows
private theorem box36653_15_gram366_run40_eq : (box36653_15_gram366_run32.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8)) = box36653_15_gram366_run40 := by decide +kernel

private def box36653_15_gram366_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run40.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431))).map Grid.toRows)
private def box36653_15_gram366_run48 : Option (Grid 11) := box36653_15_gram366_run48Rows.map Grid.ofRows
private theorem box36653_15_gram366_run48_eq : (box36653_15_gram366_run40.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431)) = box36653_15_gram366_run48 := by decide +kernel

private def box36653_15_gram366_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run48.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a8))).map Grid.toRows)
private def box36653_15_gram366_run56 : Option (Grid 11) := box36653_15_gram366_run56Rows.map Grid.ofRows
private theorem box36653_15_gram366_run56_eq : (box36653_15_gram366_run48.bind (run row36653Orientation.signs 8 0x80646052405242514051653164803180814065206120541053a8)) = box36653_15_gram366_run56 := by decide +kernel

private def box36653_15_gram366_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram366_run56.bind (run row36653Orientation.signs 5 0x80646052405242514051))).map Grid.toRows)
private def box36653_15_gram366_run64 : Option (Grid 11) := box36653_15_gram366_run64Rows.map Grid.ofRows
private theorem box36653_15_gram366_run64_eq : (box36653_15_gram366_run56.bind (run row36653Orientation.signs 5 0x80646052405242514051)) = box36653_15_gram366_run64 := by decide +kernel

private theorem box36653_15_gram366_run : box36653_15_gram365_left.bind (run row36653Orientation.signs 69 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a285618440516431548053804380318082508150) = box36653_15_gram366_run64 :=
  run_from_eq row36653Orientation.signs 8 61 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a285618440516431548053804380318082508150 box36653_15_gram366_run0_eq (run_from_eq row36653Orientation.signs 8 53 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a2856184 box36653_15_gram366_run8_eq (run_from_eq row36653Orientation.signs 8 45 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321 box36653_15_gram366_run16_eq (run_from_eq row36653Orientation.signs 8 37 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184 box36653_15_gram366_run24_eq (run_from_eq row36653Orientation.signs 8 29 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a051 box36653_15_gram366_run32_eq (run_from_eq row36653Orientation.signs 8 21 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8 box36653_15_gram366_run40_eq (run_from_eq row36653Orientation.signs 8 13 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431 box36653_15_gram366_run48_eq (run_from_eq row36653Orientation.signs 8 5 0x80646052405242514051653164803180814065206120541053a8 box36653_15_gram366_run56_eq (box36653_15_gram366_run64_eq))))))))

def box36653_15_gram366 : Tree 11 := .close 69 0x80646052405242514051653164803180814065206120541053a842864086a35461436052405165315431432164a04380326065205320612053a8a685a354a054a08340a260523261a0514051653154314321438053a842866184a354a154a083a342a142405164314321548043805320421032104286a285618440516431548053804380318082508150
private theorem box36653_15_gram366_checked : box36653_15_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram365_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram366_run (by decide +kernel)

private def box36653_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram365_right.bind (run row36653Orientation.signs 8 0x652065106084614360524051543164804380652065a853a84085a354a643605240516431658054805380438031808150))).map Grid.toRows)
private def box36653_15_gram367_run0 : Option (Grid 11) := box36653_15_gram367_run0Rows.map Grid.ofRows
private theorem box36653_15_gram367_run0_eq : (box36653_15_gram365_right.bind (run row36653Orientation.signs 8 0x652065106084614360524051543164804380652065a853a84085a354a643605240516431658054805380438031808150)) = box36653_15_gram367_run0 := by decide +kernel

private def box36653_15_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram367_run0.bind (run row36653Orientation.signs 8 0x652065106084614360524051543164804380652065a853a84085a354a6436052))).map Grid.toRows)
private def box36653_15_gram367_run8 : Option (Grid 11) := box36653_15_gram367_run8Rows.map Grid.ofRows
private theorem box36653_15_gram367_run8_eq : (box36653_15_gram367_run0.bind (run row36653Orientation.signs 8 0x652065106084614360524051543164804380652065a853a84085a354a6436052)) = box36653_15_gram367_run8 := by decide +kernel

private def box36653_15_gram367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram367_run8.bind (run row36653Orientation.signs 8 0x65206510608461436052405154316480))).map Grid.toRows)
private def box36653_15_gram367_run16 : Option (Grid 11) := box36653_15_gram367_run16Rows.map Grid.ofRows
private theorem box36653_15_gram367_run16_eq : (box36653_15_gram367_run8.bind (run row36653Orientation.signs 8 0x65206510608461436052405154316480)) = box36653_15_gram367_run16 := by decide +kernel

private theorem box36653_15_gram367_run : box36653_15_gram365_right.bind (run row36653Orientation.signs 24 0x652065106084614360524051543164804380652065a853a84085a354a643605240516431658054805380438031808150) = box36653_15_gram367_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x652065106084614360524051543164804380652065a853a84085a354a643605240516431658054805380438031808150 box36653_15_gram367_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x652065106084614360524051543164804380652065a853a84085a354a6436052 box36653_15_gram367_run8_eq (box36653_15_gram367_run16_eq))

def box36653_15_gram367 : Tree 11 := .close 24 0x652065106084614360524051543164804380652065a853a84085a354a643605240516431658054805380438031808150
private theorem box36653_15_gram367_checked : box36653_15_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram365_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram367_run (by decide +kernel)

def box36653_15_gram365 : Tree 11 := .split 19 0x6120326031206453605240515480326065205320321061846052405154803180815021506520 0 8 (90587810997658) box36653_15_gram366 box36653_15_gram367
private theorem box36653_15_gram365_checked : box36653_15_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram364_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram365_run box36653_15_gram365_left_eq box36653_15_gram365_right_eq box36653_15_gram366_checked box36653_15_gram367_checked

private def box36653_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram364_right.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a3546052405154804380652053203210408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_15_gram368_run0 : Option (Grid 11) := box36653_15_gram368_run0Rows.map Grid.ofRows
private theorem box36653_15_gram368_run0_eq : (box36653_15_gram364_right.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a3546052405154804380652053203210408560524051658054803180815021506520)) = box36653_15_gram368_run0 := by decide +kernel

private def box36653_15_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram368_run0.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a35460524051548043806520532032104085))).map Grid.toRows)
private def box36653_15_gram368_run8 : Option (Grid 11) := box36653_15_gram368_run8Rows.map Grid.ofRows
private theorem box36653_15_gram368_run8_eq : (box36653_15_gram368_run0.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a35460524051548043806520532032104085)) = box36653_15_gram368_run8 := by decide +kernel

private def box36653_15_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram368_run8.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a354))).map Grid.toRows)
private def box36653_15_gram368_run16 : Option (Grid 11) := box36653_15_gram368_run16Rows.map Grid.ofRows
private theorem box36653_15_gram368_run16_eq : (box36653_15_gram368_run8.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a354)) = box36653_15_gram368_run16 := by decide +kernel

private def box36653_15_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram368_run16.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a083645360524051))).map Grid.toRows)
private def box36653_15_gram368_run24 : Option (Grid 11) := box36653_15_gram368_run24Rows.map Grid.ofRows
private theorem box36653_15_gram368_run24_eq : (box36653_15_gram368_run16.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a083645360524051)) = box36653_15_gram368_run24 := by decide +kernel

private def box36653_15_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram368_run24.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086))).map Grid.toRows)
private def box36653_15_gram368_run32 : Option (Grid 11) := box36653_15_gram368_run32Rows.map Grid.ofRows
private theorem box36653_15_gram368_run32_eq : (box36653_15_gram368_run24.bind (run row36653Orientation.signs 8 0x8654546365436480438053406520541053a843a64086)) = box36653_15_gram368_run32 := by decide +kernel

private def box36653_15_gram368_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram368_run32.bind (run row36653Orientation.signs 3 0x865454636543))).map Grid.toRows)
private def box36653_15_gram368_run40 : Option (Grid 11) := box36653_15_gram368_run40Rows.map Grid.ofRows
private theorem box36653_15_gram368_run40_eq : (box36653_15_gram368_run32.bind (run row36653Orientation.signs 3 0x865454636543)) = box36653_15_gram368_run40 := by decide +kernel

private theorem box36653_15_gram368_run : box36653_15_gram364_right.bind (run row36653Orientation.signs 43 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a3546052405154804380652053203210408560524051658054803180815021506520) = box36653_15_gram368_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a3546052405154804380652053203210408560524051658054803180815021506520 box36653_15_gram368_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a35460524051548043806520532032104085 box36653_15_gram368_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a354 box36653_15_gram368_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a083645360524051 box36653_15_gram368_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x8654546365436480438053406520541053a843a64086 box36653_15_gram368_run32_eq (box36653_15_gram368_run40_eq)))))

def box36653_15_gram368 : Tree 11 := .close 43 0x8654546365436480438053406520541053a843a64086a68560a4a354a054a08364536052405154804380652053a843a6a086a685a3546052405154804380652053203210408560524051658054803180815021506520
private theorem box36653_15_gram368_checked : box36653_15_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram364_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram368_run (by decide +kernel)

def box36653_15_gram364 : Tree 11 := .split 4 0x6052652060526520 0 5 (188816934543098) box36653_15_gram365 box36653_15_gram368
private theorem box36653_15_gram364_checked : box36653_15_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram362_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram364_run box36653_15_gram364_left_eq box36653_15_gram364_right_eq box36653_15_gram365_checked box36653_15_gram368_checked

def box36653_15_gram362 : Tree 11 := .split 14 0x60524051548043803260652060524051548065204085605240516580 5 8 (-127423732327198) box36653_15_gram363 box36653_15_gram364
private theorem box36653_15_gram362_checked : box36653_15_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram362_run box36653_15_gram362_left_eq box36653_15_gram362_right_eq box36653_15_gram363_checked box36653_15_gram364_checked

def box36653_15_gram340 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram341 box36653_15_gram362
theorem box36653_15_gram340_checked : box36653_15_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram312_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram340_run box36653_15_gram340_left_eq box36653_15_gram340_right_eq box36653_15_gram341_checked box36653_15_gram362_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
