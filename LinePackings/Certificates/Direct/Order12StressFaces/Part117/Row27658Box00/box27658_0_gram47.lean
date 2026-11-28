module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram46_left.bind (run row27658Orientation.signs 9 0x213073203210213042979270327097407310))).map Grid.toRows)
private def box27658_0_gram47_run0 : Option (Grid 12) := box27658_0_gram47_run0Rows.map Grid.ofRows
private theorem box27658_0_gram47_run0_eq : (box27658_0_gram46_left.bind (run row27658Orientation.signs 9 0x213073203210213042979270327097407310)) = box27658_0_gram47_run0 := by decide +kernel

private theorem box27658_0_gram47_run : box27658_0_gram46_left.bind (run row27658Orientation.signs 9 0x213073203210213042979270327097407310) = box27658_0_gram47_run0 :=
  box27658_0_gram47_run0_eq

private def box27658_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram47_run0 0 0 1 7 (-81614908877311) false).map Grid.toRows)
private def box27658_0_gram47_left : Option (Grid 12) := box27658_0_gram47_leftRows.map Grid.ofRows
private theorem box27658_0_gram47_left_eq : splitChild? row27658Orientation.signs box27658_0_gram47_run0 0 0 1 7 (-81614908877311) false = box27658_0_gram47_left := by decide +kernel

private def box27658_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram47_run0 0 0 1 7 (-81614908877311) true).map Grid.toRows)
private def box27658_0_gram47_right : Option (Grid 12) := box27658_0_gram47_rightRows.map Grid.ofRows
private theorem box27658_0_gram47_right_eq : splitChild? row27658Orientation.signs box27658_0_gram47_run0 0 0 1 7 (-81614908877311) true = box27658_0_gram47_right := by decide +kernel

private def box27658_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram47_left.bind (run row27658Orientation.signs 6 0x321050747653547140712170))).map Grid.toRows)
private def box27658_0_gram48_run0 : Option (Grid 12) := box27658_0_gram48_run0Rows.map Grid.ofRows
private theorem box27658_0_gram48_run0_eq : (box27658_0_gram47_left.bind (run row27658Orientation.signs 6 0x321050747653547140712170)) = box27658_0_gram48_run0 := by decide +kernel

private theorem box27658_0_gram48_run : box27658_0_gram47_left.bind (run row27658Orientation.signs 6 0x321050747653547140712170) = box27658_0_gram48_run0 :=
  box27658_0_gram48_run0_eq

private def box27658_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram48_run0 0 0 0 7 (73155953377515) false).map Grid.toRows)
private def box27658_0_gram48_left : Option (Grid 12) := box27658_0_gram48_leftRows.map Grid.ofRows
private theorem box27658_0_gram48_left_eq : splitChild? row27658Orientation.signs box27658_0_gram48_run0 0 0 0 7 (73155953377515) false = box27658_0_gram48_left := by decide +kernel

private def box27658_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram48_run0 0 0 0 7 (73155953377515) true).map Grid.toRows)
private def box27658_0_gram48_right : Option (Grid 12) := box27658_0_gram48_rightRows.map Grid.ofRows
private theorem box27658_0_gram48_right_eq : splitChild? row27658Orientation.signs box27658_0_gram48_run0 0 0 0 7 (73155953377515) true = box27658_0_gram48_right := by decide +kernel

private def box27658_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram48_left.bind (run row27658Orientation.signs 32 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b0848073925352714051b690b290987084704370927082709740b54095402130732061205310321061976097b094b084b08380737632507140715021327091702170974073207310))).map Grid.toRows)
private def box27658_0_gram49_run0 : Option (Grid 12) := box27658_0_gram49_run0Rows.map Grid.ofRows
private theorem box27658_0_gram49_run0_eq : (box27658_0_gram48_left.bind (run row27658Orientation.signs 32 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b0848073925352714051b690b290987084704370927082709740b54095402130732061205310321061976097b094b084b08380737632507140715021327091702170974073207310)) = box27658_0_gram49_run0 := by decide +kernel

private def box27658_0_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram49_run0.bind (run row27658Orientation.signs 31 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b084807392535271))).map Grid.toRows)
private def box27658_0_gram49_run32 : Option (Grid 12) := box27658_0_gram49_run32Rows.map Grid.ofRows
private theorem box27658_0_gram49_run32_eq : (box27658_0_gram49_run0.bind (run row27658Orientation.signs 31 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b084807392535271)) = box27658_0_gram49_run32 := by decide +kernel

private theorem box27658_0_gram49_run : box27658_0_gram48_left.bind (run row27658Orientation.signs 63 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b0848073925352714051b690b290987084704370927082709740b54095402130732061205310321061976097b094b084b08380737632507140715021327091702170974073207310) = box27658_0_gram49_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b0848073925352714051b690b290987084704370927082709740b54095402130732061205310321061976097b094b084b08380737632507140715021327091702170974073207310 box27658_0_gram49_run0_eq (box27658_0_gram49_run32_eq)

def box27658_0_gram49 : Tree 12 := .close 63 0xb076b6a5b0a56094b783b68386736453b352a0527632b532653260325271507186215321502171302130b3207320321065ba86b9b296b0848073925352714051b690b290987084704370927082709740b54095402130732061205310321061976097b094b084b08380737632507140715021327091702170974073207310
private theorem box27658_0_gram49_checked : box27658_0_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram49_run (by decide +kernel)

private def box27658_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram48_right.bind (run row27658Orientation.signs 30 0x65bab296b69060979270b1709740b540b094b084613240516120609776325071b2903210b0845074b083807376924071502192703270217097407310))).map Grid.toRows)
private def box27658_0_gram50_run0 : Option (Grid 12) := box27658_0_gram50_run0Rows.map Grid.ofRows
private theorem box27658_0_gram50_run0_eq : (box27658_0_gram48_right.bind (run row27658Orientation.signs 30 0x65bab296b69060979270b1709740b540b094b084613240516120609776325071b2903210b0845074b083807376924071502192703270217097407310)) = box27658_0_gram50_run0 := by decide +kernel

private theorem box27658_0_gram50_run : box27658_0_gram48_right.bind (run row27658Orientation.signs 30 0x65bab296b69060979270b1709740b540b094b084613240516120609776325071b2903210b0845074b083807376924071502192703270217097407310) = box27658_0_gram50_run0 :=
  box27658_0_gram50_run0_eq

private def box27658_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram50_run0 0 0 1 7 (-92949080677878) false).map Grid.toRows)
private def box27658_0_gram50_left : Option (Grid 12) := box27658_0_gram50_leftRows.map Grid.ofRows
private theorem box27658_0_gram50_left_eq : splitChild? row27658Orientation.signs box27658_0_gram50_run0 0 0 1 7 (-92949080677878) false = box27658_0_gram50_left := by decide +kernel

private def box27658_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram50_run0 0 0 1 7 (-92949080677878) true).map Grid.toRows)
private def box27658_0_gram50_right : Option (Grid 12) := box27658_0_gram50_rightRows.map Grid.ofRows
private theorem box27658_0_gram50_right_eq : splitChild? row27658Orientation.signs box27658_0_gram50_run0 0 0 1 7 (-92949080677878) true = box27658_0_gram50_right := by decide +kernel

private def box27658_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram50_left.bind (run row27658Orientation.signs 30 0x7062605276516051615065ba6097b5a660947632653261324051b621b521532132106497b284b184b1526152b28154718271527142715071b1702170))).map Grid.toRows)
private def box27658_0_gram51_run0 : Option (Grid 12) := box27658_0_gram51_run0Rows.map Grid.ofRows
private theorem box27658_0_gram51_run0_eq : (box27658_0_gram50_left.bind (run row27658Orientation.signs 30 0x7062605276516051615065ba6097b5a660947632653261324051b621b521532132106497b284b184b1526152b28154718271527142715071b1702170)) = box27658_0_gram51_run0 := by decide +kernel

private theorem box27658_0_gram51_run : box27658_0_gram50_left.bind (run row27658Orientation.signs 30 0x7062605276516051615065ba6097b5a660947632653261324051b621b521532132106497b284b184b1526152b28154718271527142715071b1702170) = box27658_0_gram51_run0 :=
  box27658_0_gram51_run0_eq

def box27658_0_gram51 : Tree 12 := .close 30 0x7062605276516051615065ba6097b5a660947632653261324051b621b521532132106497b284b184b1526152b28154718271527142715071b1702170
private theorem box27658_0_gram51_checked : box27658_0_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram51_run (by decide +kernel)

private def box27658_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram50_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b1526532813252719541b62153218270b170b5409540213032106197b0a5b284b0848073a052b2815471827152714271807150713270917021707310))).map Grid.toRows)
private def box27658_0_gram52_run0 : Option (Grid 12) := box27658_0_gram52_run0Rows.map Grid.ofRows
private theorem box27658_0_gram52_run0_eq : (box27658_0_gram50_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b1526532813252719541b62153218270b170b5409540213032106197b0a5b284b0848073a052b2815471827152714271807150713270917021707310)) = box27658_0_gram52_run0 := by decide +kernel

private def box27658_0_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram52_run0.bind (run row27658Orientation.signs 2 0x21b8b296))).map Grid.toRows)
private def box27658_0_gram52_run32 : Option (Grid 12) := box27658_0_gram52_run32Rows.map Grid.ofRows
private theorem box27658_0_gram52_run32_eq : (box27658_0_gram52_run0.bind (run row27658Orientation.signs 2 0x21b8b296)) = box27658_0_gram52_run32 := by decide +kernel

private theorem box27658_0_gram52_run : box27658_0_gram50_right.bind (run row27658Orientation.signs 34 0x21b8b296b6a59253b1526532813252719541b62153218270b170b5409540213032106197b0a5b284b0848073a052b2815471827152714271807150713270917021707310) = box27658_0_gram52_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x21b8b296b6a59253b1526532813252719541b62153218270b170b5409540213032106197b0a5b284b0848073a052b2815471827152714271807150713270917021707310 box27658_0_gram52_run0_eq (box27658_0_gram52_run32_eq)

def box27658_0_gram52 : Tree 12 := .close 34 0x21b8b296b6a59253b1526532813252719541b62153218270b170b5409540213032106197b0a5b284b0848073a052b2815471827152714271807150713270917021707310
private theorem box27658_0_gram52_checked : box27658_0_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram52_run (by decide +kernel)

def box27658_0_gram50 : Tree 12 := .split 30 0x65bab296b69060979270b1709740b540b094b084613240516120609776325071b2903210b0845074b083807376924071502192703270217097407310 1 7 (-92949080677878) box27658_0_gram51 box27658_0_gram52
private theorem box27658_0_gram50_checked : box27658_0_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram50_run box27658_0_gram50_left_eq box27658_0_gram50_right_eq box27658_0_gram51_checked box27658_0_gram52_checked

def box27658_0_gram48 : Tree 12 := .split 6 0x321050747653547140712170 0 7 (73155953377515) box27658_0_gram49 box27658_0_gram50
private theorem box27658_0_gram48_checked : box27658_0_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram48_run box27658_0_gram48_left_eq box27658_0_gram48_right_eq box27658_0_gram49_checked box27658_0_gram50_checked

private def box27658_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram47_right.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152763281326132b2818271427142514051954153215021b690b290b1402130732032105087b084b083807376536053653285715471532150213270917021707310))).map Grid.toRows)
private def box27658_0_gram53_run0 : Option (Grid 12) := box27658_0_gram53_run0Rows.map Grid.ofRows
private theorem box27658_0_gram53_run0_eq : (box27658_0_gram47_right.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152763281326132b2818271427142514051954153215021b690b290b1402130732032105087b084b083807376536053653285715471532150213270917021707310)) = box27658_0_gram53_run0 := by decide +kernel

private def box27658_0_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram53_run0.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152))).map Grid.toRows)
private def box27658_0_gram53_run32 : Option (Grid 12) := box27658_0_gram53_run32Rows.map Grid.ofRows
private theorem box27658_0_gram53_run32_eq : (box27658_0_gram53_run0.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152)) = box27658_0_gram53_run32 := by decide +kernel

private theorem box27658_0_gram53_run : box27658_0_gram47_right.bind (run row27658Orientation.signs 64 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152763281326132b2818271427142514051954153215021b690b290b1402130732032105087b084b083807376536053653285715471532150213270917021707310) = box27658_0_gram53_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152763281326132b2818271427142514051954153215021b690b290b1402130732032105087b084b083807376536053653285715471532150213270917021707310 box27658_0_gram53_run0_eq (box27658_0_gram53_run32_eq)

def box27658_0_gram53 : Tree 12 := .close 64 0x32b8b397b387b796b29692839253763282719541b6215321b690987091706170b74097409540b14021307320321061976097b296b094b284b084807392536152763281326132b2818271427142514051954153215021b690b290b1402130732032105087b084b083807376536053653285715471532150213270917021707310
private theorem box27658_0_gram53_checked : box27658_0_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram53_run (by decide +kernel)

def box27658_0_gram47 : Tree 12 := .split 9 0x213073203210213042979270327097407310 1 7 (-81614908877311) box27658_0_gram48 box27658_0_gram53
theorem box27658_0_gram47_checked : box27658_0_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram47_run box27658_0_gram47_left_eq box27658_0_gram47_right_eq box27658_0_gram48_checked box27658_0_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
