module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.Bounds

/-! # Gram checks for row 22007 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram38_left.bind (run row22007Orientation.signs 5 0x86726072827174207120))).map Grid.toRows)
private def box22007_11_gram39_run0 : Option (Grid 12) := box22007_11_gram39_run0Rows.map Grid.ofRows
private theorem box22007_11_gram39_run0_eq : (box22007_11_gram38_left.bind (run row22007Orientation.signs 5 0x86726072827174207120)) = box22007_11_gram39_run0 := by decide +kernel

private theorem box22007_11_gram39_run : box22007_11_gram38_left.bind (run row22007Orientation.signs 5 0x86726072827174207120) = box22007_11_gram39_run0 :=
  box22007_11_gram39_run0_eq

private def box22007_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram39_run0 0 0 1 2 (95131475313636) false).map Grid.toRows)
private def box22007_11_gram39_left : Option (Grid 12) := box22007_11_gram39_leftRows.map Grid.ofRows
private theorem box22007_11_gram39_left_eq : splitChild? row22007Orientation.signs box22007_11_gram39_run0 0 0 1 2 (95131475313636) false = box22007_11_gram39_left := by decide +kernel

private def box22007_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram39_run0 0 0 1 2 (95131475313636) true).map Grid.toRows)
private def box22007_11_gram39_right : Option (Grid 12) := box22007_11_gram39_rightRows.map Grid.ofRows
private theorem box22007_11_gram39_right_eq : splitChild? row22007Orientation.signs box22007_11_gram39_run0 0 0 1 2 (95131475313636) true = box22007_11_gram39_right := by decide +kernel

private def box22007_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram39_left.bind (run row22007Orientation.signs 8 0x40515421427674604051542150213210))).map Grid.toRows)
private def box22007_11_gram40_run0 : Option (Grid 12) := box22007_11_gram40_run0Rows.map Grid.ofRows
private theorem box22007_11_gram40_run0_eq : (box22007_11_gram39_left.bind (run row22007Orientation.signs 8 0x40515421427674604051542150213210)) = box22007_11_gram40_run0 := by decide +kernel

private theorem box22007_11_gram40_run : box22007_11_gram39_left.bind (run row22007Orientation.signs 8 0x40515421427674604051542150213210) = box22007_11_gram40_run0 :=
  box22007_11_gram40_run0_eq

private def box22007_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram40_run0 0 0 0 7 (178367852464007) false).map Grid.toRows)
private def box22007_11_gram40_left : Option (Grid 12) := box22007_11_gram40_leftRows.map Grid.ofRows
private theorem box22007_11_gram40_left_eq : splitChild? row22007Orientation.signs box22007_11_gram40_run0 0 0 0 7 (178367852464007) false = box22007_11_gram40_left := by decide +kernel

private def box22007_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram40_run0 0 0 0 7 (178367852464007) true).map Grid.toRows)
private def box22007_11_gram40_right : Option (Grid 12) := box22007_11_gram40_rightRows.map Grid.ofRows
private theorem box22007_11_gram40_right_eq : splitChild? row22007Orientation.signs box22007_11_gram40_run0 0 0 0 7 (178367852464007) true = box22007_11_gram40_right := by decide +kernel

private def box22007_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram40_left.bind (run row22007Orientation.signs 32 0xa586a086427694607460a640a0869043405154214321a640a08642767460a640a086405154219460a640a0864276a674a7649043a042853281328032867182714051542143219460746065206120a2874276a76460728132827174607120))).map Grid.toRows)
private def box22007_11_gram41_run0 : Option (Grid 12) := box22007_11_gram41_run0Rows.map Grid.ofRows
private theorem box22007_11_gram41_run0_eq : (box22007_11_gram40_left.bind (run row22007Orientation.signs 32 0xa586a086427694607460a640a0869043405154214321a640a08642767460a640a086405154219460a640a0864276a674a7649043a042853281328032867182714051542143219460746065206120a2874276a76460728132827174607120)) = box22007_11_gram41_run0 := by decide +kernel

private def box22007_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram41_run0.bind (run row22007Orientation.signs 15 0xa586a086427694607460a640a0869043405154214321a640a08642767460))).map Grid.toRows)
private def box22007_11_gram41_run32 : Option (Grid 12) := box22007_11_gram41_run32Rows.map Grid.ofRows
private theorem box22007_11_gram41_run32_eq : (box22007_11_gram41_run0.bind (run row22007Orientation.signs 15 0xa586a086427694607460a640a0869043405154214321a640a08642767460)) = box22007_11_gram41_run32 := by decide +kernel

private theorem box22007_11_gram41_run : box22007_11_gram40_left.bind (run row22007Orientation.signs 47 0xa586a086427694607460a640a0869043405154214321a640a08642767460a640a086405154219460a640a0864276a674a7649043a042853281328032867182714051542143219460746065206120a2874276a76460728132827174607120) = box22007_11_gram41_run32 :=
  run_from_eq row22007Orientation.signs 32 15 0xa586a086427694607460a640a0869043405154214321a640a08642767460a640a086405154219460a640a0864276a674a7649043a042853281328032867182714051542143219460746065206120a2874276a76460728132827174607120 box22007_11_gram41_run0_eq (box22007_11_gram41_run32_eq)

private def box22007_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram41_run32 0 0 1 2 (90097231847229) false).map Grid.toRows)
private def box22007_11_gram41_left : Option (Grid 12) := box22007_11_gram41_leftRows.map Grid.ofRows
private theorem box22007_11_gram41_left_eq : splitChild? row22007Orientation.signs box22007_11_gram41_run32 0 0 1 2 (90097231847229) false = box22007_11_gram41_left := by decide +kernel

private def box22007_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram41_run32 0 0 1 2 (90097231847229) true).map Grid.toRows)
private def box22007_11_gram41_right : Option (Grid 12) := box22007_11_gram41_rightRows.map Grid.ofRows
private theorem box22007_11_gram41_right_eq : splitChild? row22007Orientation.signs box22007_11_gram41_run32 0 0 1 2 (90097231847229) true = box22007_11_gram41_right := by decide +kernel

private def box22007_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram41_left.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b586759560a940a640652095baa5b9a586a086957395439043853275328032867182714051542173215321432150219760a940a640712061203210))).map Grid.toRows)
private def box22007_11_gram42_run0 : Option (Grid 12) := box22007_11_gram42_run0Rows.map Grid.ofRows
private theorem box22007_11_gram42_run0_eq : (box22007_11_gram41_left.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b586759560a940a640652095baa5b9a586a086957395439043853275328032867182714051542173215321432150219760a940a640712061203210)) = box22007_11_gram42_run0 := by decide +kernel

private def box22007_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram42_run0.bind (run row22007Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box22007_11_gram42_run32 : Option (Grid 12) := box22007_11_gram42_run32Rows.map Grid.ofRows
private theorem box22007_11_gram42_run32_eq : (box22007_11_gram42_run0.bind (run row22007Orientation.signs 1 0x95ba)) = box22007_11_gram42_run32 := by decide +kernel

private theorem box22007_11_gram42_run : box22007_11_gram41_left.bind (run row22007Orientation.signs 33 0x95baa5b9a586a9b586759560a940a640652095baa5b9a586a086957395439043853275328032867182714051542173215321432150219760a940a640712061203210) = box22007_11_gram42_run32 :=
  run_from_eq row22007Orientation.signs 32 1 0x95baa5b9a586a9b586759560a940a640652095baa5b9a586a086957395439043853275328032867182714051542173215321432150219760a940a640712061203210 box22007_11_gram42_run0_eq (box22007_11_gram42_run32_eq)

def box22007_11_gram42 : Tree 12 := .close 33 0x95baa5b9a586a9b586759560a940a640652095baa5b9a586a086957395439043853275328032867182714051542173215321432150219760a940a640712061203210
private theorem box22007_11_gram42_checked : box22007_11_gram42.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box22007_11_gram42_run (by decide +kernel)

private def box22007_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram41_right.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a0549043405154214321a560956094604260a940a640652095baa5b9a586a0868675a054957380739543904365728532753282714051542173215321432150219760a940a64071203210))).map Grid.toRows)
private def box22007_11_gram43_run0 : Option (Grid 12) := box22007_11_gram43_run0Rows.map Grid.ofRows
private theorem box22007_11_gram43_run0_eq : (box22007_11_gram41_right.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a0549043405154214321a560956094604260a940a640652095baa5b9a586a0868675a054957380739543904365728532753282714051542173215321432150219760a940a64071203210)) = box22007_11_gram43_run0 := by decide +kernel

private def box22007_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram43_run0.bind (run row22007Orientation.signs 8 0x40a9a096a9b5a0549043405154214321))).map Grid.toRows)
private def box22007_11_gram43_run32 : Option (Grid 12) := box22007_11_gram43_run32Rows.map Grid.ofRows
private theorem box22007_11_gram43_run32_eq : (box22007_11_gram43_run0.bind (run row22007Orientation.signs 8 0x40a9a096a9b5a0549043405154214321)) = box22007_11_gram43_run32 := by decide +kernel

private theorem box22007_11_gram43_run : box22007_11_gram41_right.bind (run row22007Orientation.signs 40 0x40a9a096a9b5a0549043405154214321a560956094604260a940a640652095baa5b9a586a0868675a054957380739543904365728532753282714051542173215321432150219760a940a64071203210) = box22007_11_gram43_run32 :=
  run_from_eq row22007Orientation.signs 32 8 0x40a9a096a9b5a0549043405154214321a560956094604260a940a640652095baa5b9a586a0868675a054957380739543904365728532753282714051542173215321432150219760a940a64071203210 box22007_11_gram43_run0_eq (box22007_11_gram43_run32_eq)

def box22007_11_gram43 : Tree 12 := .close 40 0x40a9a096a9b5a0549043405154214321a560956094604260a940a640652095baa5b9a586a0868675a054957380739543904365728532753282714051542173215321432150219760a940a64071203210
private theorem box22007_11_gram43_checked : box22007_11_gram43.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box22007_11_gram43_run (by decide +kernel)

def box22007_11_gram41 : Tree 12 := .split 47 0xa586a086427694607460a640a0869043405154214321a640a08642767460a640a086405154219460a640a0864276a674a7649043a042853281328032867182714051542143219460746065206120a2874276a76460728132827174607120 1 2 (90097231847229) box22007_11_gram42 box22007_11_gram43
private theorem box22007_11_gram41_checked : box22007_11_gram41.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box22007_11_gram41_run box22007_11_gram41_left_eq box22007_11_gram41_right_eq box22007_11_gram42_checked box22007_11_gram43_checked

private def box22007_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram40_right.bind (run row22007Orientation.signs 14 0xa2879043b05281324276b265a7649460746065206072827143217120))).map Grid.toRows)
private def box22007_11_gram44_run0 : Option (Grid 12) := box22007_11_gram44_run0Rows.map Grid.ofRows
private theorem box22007_11_gram44_run0_eq : (box22007_11_gram40_right.bind (run row22007Orientation.signs 14 0xa2879043b05281324276b265a7649460746065206072827143217120)) = box22007_11_gram44_run0 := by decide +kernel

private theorem box22007_11_gram44_run : box22007_11_gram40_right.bind (run row22007Orientation.signs 14 0xa2879043b05281324276b265a7649460746065206072827143217120) = box22007_11_gram44_run0 :=
  box22007_11_gram44_run0_eq

private def box22007_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram44_run0 0 0 1 2 (90097231847229) false).map Grid.toRows)
private def box22007_11_gram44_left : Option (Grid 12) := box22007_11_gram44_leftRows.map Grid.ofRows
private theorem box22007_11_gram44_left_eq : splitChild? row22007Orientation.signs box22007_11_gram44_run0 0 0 1 2 (90097231847229) false = box22007_11_gram44_left := by decide +kernel

private def box22007_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram44_run0 0 0 1 2 (90097231847229) true).map Grid.toRows)
private def box22007_11_gram44_right : Option (Grid 12) := box22007_11_gram44_rightRows.map Grid.ofRows
private theorem box22007_11_gram44_right_eq : splitChild? row22007Orientation.signs box22007_11_gram44_run0 0 0 1 2 (90097231847229) true = box22007_11_gram44_right := by decide +kernel

private def box22007_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram44_left.bind (run row22007Orientation.signs 32 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695b0549043b0528132803286718271b490956094607460a6406520a086b065a68490436172a0428432813280328671827140515421432150219460712061203210))).map Grid.toRows)
private def box22007_11_gram45_run0 : Option (Grid 12) := box22007_11_gram45_run0Rows.map Grid.ofRows
private theorem box22007_11_gram45_run0_eq : (box22007_11_gram44_left.bind (run row22007Orientation.signs 32 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695b0549043b0528132803286718271b490956094607460a6406520a086b065a68490436172a0428432813280328671827140515421432150219460712061203210)) = box22007_11_gram45_run0 := by decide +kernel

private def box22007_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram45_run0.bind (run row22007Orientation.signs 25 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695))).map Grid.toRows)
private def box22007_11_gram45_run32 : Option (Grid 12) := box22007_11_gram45_run32Rows.map Grid.ofRows
private theorem box22007_11_gram45_run32_eq : (box22007_11_gram45_run0.bind (run row22007Orientation.signs 25 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695)) = box22007_11_gram45_run32 := by decide +kernel

private theorem box22007_11_gram45_run : box22007_11_gram44_left.bind (run row22007Orientation.signs 57 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695b0549043b0528132803286718271b490956094607460a6406520a086b065a68490436172a0428432813280328671827140515421432150219460712061203210) = box22007_11_gram45_run32 :=
  run_from_eq row22007Orientation.signs 32 25 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695b0549043b0528132803286718271b490956094607460a6406520a086b065a68490436172a0428432813280328671827140515421432150219460712061203210 box22007_11_gram45_run0_eq (box22007_11_gram45_run32_eq)

def box22007_11_gram45 : Tree 12 := .close 57 0xb094b064904394b0b4a0b690b4909460a0b9a086b0659043803286718271405154214321b6909460a940a640a0864276b695b0549043b0528132803286718271b490956094607460a6406520a086b065a68490436172a0428432813280328671827140515421432150219460712061203210
private theorem box22007_11_gram45_checked : box22007_11_gram45.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box22007_11_gram45_run (by decide +kernel)

private def box22007_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram44_right.bind (run row22007Orientation.signs 32 0xb065b09494b0b4a0b690b4909460a086b065904386714051542143218021b69094604260b640a6406520a086b065a684b05490436172b052a042843281328032867182714051542143215021b4909460712061203210))).map Grid.toRows)
private def box22007_11_gram46_run0 : Option (Grid 12) := box22007_11_gram46_run0Rows.map Grid.ofRows
private theorem box22007_11_gram46_run0_eq : (box22007_11_gram44_right.bind (run row22007Orientation.signs 32 0xb065b09494b0b4a0b690b4909460a086b065904386714051542143218021b69094604260b640a6406520a086b065a684b05490436172b052a042843281328032867182714051542143215021b4909460712061203210)) = box22007_11_gram46_run0 := by decide +kernel

private def box22007_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram46_run0.bind (run row22007Orientation.signs 11 0xb065b09494b0b4a0b690b4909460a086b06590438671))).map Grid.toRows)
private def box22007_11_gram46_run32 : Option (Grid 12) := box22007_11_gram46_run32Rows.map Grid.ofRows
private theorem box22007_11_gram46_run32_eq : (box22007_11_gram46_run0.bind (run row22007Orientation.signs 11 0xb065b09494b0b4a0b690b4909460a086b06590438671)) = box22007_11_gram46_run32 := by decide +kernel

private theorem box22007_11_gram46_run : box22007_11_gram44_right.bind (run row22007Orientation.signs 43 0xb065b09494b0b4a0b690b4909460a086b065904386714051542143218021b69094604260b640a6406520a086b065a684b05490436172b052a042843281328032867182714051542143215021b4909460712061203210) = box22007_11_gram46_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xb065b09494b0b4a0b690b4909460a086b065904386714051542143218021b69094604260b640a6406520a086b065a684b05490436172b052a042843281328032867182714051542143215021b4909460712061203210 box22007_11_gram46_run0_eq (box22007_11_gram46_run32_eq)

def box22007_11_gram46 : Tree 12 := .close 43 0xb065b09494b0b4a0b690b4909460a086b065904386714051542143218021b69094604260b640a6406520a086b065a684b05490436172b052a042843281328032867182714051542143215021b4909460712061203210
private theorem box22007_11_gram46_checked : box22007_11_gram46.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box22007_11_gram46_run (by decide +kernel)

def box22007_11_gram44 : Tree 12 := .split 14 0xa2879043b05281324276b265a7649460746065206072827143217120 1 2 (90097231847229) box22007_11_gram45 box22007_11_gram46
private theorem box22007_11_gram44_checked : box22007_11_gram44.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box22007_11_gram44_run box22007_11_gram44_left_eq box22007_11_gram44_right_eq box22007_11_gram45_checked box22007_11_gram46_checked

def box22007_11_gram40 : Tree 12 := .split 8 0x40515421427674604051542150213210 0 7 (178367852464007) box22007_11_gram41 box22007_11_gram44
private theorem box22007_11_gram40_checked : box22007_11_gram40.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box22007_11_gram40_run box22007_11_gram40_left_eq box22007_11_gram40_right_eq box22007_11_gram41_checked box22007_11_gram44_checked

private def box22007_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram39_right.bind (run row22007Orientation.signs 32 0x61203210a28790436532813282714051853182315421532143215021946021307120321042769043637294607460213032108132a781827140515421732143215021426021307120321081324051823154215021213073203210))).map Grid.toRows)
private def box22007_11_gram47_run0 : Option (Grid 12) := box22007_11_gram47_run0Rows.map Grid.ofRows
private theorem box22007_11_gram47_run0_eq : (box22007_11_gram39_right.bind (run row22007Orientation.signs 32 0x61203210a28790436532813282714051853182315421532143215021946021307120321042769043637294607460213032108132a781827140515421732143215021426021307120321081324051823154215021213073203210)) = box22007_11_gram47_run0 := by decide +kernel

private def box22007_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram47_run0.bind (run row22007Orientation.signs 13 0x61203210a2879043653281328271405185318231542153214321))).map Grid.toRows)
private def box22007_11_gram47_run32 : Option (Grid 12) := box22007_11_gram47_run32Rows.map Grid.ofRows
private theorem box22007_11_gram47_run32_eq : (box22007_11_gram47_run0.bind (run row22007Orientation.signs 13 0x61203210a2879043653281328271405185318231542153214321)) = box22007_11_gram47_run32 := by decide +kernel

private theorem box22007_11_gram47_run : box22007_11_gram39_right.bind (run row22007Orientation.signs 45 0x61203210a28790436532813282714051853182315421532143215021946021307120321042769043637294607460213032108132a781827140515421732143215021426021307120321081324051823154215021213073203210) = box22007_11_gram47_run32 :=
  run_from_eq row22007Orientation.signs 32 13 0x61203210a28790436532813282714051853182315421532143215021946021307120321042769043637294607460213032108132a781827140515421732143215021426021307120321081324051823154215021213073203210 box22007_11_gram47_run0_eq (box22007_11_gram47_run32_eq)

private def box22007_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram47_run32 0 0 0 7 (178367852464007) false).map Grid.toRows)
private def box22007_11_gram47_left : Option (Grid 12) := box22007_11_gram47_leftRows.map Grid.ofRows
private theorem box22007_11_gram47_left_eq : splitChild? row22007Orientation.signs box22007_11_gram47_run32 0 0 0 7 (178367852464007) false = box22007_11_gram47_left := by decide +kernel

private def box22007_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_11_gram47_run32 0 0 0 7 (178367852464007) true).map Grid.toRows)
private def box22007_11_gram47_right : Option (Grid 12) := box22007_11_gram47_rightRows.map Grid.ofRows
private theorem box22007_11_gram47_right_eq : splitChild? row22007Orientation.signs box22007_11_gram47_run32 0 0 0 7 (178367852464007) true = box22007_11_gram47_right := by decide +kernel

private def box22007_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram47_left.bind (run row22007Orientation.signs 32 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a0864276904365328132867185718271405154214321946074604260a64065206120a0868675a674a764917380739043657263726072a04285327532813282717321946074607120))).map Grid.toRows)
private def box22007_11_gram48_run0 : Option (Grid 12) := box22007_11_gram48_run0Rows.map Grid.ofRows
private theorem box22007_11_gram48_run0_eq : (box22007_11_gram47_left.bind (run row22007Orientation.signs 32 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a0864276904365328132867185718271405154214321946074604260a64065206120a0868675a674a764917380739043657263726072a04285327532813282717321946074607120)) = box22007_11_gram48_run0 := by decide +kernel

private def box22007_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram48_run0.bind (run row22007Orientation.signs 30 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a086427690436532))).map Grid.toRows)
private def box22007_11_gram48_run32 : Option (Grid 12) := box22007_11_gram48_run32Rows.map Grid.ofRows
private theorem box22007_11_gram48_run32_eq : (box22007_11_gram48_run0.bind (run row22007Orientation.signs 30 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a086427690436532)) = box22007_11_gram48_run32 := by decide +kernel

private theorem box22007_11_gram48_run : box22007_11_gram47_left.bind (run row22007Orientation.signs 62 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a0864276904365328132867185718271405154214321946074604260a64065206120a0868675a674a764917380739043657263726072a04285327532813282717321946074607120) = box22007_11_gram48_run32 :=
  run_from_eq row22007Orientation.signs 32 30 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a0864276904365328132867185718271405154214321946074604260a64065206120a0868675a674a764917380739043657263726072a04285327532813282717321946074607120 box22007_11_gram48_run0_eq (box22007_11_gram48_run32_eq)

def box22007_11_gram48 : Tree 12 := .close 62 0xa5b9a9b595739760a560a940a64095baa5b9a586a086a9b59573904385328671957140515421432180219760a5609460a940a640a0864276904365328132867185718271405154214321946074604260a64065206120a0868675a674a764917380739043657263726072a04285327532813282717321946074607120
private theorem box22007_11_gram48_checked : box22007_11_gram48.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box22007_11_gram48_run (by decide +kernel)

private def box22007_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram47_right.bind (run row22007Orientation.signs 32 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b0524051542143218021b4909460a640a0864276b265b065a6749043b052a0428671827180219460746065206120a287a786b265a684607284328132867182717120))).map Grid.toRows)
private def box22007_11_gram49_run0 : Option (Grid 12) := box22007_11_gram49_run0Rows.map Grid.ofRows
private theorem box22007_11_gram49_run0_eq : (box22007_11_gram47_right.bind (run row22007Orientation.signs 32 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b0524051542143218021b4909460a640a0864276b265b065a6749043b052a0428671827180219460746065206120a287a786b265a684607284328132867182717120)) = box22007_11_gram49_run0 := by decide +kernel

private def box22007_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_11_gram49_run0.bind (run row22007Orientation.signs 17 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b052))).map Grid.toRows)
private def box22007_11_gram49_run32 : Option (Grid 12) := box22007_11_gram49_run32Rows.map Grid.ofRows
private theorem box22007_11_gram49_run32_eq : (box22007_11_gram49_run0.bind (run row22007Orientation.signs 17 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b052)) = box22007_11_gram49_run32 := by decide +kernel

private theorem box22007_11_gram49_run : box22007_11_gram47_right.bind (run row22007Orientation.signs 49 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b0524051542143218021b4909460a640a0864276b265b065a6749043b052a0428671827180219460746065206120a287a786b265a684607284328132867182717120) = box22007_11_gram49_run32 :=
  run_from_eq row22007Orientation.signs 32 17 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b0524051542143218021b4909460a640a0864276b265b065a6749043b052a0428671827180219460746065206120a287a786b265a684607284328132867182717120 box22007_11_gram49_run0_eq (box22007_11_gram49_run32_eq)

def box22007_11_gram49 : Tree 12 := .close 49 0xb065b094904394b0b4a0b690b4909460a086b065b690b640a640a086b0549043b0524051542143218021b4909460a640a0864276b265b065a6749043b052a0428671827180219460746065206120a287a786b265a684607284328132867182717120
private theorem box22007_11_gram49_checked : box22007_11_gram49.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box22007_11_gram49_run (by decide +kernel)

def box22007_11_gram47 : Tree 12 := .split 45 0x61203210a28790436532813282714051853182315421532143215021946021307120321042769043637294607460213032108132a781827140515421732143215021426021307120321081324051823154215021213073203210 0 7 (178367852464007) box22007_11_gram48 box22007_11_gram49
private theorem box22007_11_gram47_checked : box22007_11_gram47.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box22007_11_gram47_run box22007_11_gram47_left_eq box22007_11_gram47_right_eq box22007_11_gram48_checked box22007_11_gram49_checked

def box22007_11_gram39 : Tree 12 := .split 5 0x86726072827174207120 1 2 (95131475313636) box22007_11_gram40 box22007_11_gram47
theorem box22007_11_gram39_checked : box22007_11_gram39.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box22007_11_gram39_run box22007_11_gram39_left_eq box22007_11_gram39_right_eq box22007_11_gram40_checked box22007_11_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
