module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds

/-! # Gram checks for row 17501 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17501_14_gram8_run : box17501_14_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_14_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_14_gram2_right

private def box17501_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram2_right 0 0 2 3 (53423108774652) false).map Grid.toRows)
private def box17501_14_gram8_left : Option (Grid 12) := box17501_14_gram8_leftRows.map Grid.ofRows
private theorem box17501_14_gram8_left_eq : splitChild? row17501Orientation.signs box17501_14_gram2_right 0 0 2 3 (53423108774652) false = box17501_14_gram8_left := by decide +kernel

private def box17501_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram2_right 0 0 2 3 (53423108774652) true).map Grid.toRows)
private def box17501_14_gram8_right : Option (Grid 12) := box17501_14_gram8_rightRows.map Grid.ofRows
private theorem box17501_14_gram8_right_eq : splitChild? row17501Orientation.signs box17501_14_gram2_right 0 0 2 3 (53423108774652) true = box17501_14_gram8_right := by decide +kernel

private def box17501_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram8_left.bind (run row17501Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17501_14_gram9_run0 : Option (Grid 12) := box17501_14_gram9_run0Rows.map Grid.ofRows
private theorem box17501_14_gram9_run0_eq : (box17501_14_gram8_left.bind (run row17501Orientation.signs 1 0x8032)) = box17501_14_gram9_run0 := by decide +kernel

private theorem box17501_14_gram9_run : box17501_14_gram8_left.bind (run row17501Orientation.signs 1 0x8032) = box17501_14_gram9_run0 :=
  box17501_14_gram9_run0_eq

private def box17501_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram9_run0 0 0 3 6 (-141622774436083) false).map Grid.toRows)
private def box17501_14_gram9_left : Option (Grid 12) := box17501_14_gram9_leftRows.map Grid.ofRows
private theorem box17501_14_gram9_left_eq : splitChild? row17501Orientation.signs box17501_14_gram9_run0 0 0 3 6 (-141622774436083) false = box17501_14_gram9_left := by decide +kernel

private def box17501_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram9_run0 0 0 3 6 (-141622774436083) true).map Grid.toRows)
private def box17501_14_gram9_right : Option (Grid 12) := box17501_14_gram9_rightRows.map Grid.ofRows
private theorem box17501_14_gram9_right_eq : splitChild? row17501Orientation.signs box17501_14_gram9_run0 0 0 3 6 (-141622774436083) true = box17501_14_gram9_right := by decide +kernel

private def box17501_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram9_left.bind (run row17501Orientation.signs 8 0x61938592708291809286809392839863))).map Grid.toRows)
private def box17501_14_gram10_run0 : Option (Grid 12) := box17501_14_gram10_run0Rows.map Grid.ofRows
private theorem box17501_14_gram10_run0_eq : (box17501_14_gram9_left.bind (run row17501Orientation.signs 8 0x61938592708291809286809392839863)) = box17501_14_gram10_run0 := by decide +kernel

private theorem box17501_14_gram10_run : box17501_14_gram9_left.bind (run row17501Orientation.signs 8 0x61938592708291809286809392839863) = box17501_14_gram10_run0 :=
  box17501_14_gram10_run0_eq

private def box17501_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram10_run0 0 0 2 3 (41100735516681) false).map Grid.toRows)
private def box17501_14_gram10_left : Option (Grid 12) := box17501_14_gram10_leftRows.map Grid.ofRows
private theorem box17501_14_gram10_left_eq : splitChild? row17501Orientation.signs box17501_14_gram10_run0 0 0 2 3 (41100735516681) false = box17501_14_gram10_left := by decide +kernel

private def box17501_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram10_run0 0 0 2 3 (41100735516681) true).map Grid.toRows)
private def box17501_14_gram10_right : Option (Grid 12) := box17501_14_gram10_rightRows.map Grid.ofRows
private theorem box17501_14_gram10_right_eq : splitChild? row17501Orientation.signs box17501_14_gram10_run0 0 0 2 3 (41100735516681) true = box17501_14_gram10_right := by decide +kernel

private def box17501_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram10_left.bind (run row17501Orientation.signs 9 0x53868532b681538653628132613221307320))).map Grid.toRows)
private def box17501_14_gram11_run0 : Option (Grid 12) := box17501_14_gram11_run0Rows.map Grid.ofRows
private theorem box17501_14_gram11_run0_eq : (box17501_14_gram10_left.bind (run row17501Orientation.signs 9 0x53868532b681538653628132613221307320)) = box17501_14_gram11_run0 := by decide +kernel

private theorem box17501_14_gram11_run : box17501_14_gram10_left.bind (run row17501Orientation.signs 9 0x53868532b681538653628132613221307320) = box17501_14_gram11_run0 :=
  box17501_14_gram11_run0_eq

private def box17501_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram11_run0 0 0 3 6 (-152907215653820) false).map Grid.toRows)
private def box17501_14_gram11_left : Option (Grid 12) := box17501_14_gram11_leftRows.map Grid.ofRows
private theorem box17501_14_gram11_left_eq : splitChild? row17501Orientation.signs box17501_14_gram11_run0 0 0 3 6 (-152907215653820) false = box17501_14_gram11_left := by decide +kernel

private def box17501_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram11_run0 0 0 3 6 (-152907215653820) true).map Grid.toRows)
private def box17501_14_gram11_right : Option (Grid 12) := box17501_14_gram11_rightRows.map Grid.ofRows
private theorem box17501_14_gram11_right_eq : splitChild? row17501Orientation.signs box17501_14_gram11_run0 0 0 3 6 (-152907215653820) true = box17501_14_gram11_right := by decide +kernel

private def box17501_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram11_left.bind (run row17501Orientation.signs 22 0x4253a3957395829697a543219586538692834253853243218296b98653868593619392839863916353626132))).map Grid.toRows)
private def box17501_14_gram12_run0 : Option (Grid 12) := box17501_14_gram12_run0Rows.map Grid.ofRows
private theorem box17501_14_gram12_run0_eq : (box17501_14_gram11_left.bind (run row17501Orientation.signs 22 0x4253a3957395829697a543219586538692834253853243218296b98653868593619392839863916353626132)) = box17501_14_gram12_run0 := by decide +kernel

private theorem box17501_14_gram12_run : box17501_14_gram11_left.bind (run row17501Orientation.signs 22 0x4253a3957395829697a543219586538692834253853243218296b98653868593619392839863916353626132) = box17501_14_gram12_run0 :=
  box17501_14_gram12_run0_eq

private def box17501_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram12_run0 0 0 2 3 (34939548887695) false).map Grid.toRows)
private def box17501_14_gram12_left : Option (Grid 12) := box17501_14_gram12_leftRows.map Grid.ofRows
private theorem box17501_14_gram12_left_eq : splitChild? row17501Orientation.signs box17501_14_gram12_run0 0 0 2 3 (34939548887695) false = box17501_14_gram12_left := by decide +kernel

private def box17501_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram12_run0 0 0 2 3 (34939548887695) true).map Grid.toRows)
private def box17501_14_gram12_right : Option (Grid 12) := box17501_14_gram12_rightRows.map Grid.ofRows
private theorem box17501_14_gram12_right_eq : splitChild? row17501Orientation.signs box17501_14_gram12_run0 0 0 2 3 (34939548887695) true = box17501_14_gram12_right := by decide +kernel

private def box17501_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram12_left.bind (run row17501Orientation.signs 11 0xba42a2434321a3954253958685325362432121307320))).map Grid.toRows)
private def box17501_14_gram13_run0 : Option (Grid 12) := box17501_14_gram13_run0Rows.map Grid.ofRows
private theorem box17501_14_gram13_run0_eq : (box17501_14_gram12_left.bind (run row17501Orientation.signs 11 0xba42a2434321a3954253958685325362432121307320)) = box17501_14_gram13_run0 := by decide +kernel

private theorem box17501_14_gram13_run : box17501_14_gram12_left.bind (run row17501Orientation.signs 11 0xba42a2434321a3954253958685325362432121307320) = box17501_14_gram13_run0 :=
  box17501_14_gram13_run0_eq

private def box17501_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram13_run0 0 0 3 6 (-158549436262689) false).map Grid.toRows)
private def box17501_14_gram13_left : Option (Grid 12) := box17501_14_gram13_leftRows.map Grid.ofRows
private theorem box17501_14_gram13_left_eq : splitChild? row17501Orientation.signs box17501_14_gram13_run0 0 0 3 6 (-158549436262689) false = box17501_14_gram13_left := by decide +kernel

private def box17501_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram13_run0 0 0 3 6 (-158549436262689) true).map Grid.toRows)
private def box17501_14_gram13_right : Option (Grid 12) := box17501_14_gram13_rightRows.map Grid.ofRows
private theorem box17501_14_gram13_right_eq : splitChild? row17501Orientation.signs box17501_14_gram13_run0 0 0 3 6 (-158549436262689) true = box17501_14_gram13_right := by decide +kernel

private def box17501_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram13_left.bind (run row17501Orientation.signs 32 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32b361b2a79586a395a095b3a4a2534253a543a243a072ba42853270325032b6814321829695865386a3958193619398638563926391634253a543536261326032))).map Grid.toRows)
private def box17501_14_gram14_run0 : Option (Grid 12) := box17501_14_gram14_run0Rows.map Grid.ofRows
private theorem box17501_14_gram14_run0_eq : (box17501_14_gram13_left.bind (run row17501Orientation.signs 32 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32b361b2a79586a395a095b3a4a2534253a543a243a072ba42853270325032b6814321829695865386a3958193619398638563926391634253a543536261326032)) = box17501_14_gram14_run0 := by decide +kernel

private def box17501_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram14_run0.bind (run row17501Orientation.signs 24 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32))).map Grid.toRows)
private def box17501_14_gram14_run32 : Option (Grid 12) := box17501_14_gram14_run32Rows.map Grid.ofRows
private theorem box17501_14_gram14_run32_eq : (box17501_14_gram14_run0.bind (run row17501Orientation.signs 24 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32)) = box17501_14_gram14_run32 := by decide +kernel

private theorem box17501_14_gram14_run : box17501_14_gram13_left.bind (run row17501Orientation.signs 56 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32b361b2a79586a395a095b3a4a2534253a543a243a072ba42853270325032b6814321829695865386a3958193619398638563926391634253a543536261326032) = box17501_14_gram14_run32 :=
  run_from_eq row17501Orientation.signs 32 24 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32b361b2a79586a395a095b3a4a2534253a543a243a072ba42853270325032b6814321829695865386a3958193619398638563926391634253a543536261326032 box17501_14_gram14_run0_eq (box17501_14_gram14_run32_eq)

def box17501_14_gram14 : Tree 12 := .close 56 0xa693a683a8b2a3b2b382ba72ba32a2b7b2a7a895a395b283ba63a543a243b382a690b2a7a395b3a4a543a243a072ba32b361b2a79586a395a095b3a4a2534253a543a243a072ba42853270325032b6814321829695865386a3958193619398638563926391634253a543536261326032
private theorem box17501_14_gram14_checked : box17501_14_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box17501_14_gram14_run (by decide +kernel)

private def box17501_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram13_right.bind (run row17501Orientation.signs 32 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7b3a4a243b382ba32b2a773a5a395b3a4a253a543a243b382ba42b2a79586a395a543a243853275328296958673a5a395859398638563926382634253a5435362))).map Grid.toRows)
private def box17501_14_gram15_run0 : Option (Grid 12) := box17501_14_gram15_run0Rows.map Grid.ofRows
private theorem box17501_14_gram15_run0_eq : (box17501_14_gram13_right.bind (run row17501Orientation.signs 32 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7b3a4a243b382ba32b2a773a5a395b3a4a253a543a243b382ba42b2a79586a395a543a243853275328296958673a5a395859398638563926382634253a5435362)) = box17501_14_gram15_run0 := by decide +kernel

private def box17501_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram15_run0.bind (run row17501Orientation.signs 14 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7))).map Grid.toRows)
private def box17501_14_gram15_run32 : Option (Grid 12) := box17501_14_gram15_run32Rows.map Grid.ofRows
private theorem box17501_14_gram15_run32_eq : (box17501_14_gram15_run0.bind (run row17501Orientation.signs 14 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7)) = box17501_14_gram15_run32 := by decide +kernel

private theorem box17501_14_gram15_run : box17501_14_gram13_right.bind (run row17501Orientation.signs 46 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7b3a4a243b382ba32b2a773a5a395b3a4a253a543a243b382ba42b2a79586a395a543a243853275328296958673a5a395859398638563926382634253a5435362) = box17501_14_gram15_run32 :=
  run_from_eq row17501Orientation.signs 32 14 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7b3a4a243b382ba32b2a773a5a395b3a4a253a543a243b382ba42b2a79586a395a543a243853275328296958673a5a395859398638563926382634253a5435362 box17501_14_gram15_run0_eq (box17501_14_gram15_run32_eq)

def box17501_14_gram15 : Tree 12 := .close 46 0x32b773a5a395a5b4ba43b543b24343b2b382b342ba32b5327532b2a7b3a4a243b382ba32b2a773a5a395b3a4a253a543a243b382ba42b2a79586a395a543a243853275328296958673a5a395859398638563926382634253a5435362
private theorem box17501_14_gram15_checked : box17501_14_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram15_run (by decide +kernel)

def box17501_14_gram13 : Tree 12 := .split 11 0xba42a2434321a3954253958685325362432121307320 3 6 (-158549436262689) box17501_14_gram14 box17501_14_gram15
private theorem box17501_14_gram13_checked : box17501_14_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram13_run box17501_14_gram13_left_eq box17501_14_gram13_right_eq box17501_14_gram14_checked box17501_14_gram15_checked

private def box17501_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram12_right.bind (run row17501Orientation.signs 32 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120829697a5a39581939263916321634253a543956253625162713261327032923143212130))).map Grid.toRows)
private def box17501_14_gram16_run0 : Option (Grid 12) := box17501_14_gram16_run0Rows.map Grid.ofRows
private theorem box17501_14_gram16_run0_eq : (box17501_14_gram12_right.bind (run row17501Orientation.signs 32 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120829697a5a39581939263916321634253a543956253625162713261327032923143212130)) = box17501_14_gram16_run0 := by decide +kernel

private def box17501_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram16_run0.bind (run row17501Orientation.signs 4 0xb297b29697a5a543))).map Grid.toRows)
private def box17501_14_gram16_run32 : Option (Grid 12) := box17501_14_gram16_run32Rows.map Grid.ofRows
private theorem box17501_14_gram16_run32_eq : (box17501_14_gram16_run0.bind (run row17501Orientation.signs 4 0xb297b29697a5a543)) = box17501_14_gram16_run32 := by decide +kernel

private theorem box17501_14_gram16_run : box17501_14_gram12_right.bind (run row17501Orientation.signs 36 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120829697a5a39581939263916321634253a543956253625162713261327032923143212130) = box17501_14_gram16_run32 :=
  run_from_eq row17501Orientation.signs 32 4 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120829697a5a39581939263916321634253a543956253625162713261327032923143212130 box17501_14_gram16_run0_eq (box17501_14_gram16_run32_eq)

def box17501_14_gram16 : Tree 12 := .close 36 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120829697a5a39581939263916321634253a543956253625162713261327032923143212130
private theorem box17501_14_gram16_checked : box17501_14_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram16_run (by decide +kernel)

def box17501_14_gram12 : Tree 12 := .split 22 0x4253a3957395829697a543219586538692834253853243218296b98653868593619392839863916353626132 2 3 (34939548887695) box17501_14_gram13 box17501_14_gram16
private theorem box17501_14_gram12_checked : box17501_14_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram12_run box17501_14_gram12_left_eq box17501_14_gram12_right_eq box17501_14_gram13_checked box17501_14_gram16_checked

private def box17501_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram11_right.bind (run row17501Orientation.signs 9 0x425343216193928398639163425353624321))).map Grid.toRows)
private def box17501_14_gram17_run0 : Option (Grid 12) := box17501_14_gram17_run0Rows.map Grid.ofRows
private theorem box17501_14_gram17_run0_eq : (box17501_14_gram11_right.bind (run row17501Orientation.signs 9 0x425343216193928398639163425353624321)) = box17501_14_gram17_run0 := by decide +kernel

private theorem box17501_14_gram17_run : box17501_14_gram11_right.bind (run row17501Orientation.signs 9 0x425343216193928398639163425353624321) = box17501_14_gram17_run0 :=
  box17501_14_gram17_run0_eq

private def box17501_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram17_run0 0 0 2 3 (34939548887695) false).map Grid.toRows)
private def box17501_14_gram17_left : Option (Grid 12) := box17501_14_gram17_leftRows.map Grid.ofRows
private theorem box17501_14_gram17_left_eq : splitChild? row17501Orientation.signs box17501_14_gram17_run0 0 0 2 3 (34939548887695) false = box17501_14_gram17_left := by decide +kernel

private def box17501_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram17_run0 0 0 2 3 (34939548887695) true).map Grid.toRows)
private def box17501_14_gram17_right : Option (Grid 12) := box17501_14_gram17_rightRows.map Grid.ofRows
private theorem box17501_14_gram17_right_eq : splitChild? row17501Orientation.signs box17501_14_gram17_run0 0 0 2 3 (34939548887695) true = box17501_14_gram17_right := by decide +kernel

private def box17501_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram17_left.bind (run row17501Orientation.signs 31 0xb382b342b2a7ba95b983b543a543b382b342b532b2a7a243b382ba42b342b2a7a395a243ba429586a395a243956285328296a39592634253536243212130))).map Grid.toRows)
private def box17501_14_gram18_run0 : Option (Grid 12) := box17501_14_gram18_run0Rows.map Grid.ofRows
private theorem box17501_14_gram18_run0_eq : (box17501_14_gram17_left.bind (run row17501Orientation.signs 31 0xb382b342b2a7ba95b983b543a543b382b342b532b2a7a243b382ba42b342b2a7a395a243ba429586a395a243956285328296a39592634253536243212130)) = box17501_14_gram18_run0 := by decide +kernel

private theorem box17501_14_gram18_run : box17501_14_gram17_left.bind (run row17501Orientation.signs 31 0xb382b342b2a7ba95b983b543a543b382b342b532b2a7a243b382ba42b342b2a7a395a243ba429586a395a243956285328296a39592634253536243212130) = box17501_14_gram18_run0 :=
  box17501_14_gram18_run0_eq

def box17501_14_gram18 : Tree 12 := .close 31 0xb382b342b2a7ba95b983b543a543b382b342b532b2a7a243b382ba42b342b2a7a395a243ba429586a395a243956285328296a39592634253536243212130
private theorem box17501_14_gram18_checked : box17501_14_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box17501_14_gram18_run (by decide +kernel)

private def box17501_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram17_right.bind (run row17501Orientation.signs 27 0xba43a3b2b382ba72b321a2b7b2a7a395a543a2439562ba42b2818261a241a3958193928391634253a143956253626132923143212130))).map Grid.toRows)
private def box17501_14_gram19_run0 : Option (Grid 12) := box17501_14_gram19_run0Rows.map Grid.ofRows
private theorem box17501_14_gram19_run0_eq : (box17501_14_gram17_right.bind (run row17501Orientation.signs 27 0xba43a3b2b382ba72b321a2b7b2a7a395a543a2439562ba42b2818261a241a3958193928391634253a143956253626132923143212130)) = box17501_14_gram19_run0 := by decide +kernel

private theorem box17501_14_gram19_run : box17501_14_gram17_right.bind (run row17501Orientation.signs 27 0xba43a3b2b382ba72b321a2b7b2a7a395a543a2439562ba42b2818261a241a3958193928391634253a143956253626132923143212130) = box17501_14_gram19_run0 :=
  box17501_14_gram19_run0_eq

def box17501_14_gram19 : Tree 12 := .close 27 0xba43a3b2b382ba72b321a2b7b2a7a395a543a2439562ba42b2818261a241a3958193928391634253a143956253626132923143212130
private theorem box17501_14_gram19_checked : box17501_14_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram19_run (by decide +kernel)

def box17501_14_gram17 : Tree 12 := .split 9 0x425343216193928398639163425353624321 2 3 (34939548887695) box17501_14_gram18 box17501_14_gram19
private theorem box17501_14_gram17_checked : box17501_14_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_14_gram17_run box17501_14_gram17_left_eq box17501_14_gram17_right_eq box17501_14_gram18_checked box17501_14_gram19_checked

def box17501_14_gram11 : Tree 12 := .split 9 0x53868532b681538653628132613221307320 3 6 (-152907215653820) box17501_14_gram12 box17501_14_gram17
private theorem box17501_14_gram11_checked : box17501_14_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram11_run box17501_14_gram11_left_eq box17501_14_gram11_right_eq box17501_14_gram12_checked box17501_14_gram17_checked

private def box17501_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram10_right.bind (run row17501Orientation.signs 32 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b28182614031642143214230a3958193a543a2434031532143214230a395956251629832a341923140314321421082965386619392839163536261324031432140212130))).map Grid.toRows)
private def box17501_14_gram20_run0 : Option (Grid 12) := box17501_14_gram20_run0Rows.map Grid.ofRows
private theorem box17501_14_gram20_run0_eq : (box17501_14_gram10_right.bind (run row17501Orientation.signs 32 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b28182614031642143214230a3958193a543a2434031532143214230a395956251629832a341923140314321421082965386619392839163536261324031432140212130)) = box17501_14_gram20_run0 := by decide +kernel

private def box17501_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram20_run0.bind (run row17501Orientation.signs 32 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b2818261))).map Grid.toRows)
private def box17501_14_gram20_run32 : Option (Grid 12) := box17501_14_gram20_run32Rows.map Grid.ofRows
private theorem box17501_14_gram20_run32_eq : (box17501_14_gram20_run0.bind (run row17501Orientation.signs 32 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b2818261)) = box17501_14_gram20_run32 := by decide +kernel

private def box17501_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram20_run32.bind (run row17501Orientation.signs 16 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72))).map Grid.toRows)
private def box17501_14_gram20_run64 : Option (Grid 12) := box17501_14_gram20_run64Rows.map Grid.ofRows
private theorem box17501_14_gram20_run64_eq : (box17501_14_gram20_run32.bind (run row17501Orientation.signs 16 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72)) = box17501_14_gram20_run64 := by decide +kernel

private theorem box17501_14_gram20_run : box17501_14_gram10_right.bind (run row17501Orientation.signs 80 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b28182614031642143214230a3958193a543a2434031532143214230a395956251629832a341923140314321421082965386619392839163536261324031432140212130) = box17501_14_gram20_run64 :=
  run_from_eq row17501Orientation.signs 32 48 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b28182614031642143214230a3958193a543a2434031532143214230a395956251629832a341923140314321421082965386619392839163536261324031432140212130 box17501_14_gram20_run0_eq (run_from_eq row17501Orientation.signs 32 16 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b2818261 box17501_14_gram20_run32_eq (box17501_14_gram20_run64_eq))

def box17501_14_gram20 : Tree 12 := .close 80 0x92a8a298a2b78296ba95a8b4b98392839863b543a54384b2b9a2a892b382ba72b972b5629562ba42b34263428432b681b28182619231642143214230a2b7b2a7829697a5a395a8b481936193928398639163a543a243ba4263428432b28182614031642143214230a3958193a543a2434031532143214230a395956251629832a341923140314321421082965386619392839163536261324031432140212130
private theorem box17501_14_gram20_checked : box17501_14_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram20_run (by decide +kernel)

def box17501_14_gram10 : Tree 12 := .split 8 0x61938592708291809286809392839863 2 3 (41100735516681) box17501_14_gram11 box17501_14_gram20
private theorem box17501_14_gram10_checked : box17501_14_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram10_run box17501_14_gram10_left_eq box17501_14_gram10_right_eq box17501_14_gram11_checked box17501_14_gram20_checked

private def box17501_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram9_right.bind (run row17501Orientation.signs 5 0x61939180859692839863))).map Grid.toRows)
private def box17501_14_gram21_run0 : Option (Grid 12) := box17501_14_gram21_run0Rows.map Grid.ofRows
private theorem box17501_14_gram21_run0_eq : (box17501_14_gram9_right.bind (run row17501Orientation.signs 5 0x61939180859692839863)) = box17501_14_gram21_run0 := by decide +kernel

private theorem box17501_14_gram21_run : box17501_14_gram9_right.bind (run row17501Orientation.signs 5 0x61939180859692839863) = box17501_14_gram21_run0 :=
  box17501_14_gram21_run0_eq

private def box17501_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram21_run0 0 0 2 3 (41100735516681) false).map Grid.toRows)
private def box17501_14_gram21_left : Option (Grid 12) := box17501_14_gram21_leftRows.map Grid.ofRows
private theorem box17501_14_gram21_left_eq : splitChild? row17501Orientation.signs box17501_14_gram21_run0 0 0 2 3 (41100735516681) false = box17501_14_gram21_left := by decide +kernel

private def box17501_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram21_run0 0 0 2 3 (41100735516681) true).map Grid.toRows)
private def box17501_14_gram21_right : Option (Grid 12) := box17501_14_gram21_rightRows.map Grid.ofRows
private theorem box17501_14_gram21_right_eq : splitChild? row17501Orientation.signs box17501_14_gram21_run0 0 0 2 3 (41100735516681) true = box17501_14_gram21_right := by decide +kernel

private def box17501_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram21_left.bind (run row17501Orientation.signs 3 0x538673822130))).map Grid.toRows)
private def box17501_14_gram22_run0 : Option (Grid 12) := box17501_14_gram22_run0Rows.map Grid.ofRows
private theorem box17501_14_gram22_run0_eq : (box17501_14_gram21_left.bind (run row17501Orientation.signs 3 0x538673822130)) = box17501_14_gram22_run0 := by decide +kernel

private theorem box17501_14_gram22_run : box17501_14_gram21_left.bind (run row17501Orientation.signs 3 0x538673822130) = box17501_14_gram22_run0 :=
  box17501_14_gram22_run0_eq

private def box17501_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram22_run0 0 0 3 6 (-130338333218346) false).map Grid.toRows)
private def box17501_14_gram22_left : Option (Grid 12) := box17501_14_gram22_leftRows.map Grid.ofRows
private theorem box17501_14_gram22_left_eq : splitChild? row17501Orientation.signs box17501_14_gram22_run0 0 0 3 6 (-130338333218346) false = box17501_14_gram22_left := by decide +kernel

private def box17501_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram22_run0 0 0 3 6 (-130338333218346) true).map Grid.toRows)
private def box17501_14_gram22_right : Option (Grid 12) := box17501_14_gram22_rightRows.map Grid.ofRows
private theorem box17501_14_gram22_right_eq : splitChild? row17501Orientation.signs box17501_14_gram22_run0 0 0 3 6 (-130338333218346) true = box17501_14_gram22_right := by decide +kernel

private def box17501_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram22_left.bind (run row17501Orientation.signs 20 0xa243a3957395958642538532432197a5425395625362813243218296538685939283986392635362))).map Grid.toRows)
private def box17501_14_gram23_run0 : Option (Grid 12) := box17501_14_gram23_run0Rows.map Grid.ofRows
private theorem box17501_14_gram23_run0_eq : (box17501_14_gram22_left.bind (run row17501Orientation.signs 20 0xa243a3957395958642538532432197a5425395625362813243218296538685939283986392635362)) = box17501_14_gram23_run0 := by decide +kernel

private theorem box17501_14_gram23_run : box17501_14_gram22_left.bind (run row17501Orientation.signs 20 0xa243a3957395958642538532432197a5425395625362813243218296538685939283986392635362) = box17501_14_gram23_run0 :=
  box17501_14_gram23_run0_eq

private def box17501_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram23_run0 0 0 2 3 (34939548887695) false).map Grid.toRows)
private def box17501_14_gram23_left : Option (Grid 12) := box17501_14_gram23_leftRows.map Grid.ofRows
private theorem box17501_14_gram23_left_eq : splitChild? row17501Orientation.signs box17501_14_gram23_run0 0 0 2 3 (34939548887695) false = box17501_14_gram23_left := by decide +kernel

private def box17501_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram23_run0 0 0 2 3 (34939548887695) true).map Grid.toRows)
private def box17501_14_gram23_right : Option (Grid 12) := box17501_14_gram23_rightRows.map Grid.ofRows
private theorem box17501_14_gram23_right_eq : splitChild? row17501Orientation.signs box17501_14_gram23_run0 0 0 2 3 (34939548887695) true = box17501_14_gram23_right := by decide +kernel

private def box17501_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram23_left.bind (run row17501Orientation.signs 32 0xa273a24343b2b382a3827382a87287b1a2b7b2a773a5ba95a895a395a8b4b584b983a243b3827182b972956285328432813287b1b2817120b2a7829692634253a24387b25362ba42813271327032b28143212130))).map Grid.toRows)
private def box17501_14_gram24_run0 : Option (Grid 12) := box17501_14_gram24_run0Rows.map Grid.ofRows
private theorem box17501_14_gram24_run0_eq : (box17501_14_gram23_left.bind (run row17501Orientation.signs 32 0xa273a24343b2b382a3827382a87287b1a2b7b2a773a5ba95a895a395a8b4b584b983a243b3827182b972956285328432813287b1b2817120b2a7829692634253a24387b25362ba42813271327032b28143212130)) = box17501_14_gram24_run0 := by decide +kernel

private def box17501_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram24_run0.bind (run row17501Orientation.signs 10 0xa273a24343b2b382a3827382a87287b1a2b7b2a7))).map Grid.toRows)
private def box17501_14_gram24_run32 : Option (Grid 12) := box17501_14_gram24_run32Rows.map Grid.ofRows
private theorem box17501_14_gram24_run32_eq : (box17501_14_gram24_run0.bind (run row17501Orientation.signs 10 0xa273a24343b2b382a3827382a87287b1a2b7b2a7)) = box17501_14_gram24_run32 := by decide +kernel

private theorem box17501_14_gram24_run : box17501_14_gram23_left.bind (run row17501Orientation.signs 42 0xa273a24343b2b382a3827382a87287b1a2b7b2a773a5ba95a895a395a8b4b584b983a243b3827182b972956285328432813287b1b2817120b2a7829692634253a24387b25362ba42813271327032b28143212130) = box17501_14_gram24_run32 :=
  run_from_eq row17501Orientation.signs 32 10 0xa273a24343b2b382a3827382a87287b1a2b7b2a773a5ba95a895a395a8b4b584b983a243b3827182b972956285328432813287b1b2817120b2a7829692634253a24387b25362ba42813271327032b28143212130 box17501_14_gram24_run0_eq (box17501_14_gram24_run32_eq)

def box17501_14_gram24 : Tree 12 := .close 42 0xa273a24343b2b382a3827382a87287b1a2b7b2a773a5ba95a895a395a8b4b584b983a243b3827182b972956285328432813287b1b2817120b2a7829692634253a24387b25362ba42813271327032b28143212130
private theorem box17501_14_gram24_checked : box17501_14_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box17501_14_gram24_run (by decide +kernel)

private def box17501_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram23_right.bind (run row17501Orientation.signs 25 0xb9a4b9839463ba43b382ba726452ba42b342b281a241a2b7b2a78296926394534253a243a1435362ba428132b28143212130))).map Grid.toRows)
private def box17501_14_gram25_run0 : Option (Grid 12) := box17501_14_gram25_run0Rows.map Grid.ofRows
private theorem box17501_14_gram25_run0_eq : (box17501_14_gram23_right.bind (run row17501Orientation.signs 25 0xb9a4b9839463ba43b382ba726452ba42b342b281a241a2b7b2a78296926394534253a243a1435362ba428132b28143212130)) = box17501_14_gram25_run0 := by decide +kernel

private theorem box17501_14_gram25_run : box17501_14_gram23_right.bind (run row17501Orientation.signs 25 0xb9a4b9839463ba43b382ba726452ba42b342b281a241a2b7b2a78296926394534253a243a1435362ba428132b28143212130) = box17501_14_gram25_run0 :=
  box17501_14_gram25_run0_eq

def box17501_14_gram25 : Tree 12 := .close 25 0xb9a4b9839463ba43b382ba726452ba42b342b281a241a2b7b2a78296926394534253a243a1435362ba428132b28143212130
private theorem box17501_14_gram25_checked : box17501_14_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram25_run (by decide +kernel)

def box17501_14_gram23 : Tree 12 := .split 20 0xa243a3957395958642538532432197a5425395625362813243218296538685939283986392635362 2 3 (34939548887695) box17501_14_gram24 box17501_14_gram25
private theorem box17501_14_gram23_checked : box17501_14_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram23_run box17501_14_gram23_left_eq box17501_14_gram23_right_eq box17501_14_gram24_checked box17501_14_gram25_checked

private def box17501_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram22_right.bind (run row17501Orientation.signs 32 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120b287829697a5a395928387b287929562813271327032b281b287829697a573a5a395a893928342539562813243218296a3959283986392638263425353624321))).map Grid.toRows)
private def box17501_14_gram26_run0 : Option (Grid 12) := box17501_14_gram26_run0Rows.map Grid.ofRows
private theorem box17501_14_gram26_run0_eq : (box17501_14_gram22_right.bind (run row17501Orientation.signs 32 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120b287829697a5a395928387b287929562813271327032b281b287829697a573a5a395a893928342539562813243218296a3959283986392638263425353624321)) = box17501_14_gram26_run0 := by decide +kernel

private def box17501_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram26_run0.bind (run row17501Orientation.signs 32 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120))).map Grid.toRows)
private def box17501_14_gram26_run32 : Option (Grid 12) := box17501_14_gram26_run32Rows.map Grid.ofRows
private theorem box17501_14_gram26_run32_eq : (box17501_14_gram26_run0.bind (run row17501Orientation.signs 32 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120)) = box17501_14_gram26_run32 := by decide +kernel

private def box17501_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram26_run32.bind (run row17501Orientation.signs 17 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba95))).map Grid.toRows)
private def box17501_14_gram26_run64 : Option (Grid 12) := box17501_14_gram26_run64Rows.map Grid.ofRows
private theorem box17501_14_gram26_run64_eq : (box17501_14_gram26_run32.bind (run row17501Orientation.signs 17 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba95)) = box17501_14_gram26_run64 := by decide +kernel

private theorem box17501_14_gram26_run : box17501_14_gram22_right.bind (run row17501Orientation.signs 81 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120b287829697a5a395928387b287929562813271327032b281b287829697a573a5a395a893928342539562813243218296a3959283986392638263425353624321) = box17501_14_gram26_run64 :=
  run_from_eq row17501Orientation.signs 32 49 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120b287829697a5a395928387b287929562813271327032b281b287829697a573a5a395a893928342539562813243218296a3959283986392638263425353624321 box17501_14_gram26_run0_eq (run_from_eq row17501Orientation.signs 32 17 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120 box17501_14_gram26_run32_eq (box17501_14_gram26_run64_eq))

def box17501_14_gram26 : Tree 12 := .close 81 0x963292b7b9a7b2979287879697a5b98376929782b382753287b1b281b2a78296ba9571a4b983a243b3827382a1827182b9729562743287b1b281a2b7b2a7ba95a3957395b584b9839283a243b38273827182b972956285328432813287b1b2817120b287829697a5a395928387b287929562813271327032b281b287829697a573a5a395a893928342539562813243218296a3959283986392638263425353624321
private theorem box17501_14_gram26_checked : box17501_14_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram26_run (by decide +kernel)

def box17501_14_gram22 : Tree 12 := .split 3 0x538673822130 3 6 (-130338333218346) box17501_14_gram23 box17501_14_gram26
private theorem box17501_14_gram22_checked : box17501_14_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram22_run box17501_14_gram22_left_eq box17501_14_gram22_right_eq box17501_14_gram23_checked box17501_14_gram26_checked

private def box17501_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram21_right.bind (run row17501Orientation.signs 32 0xa2b7b2a7ba42a2414230a143403143214230a395853240314321423053205362b28182619231403153214321502142108193619391639182516261324031432140212130))).map Grid.toRows)
private def box17501_14_gram27_run0 : Option (Grid 12) := box17501_14_gram27_run0Rows.map Grid.ofRows
private theorem box17501_14_gram27_run0_eq : (box17501_14_gram21_right.bind (run row17501Orientation.signs 32 0xa2b7b2a7ba42a2414230a143403143214230a395853240314321423053205362b28182619231403153214321502142108193619391639182516261324031432140212130)) = box17501_14_gram27_run0 := by decide +kernel

private def box17501_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram27_run0.bind (run row17501Orientation.signs 2 0xa2b7b2a7))).map Grid.toRows)
private def box17501_14_gram27_run32 : Option (Grid 12) := box17501_14_gram27_run32Rows.map Grid.ofRows
private theorem box17501_14_gram27_run32_eq : (box17501_14_gram27_run0.bind (run row17501Orientation.signs 2 0xa2b7b2a7)) = box17501_14_gram27_run32 := by decide +kernel

private theorem box17501_14_gram27_run : box17501_14_gram21_right.bind (run row17501Orientation.signs 34 0xa2b7b2a7ba42a2414230a143403143214230a395853240314321423053205362b28182619231403153214321502142108193619391639182516261324031432140212130) = box17501_14_gram27_run32 :=
  run_from_eq row17501Orientation.signs 32 2 0xa2b7b2a7ba42a2414230a143403143214230a395853240314321423053205362b28182619231403153214321502142108193619391639182516261324031432140212130 box17501_14_gram27_run0_eq (box17501_14_gram27_run32_eq)

private def box17501_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram27_run32 0 0 3 6 (-130338333218346) false).map Grid.toRows)
private def box17501_14_gram27_left : Option (Grid 12) := box17501_14_gram27_leftRows.map Grid.ofRows
private theorem box17501_14_gram27_left_eq : splitChild? row17501Orientation.signs box17501_14_gram27_run32 0 0 3 6 (-130338333218346) false = box17501_14_gram27_left := by decide +kernel

private def box17501_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram27_run32 0 0 3 6 (-130338333218346) true).map Grid.toRows)
private def box17501_14_gram27_right : Option (Grid 12) := box17501_14_gram27_rightRows.map Grid.ofRows
private theorem box17501_14_gram27_right_eq : splitChild? row17501Orientation.signs box17501_14_gram27_run32 0 0 3 6 (-130338333218346) true = box17501_14_gram27_right := by decide +kernel

private def box17501_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram27_left.bind (run row17501Orientation.signs 32 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892b3827382ba72b972a342a281b321a2b7b2a7958697a5a395a8b487b2ba729562ba42b53285328432b28182619231842182968193619392839863916353626132))).map Grid.toRows)
private def box17501_14_gram28_run0 : Option (Grid 12) := box17501_14_gram28_run0Rows.map Grid.ofRows
private theorem box17501_14_gram28_run0_eq : (box17501_14_gram27_left.bind (run row17501Orientation.signs 32 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892b3827382ba72b972a342a281b321a2b7b2a7958697a5a395a8b487b2ba729562ba42b53285328432b28182619231842182968193619392839863916353626132)) = box17501_14_gram28_run0 := by decide +kernel

private def box17501_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram28_run0.bind (run row17501Orientation.signs 13 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892))).map Grid.toRows)
private def box17501_14_gram28_run32 : Option (Grid 12) := box17501_14_gram28_run32Rows.map Grid.ofRows
private theorem box17501_14_gram28_run32_eq : (box17501_14_gram28_run0.bind (run row17501Orientation.signs 13 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892)) = box17501_14_gram28_run32 := by decide +kernel

private theorem box17501_14_gram28_run : box17501_14_gram27_left.bind (run row17501Orientation.signs 45 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892b3827382ba72b972a342a281b321a2b7b2a7958697a5a395a8b487b2ba729562ba42b53285328432b28182619231842182968193619392839863916353626132) = box17501_14_gram28_run32 :=
  run_from_eq row17501Orientation.signs 32 13 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892b3827382ba72b972a342a281b321a2b7b2a7958697a5a395a8b487b2ba729562ba42b53285328432b28182619231842182968193619392839863916353626132 box17501_14_gram28_run0_eq (box17501_14_gram28_run32_eq)

def box17501_14_gram28 : Tree 12 := .close 45 0xb2a7ba97b9a597a5ba95b5a4b983978387b273b287a273a2a892b3827382ba72b972a342a281b321a2b7b2a7958697a5a395a8b487b2ba729562ba42b53285328432b28182619231842182968193619392839863916353626132
private theorem box17501_14_gram28_checked : box17501_14_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box17501_14_gram28_run (by decide +kernel)

private def box17501_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram27_right.bind (run row17501Orientation.signs 21 0xb2a7ba95b9a4b5a4b98394639453b382ba726452b342b532b281a2418296958681939863926342535362))).map Grid.toRows)
private def box17501_14_gram29_run0 : Option (Grid 12) := box17501_14_gram29_run0Rows.map Grid.ofRows
private theorem box17501_14_gram29_run0_eq : (box17501_14_gram27_right.bind (run row17501Orientation.signs 21 0xb2a7ba95b9a4b5a4b98394639453b382ba726452b342b532b281a2418296958681939863926342535362)) = box17501_14_gram29_run0 := by decide +kernel

private theorem box17501_14_gram29_run : box17501_14_gram27_right.bind (run row17501Orientation.signs 21 0xb2a7ba95b9a4b5a4b98394639453b382ba726452b342b532b281a2418296958681939863926342535362) = box17501_14_gram29_run0 :=
  box17501_14_gram29_run0_eq

def box17501_14_gram29 : Tree 12 := .close 21 0xb2a7ba95b9a4b5a4b98394639453b382ba726452b342b532b281a2418296958681939863926342535362
private theorem box17501_14_gram29_checked : box17501_14_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram29_run (by decide +kernel)

def box17501_14_gram27 : Tree 12 := .split 34 0xa2b7b2a7ba42a2414230a143403143214230a395853240314321423053205362b28182619231403153214321502142108193619391639182516261324031432140212130 3 6 (-130338333218346) box17501_14_gram28 box17501_14_gram29
private theorem box17501_14_gram27_checked : box17501_14_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box17501_14_gram27_run box17501_14_gram27_left_eq box17501_14_gram27_right_eq box17501_14_gram28_checked box17501_14_gram29_checked

def box17501_14_gram21 : Tree 12 := .split 5 0x61939180859692839863 2 3 (41100735516681) box17501_14_gram22 box17501_14_gram27
private theorem box17501_14_gram21_checked : box17501_14_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box17501_14_gram21_run box17501_14_gram21_left_eq box17501_14_gram21_right_eq box17501_14_gram22_checked box17501_14_gram27_checked

def box17501_14_gram9 : Tree 12 := .split 1 0x8032 3 6 (-141622774436083) box17501_14_gram10 box17501_14_gram21
private theorem box17501_14_gram9_checked : box17501_14_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram9_run box17501_14_gram9_left_eq box17501_14_gram9_right_eq box17501_14_gram10_checked box17501_14_gram21_checked

private def box17501_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram8_right.bind (run row17501Orientation.signs 5 0x32412130324143212130))).map Grid.toRows)
private def box17501_14_gram30_run0 : Option (Grid 12) := box17501_14_gram30_run0Rows.map Grid.ofRows
private theorem box17501_14_gram30_run0_eq : (box17501_14_gram8_right.bind (run row17501Orientation.signs 5 0x32412130324143212130)) = box17501_14_gram30_run0 := by decide +kernel

private theorem box17501_14_gram30_run : box17501_14_gram8_right.bind (run row17501Orientation.signs 5 0x32412130324143212130) = box17501_14_gram30_run0 :=
  box17501_14_gram30_run0_eq

def box17501_14_gram30 : Tree 12 := .close 5 0x32412130324143212130
private theorem box17501_14_gram30_checked : box17501_14_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram30_run (by decide +kernel)

def box17501_14_gram8 : Tree 12 := .split 0 0x0 2 3 (53423108774652) box17501_14_gram9 box17501_14_gram30
theorem box17501_14_gram8_checked : box17501_14_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_14_gram8_run box17501_14_gram8_left_eq box17501_14_gram8_right_eq box17501_14_gram9_checked box17501_14_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
