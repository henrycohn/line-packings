module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26356_8_start : Option (Grid 12) := box26356_8_startRows.map Grid.ofRows
private theorem box26356_8_start_eq : (some (angleStart row26356Pattern row26356Cuts (206743370393976, 207112806300908))) = box26356_8_start := by decide +kernel

private def box26356_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_start.bind (run row26356Orientation.signs 6 0x549350939153904352618531))).map Grid.toRows)
private def box26356_8_gram0_run0 : Option (Grid 12) := box26356_8_gram0_run0Rows.map Grid.ofRows
private theorem box26356_8_gram0_run0_eq : (box26356_8_start.bind (run row26356Orientation.signs 6 0x549350939153904352618531)) = box26356_8_gram0_run0 := by decide +kernel

private theorem box26356_8_gram0_run : box26356_8_start.bind (run row26356Orientation.signs 6 0x549350939153904352618531) = box26356_8_gram0_run0 :=
  box26356_8_gram0_run0_eq

private def box26356_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram0_run0 0 0 0 7 (114671920349500) false).map Grid.toRows)
private def box26356_8_gram0_left : Option (Grid 12) := box26356_8_gram0_leftRows.map Grid.ofRows
private theorem box26356_8_gram0_left_eq : splitChild? row26356Orientation.signs box26356_8_gram0_run0 0 0 0 7 (114671920349500) false = box26356_8_gram0_left := by decide +kernel

private def box26356_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram0_run0 0 0 0 7 (114671920349500) true).map Grid.toRows)
private def box26356_8_gram0_right : Option (Grid 12) := box26356_8_gram0_rightRows.map Grid.ofRows
private theorem box26356_8_gram0_right_eq : splitChild? row26356Orientation.signs box26356_8_gram0_run0 0 0 0 7 (114671920349500) true = box26356_8_gram0_right := by decide +kernel

private theorem box26356_8_gram1_run : box26356_8_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_8_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_8_gram0_left

private def box26356_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram0_left 0 0 4 7 (-116833522949415) false).map Grid.toRows)
private def box26356_8_gram1_left : Option (Grid 12) := box26356_8_gram1_leftRows.map Grid.ofRows
private theorem box26356_8_gram1_left_eq : splitChild? row26356Orientation.signs box26356_8_gram0_left 0 0 4 7 (-116833522949415) false = box26356_8_gram1_left := by decide +kernel

private def box26356_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram0_left 0 0 4 7 (-116833522949415) true).map Grid.toRows)
private def box26356_8_gram1_right : Option (Grid 12) := box26356_8_gram1_rightRows.map Grid.ofRows
private theorem box26356_8_gram1_right_eq : splitChild? row26356Orientation.signs box26356_8_gram0_left 0 0 4 7 (-116833522949415) true = box26356_8_gram1_right := by decide +kernel

private def box26356_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram1_left.bind (run row26356Orientation.signs 16 0x7430731071947094915490545073749073407430541070949053543050737340))).map Grid.toRows)
private def box26356_8_gram2_run0 : Option (Grid 12) := box26356_8_gram2_run0Rows.map Grid.ofRows
private theorem box26356_8_gram2_run0_eq : (box26356_8_gram1_left.bind (run row26356Orientation.signs 16 0x7430731071947094915490545073749073407430541070949053543050737340)) = box26356_8_gram2_run0 := by decide +kernel

private theorem box26356_8_gram2_run : box26356_8_gram1_left.bind (run row26356Orientation.signs 16 0x7430731071947094915490545073749073407430541070949053543050737340) = box26356_8_gram2_run0 :=
  box26356_8_gram2_run0_eq

def box26356_8_gram2 : Tree 12 := .close 16 0x7430731071947094915490545073749073407430541070949053543050737340
private theorem box26356_8_gram2_checked : box26356_8_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram2_run (by decide +kernel)

private def box26356_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram1_right.bind (run row26356Orientation.signs 10 0x9541547074507540541050745043543054975074))).map Grid.toRows)
private def box26356_8_gram3_run0 : Option (Grid 12) := box26356_8_gram3_run0Rows.map Grid.ofRows
private theorem box26356_8_gram3_run0_eq : (box26356_8_gram1_right.bind (run row26356Orientation.signs 10 0x9541547074507540541050745043543054975074)) = box26356_8_gram3_run0 := by decide +kernel

private theorem box26356_8_gram3_run : box26356_8_gram1_right.bind (run row26356Orientation.signs 10 0x9541547074507540541050745043543054975074) = box26356_8_gram3_run0 :=
  box26356_8_gram3_run0_eq

def box26356_8_gram3 : Tree 12 := .close 10 0x9541547074507540541050745043543054975074
private theorem box26356_8_gram3_checked : box26356_8_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram3_run (by decide +kernel)

def box26356_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-116833522949415) box26356_8_gram2 box26356_8_gram3
private theorem box26356_8_gram1_checked : box26356_8_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram1_run box26356_8_gram1_left_eq box26356_8_gram1_right_eq box26356_8_gram2_checked box26356_8_gram3_checked

private theorem box26356_8_gram4_run : box26356_8_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_8_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_8_gram0_right

private def box26356_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram0_right 0 0 4 7 (-116833522949415) false).map Grid.toRows)
private def box26356_8_gram4_left : Option (Grid 12) := box26356_8_gram4_leftRows.map Grid.ofRows
private theorem box26356_8_gram4_left_eq : splitChild? row26356Orientation.signs box26356_8_gram0_right 0 0 4 7 (-116833522949415) false = box26356_8_gram4_left := by decide +kernel

private def box26356_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram0_right 0 0 4 7 (-116833522949415) true).map Grid.toRows)
private def box26356_8_gram4_right : Option (Grid 12) := box26356_8_gram4_rightRows.map Grid.ofRows
private theorem box26356_8_gram4_right_eq : splitChild? row26356Orientation.signs box26356_8_gram0_right 0 0 4 7 (-116833522949415) true = box26356_8_gram4_right := by decide +kernel

private def box26356_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_8_gram5_run0 : Option (Grid 12) := box26356_8_gram5_run0Rows.map Grid.ofRows
private theorem box26356_8_gram5_run0_eq : (box26356_8_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_8_gram5_run0 := by decide +kernel

private theorem box26356_8_gram5_run : box26356_8_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_8_gram5_run0 :=
  box26356_8_gram5_run0_eq

private def box26356_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram5_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box26356_8_gram5_left : Option (Grid 12) := box26356_8_gram5_leftRows.map Grid.ofRows
private theorem box26356_8_gram5_left_eq : splitChild? row26356Orientation.signs box26356_8_gram5_run0 0 0 0 7 (160892363325204) false = box26356_8_gram5_left := by decide +kernel

private def box26356_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram5_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box26356_8_gram5_right : Option (Grid 12) := box26356_8_gram5_rightRows.map Grid.ofRows
private theorem box26356_8_gram5_right_eq : splitChild? row26356Orientation.signs box26356_8_gram5_run0 0 0 0 7 (160892363325204) true = box26356_8_gram5_right := by decide +kernel

private def box26356_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_8_gram6_run0 : Option (Grid 12) := box26356_8_gram6_run0Rows.map Grid.ofRows
private theorem box26356_8_gram6_run0_eq : (box26356_8_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_8_gram6_run0 := by decide +kernel

private theorem box26356_8_gram6_run : box26356_8_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_8_gram6_run0 :=
  box26356_8_gram6_run0_eq

private def box26356_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram6_run0 0 0 4 7 (-161973164625162) false).map Grid.toRows)
private def box26356_8_gram6_left : Option (Grid 12) := box26356_8_gram6_leftRows.map Grid.ofRows
private theorem box26356_8_gram6_left_eq : splitChild? row26356Orientation.signs box26356_8_gram6_run0 0 0 4 7 (-161973164625162) false = box26356_8_gram6_left := by decide +kernel

private def box26356_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram6_run0 0 0 4 7 (-161973164625162) true).map Grid.toRows)
private def box26356_8_gram6_right : Option (Grid 12) := box26356_8_gram6_rightRows.map Grid.ofRows
private theorem box26356_8_gram6_right_eq : splitChild? row26356Orientation.signs box26356_8_gram6_run0 0 0 4 7 (-161973164625162) true = box26356_8_gram6_right := by decide +kernel

private def box26356_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487607298418541857384739173769471947364964063406310607291327694b5739640213098b7b397b087b784b384718484739273807392536072327076407340))).map Grid.toRows)
private def box26356_8_gram7_run0 : Option (Grid 12) := box26356_8_gram7_run0Rows.map Grid.ofRows
private theorem box26356_8_gram7_run0_eq : (box26356_8_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487607298418541857384739173769471947364964063406310607291327694b5739640213098b7b397b087b784b384718484739273807392536072327076407340)) = box26356_8_gram7_run0 := by decide +kernel

private def box26356_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram7_run0.bind (run row26356Orientation.signs 21 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487))).map Grid.toRows)
private def box26356_8_gram7_run32 : Option (Grid 12) := box26356_8_gram7_run32Rows.map Grid.ofRows
private theorem box26356_8_gram7_run32_eq : (box26356_8_gram7_run0.bind (run row26356Orientation.signs 21 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487)) = box26356_8_gram7_run32 := by decide +kernel

private theorem box26356_8_gram7_run : box26356_8_gram6_left.bind (run row26356Orientation.signs 53 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487607298418541857384739173769471947364964063406310607291327694b5739640213098b7b397b087b784b384718484739273807392536072327076407340) = box26356_8_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 21 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487607298418541857384739173769471947364964063406310607291327694b5739640213098b7b397b087b784b384718484739273807392536072327076407340 box26356_8_gram7_run0_eq (box26356_8_gram7_run32_eq)

def box26356_8_gram7 : Tree 12 := .close 53 0xb083804384b1b041b140b187b395b1957184b08484739173b58771847364b0438541634085b9b5875487607298418541857384739173769471947364964063406310607291327694b5739640213098b7b397b087b784b384718484739273807392536072327076407340
private theorem box26356_8_gram7_checked : box26356_8_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram7_run (by decide +kernel)

private def box26356_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram6_right.bind (run row26356Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26356_8_gram8_run0 : Option (Grid 12) := box26356_8_gram8_run0Rows.map Grid.ofRows
private theorem box26356_8_gram8_run0_eq : (box26356_8_gram6_right.bind (run row26356Orientation.signs 1 0x7194)) = box26356_8_gram8_run0 := by decide +kernel

private theorem box26356_8_gram8_run : box26356_8_gram6_right.bind (run row26356Orientation.signs 1 0x7194) = box26356_8_gram8_run0 :=
  box26356_8_gram8_run0_eq

private def box26356_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram8_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box26356_8_gram8_left : Option (Grid 12) := box26356_8_gram8_leftRows.map Grid.ofRows
private theorem box26356_8_gram8_left_eq : splitChild? row26356Orientation.signs box26356_8_gram8_run0 0 0 0 7 (137782141837352) false = box26356_8_gram8_left := by decide +kernel

private def box26356_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram8_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box26356_8_gram8_right : Option (Grid 12) := box26356_8_gram8_rightRows.map Grid.ofRows
private theorem box26356_8_gram8_right_eq : splitChild? row26356Orientation.signs box26356_8_gram8_run0 0 0 0 7 (137782141837352) true = box26356_8_gram8_right := by decide +kernel

private def box26356_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram8_left.bind (run row26356Orientation.signs 9 0x907474909054547154305073734071407130))).map Grid.toRows)
private def box26356_8_gram9_run0 : Option (Grid 12) := box26356_8_gram9_run0Rows.map Grid.ofRows
private theorem box26356_8_gram9_run0_eq : (box26356_8_gram8_left.bind (run row26356Orientation.signs 9 0x907474909054547154305073734071407130)) = box26356_8_gram9_run0 := by decide +kernel

private theorem box26356_8_gram9_run : box26356_8_gram8_left.bind (run row26356Orientation.signs 9 0x907474909054547154305073734071407130) = box26356_8_gram9_run0 :=
  box26356_8_gram9_run0_eq

def box26356_8_gram9 : Tree 12 := .close 9 0x907474909054547154305073734071407130
private theorem box26356_8_gram9_checked : box26356_8_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram9_run (by decide +kernel)

private def box26356_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130))).map Grid.toRows)
private def box26356_8_gram10_run0 : Option (Grid 12) := box26356_8_gram10_run0Rows.map Grid.ofRows
private theorem box26356_8_gram10_run0_eq : (box26356_8_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130)) = box26356_8_gram10_run0 := by decide +kernel

private theorem box26356_8_gram10_run : box26356_8_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130) = box26356_8_gram10_run0 :=
  box26356_8_gram10_run0_eq

private def box26356_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram10_run0 0 0 4 7 (-139403343787289) false).map Grid.toRows)
private def box26356_8_gram10_left : Option (Grid 12) := box26356_8_gram10_leftRows.map Grid.ofRows
private theorem box26356_8_gram10_left_eq : splitChild? row26356Orientation.signs box26356_8_gram10_run0 0 0 4 7 (-139403343787289) false = box26356_8_gram10_left := by decide +kernel

private def box26356_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram10_run0 0 0 4 7 (-139403343787289) true).map Grid.toRows)
private def box26356_8_gram10_right : Option (Grid 12) := box26356_8_gram10_rightRows.map Grid.ofRows
private theorem box26356_8_gram10_right_eq : splitChild? row26356Orientation.signs box26356_8_gram10_run0 0 0 4 7 (-139403343787289) true = box26356_8_gram10_right := by decide +kernel

private def box26356_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram10_left.bind (run row26356Orientation.signs 30 0xb481b490b195b074b781b571b0417140b1957094b184b084b574907454938471547153719031b187b087b1947194b784917480739132327073407140))).map Grid.toRows)
private def box26356_8_gram11_run0 : Option (Grid 12) := box26356_8_gram11_run0Rows.map Grid.ofRows
private theorem box26356_8_gram11_run0_eq : (box26356_8_gram10_left.bind (run row26356Orientation.signs 30 0xb481b490b195b074b781b571b0417140b1957094b184b084b574907454938471547153719031b187b087b1947194b784917480739132327073407140)) = box26356_8_gram11_run0 := by decide +kernel

private theorem box26356_8_gram11_run : box26356_8_gram10_left.bind (run row26356Orientation.signs 30 0xb481b490b195b074b781b571b0417140b1957094b184b084b574907454938471547153719031b187b087b1947194b784917480739132327073407140) = box26356_8_gram11_run0 :=
  box26356_8_gram11_run0_eq

def box26356_8_gram11 : Tree 12 := .close 30 0xb481b490b195b074b781b571b0417140b1957094b184b084b574907454938471547153719031b187b087b1947194b784917480739132327073407140
private theorem box26356_8_gram11_checked : box26356_8_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram11_run (by decide +kernel)

private def box26356_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram10_right.bind (run row26356Orientation.signs 5 0x74909074905454717140))).map Grid.toRows)
private def box26356_8_gram12_run0 : Option (Grid 12) := box26356_8_gram12_run0Rows.map Grid.ofRows
private theorem box26356_8_gram12_run0_eq : (box26356_8_gram10_right.bind (run row26356Orientation.signs 5 0x74909074905454717140)) = box26356_8_gram12_run0 := by decide +kernel

private theorem box26356_8_gram12_run : box26356_8_gram10_right.bind (run row26356Orientation.signs 5 0x74909074905454717140) = box26356_8_gram12_run0 :=
  box26356_8_gram12_run0_eq

def box26356_8_gram12 : Tree 12 := .close 5 0x74909074905454717140
private theorem box26356_8_gram12_checked : box26356_8_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram12_run (by decide +kernel)

def box26356_8_gram10 : Tree 12 := .split 9 0x719491329273925321305273327073407130 4 7 (-139403343787289) box26356_8_gram11 box26356_8_gram12
private theorem box26356_8_gram10_checked : box26356_8_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram10_run box26356_8_gram10_left_eq box26356_8_gram10_right_eq box26356_8_gram11_checked box26356_8_gram12_checked

def box26356_8_gram8 : Tree 12 := .split 1 0x7194 0 7 (137782141837352) box26356_8_gram9 box26356_8_gram10
private theorem box26356_8_gram8_checked : box26356_8_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram8_run box26356_8_gram8_left_eq box26356_8_gram8_right_eq box26356_8_gram9_checked box26356_8_gram10_checked

def box26356_8_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-161973164625162) box26356_8_gram7 box26356_8_gram8
private theorem box26356_8_gram6_checked : box26356_8_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram6_run box26356_8_gram6_left_eq box26356_8_gram6_right_eq box26356_8_gram7_checked box26356_8_gram8_checked

private def box26356_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_8_gram13_run0 : Option (Grid 12) := box26356_8_gram13_run0Rows.map Grid.ofRows
private theorem box26356_8_gram13_run0_eq : (box26356_8_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_8_gram13_run0 := by decide +kernel

private theorem box26356_8_gram13_run : box26356_8_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_8_gram13_run0 :=
  box26356_8_gram13_run0_eq

private def box26356_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram13_run0 0 0 4 7 (-161973164625162) false).map Grid.toRows)
private def box26356_8_gram13_left : Option (Grid 12) := box26356_8_gram13_leftRows.map Grid.ofRows
private theorem box26356_8_gram13_left_eq : splitChild? row26356Orientation.signs box26356_8_gram13_run0 0 0 4 7 (-161973164625162) false = box26356_8_gram13_left := by decide +kernel

private def box26356_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram13_run0 0 0 4 7 (-161973164625162) true).map Grid.toRows)
private def box26356_8_gram13_right : Option (Grid 12) := box26356_8_gram13_rightRows.map Grid.ofRows
private theorem box26356_8_gram13_right_eq : splitChild? row26356Orientation.signs box26356_8_gram13_run0 0 0 4 7 (-161973164625162) true = box26356_8_gram13_right := by decide +kernel

private def box26356_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram13_left.bind (run row26356Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26356_8_gram14_run0 : Option (Grid 12) := box26356_8_gram14_run0Rows.map Grid.ofRows
private theorem box26356_8_gram14_run0_eq : (box26356_8_gram13_left.bind (run row26356Orientation.signs 1 0x8074)) = box26356_8_gram14_run0 := by decide +kernel

private theorem box26356_8_gram14_run : box26356_8_gram13_left.bind (run row26356Orientation.signs 1 0x8074) = box26356_8_gram14_run0 :=
  box26356_8_gram14_run0_eq

def box26356_8_gram14 : Tree 12 := .close 1 0x8074
private theorem box26356_8_gram14_checked : box26356_8_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram14_run (by decide +kernel)

private theorem box26356_8_gram15_run : box26356_8_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_8_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_8_gram13_right

private def box26356_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram13_right 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box26356_8_gram15_left : Option (Grid 12) := box26356_8_gram15_leftRows.map Grid.ofRows
private theorem box26356_8_gram15_left_eq : splitChild? row26356Orientation.signs box26356_8_gram13_right 0 0 0 7 (184002584813056) false = box26356_8_gram15_left := by decide +kernel

private def box26356_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram13_right 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box26356_8_gram15_right : Option (Grid 12) := box26356_8_gram15_rightRows.map Grid.ofRows
private theorem box26356_8_gram15_right_eq : splitChild? row26356Orientation.signs box26356_8_gram13_right 0 0 0 7 (184002584813056) true = box26356_8_gram15_right := by decide +kernel

private def box26356_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram15_left.bind (run row26356Orientation.signs 4 0x9253527332707340))).map Grid.toRows)
private def box26356_8_gram16_run0 : Option (Grid 12) := box26356_8_gram16_run0Rows.map Grid.ofRows
private theorem box26356_8_gram16_run0_eq : (box26356_8_gram15_left.bind (run row26356Orientation.signs 4 0x9253527332707340)) = box26356_8_gram16_run0 := by decide +kernel

private theorem box26356_8_gram16_run : box26356_8_gram15_left.bind (run row26356Orientation.signs 4 0x9253527332707340) = box26356_8_gram16_run0 :=
  box26356_8_gram16_run0_eq

private def box26356_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram16_run0 0 0 4 7 (-139403343787289) false).map Grid.toRows)
private def box26356_8_gram16_left : Option (Grid 12) := box26356_8_gram16_leftRows.map Grid.ofRows
private theorem box26356_8_gram16_left_eq : splitChild? row26356Orientation.signs box26356_8_gram16_run0 0 0 4 7 (-139403343787289) false = box26356_8_gram16_left := by decide +kernel

private def box26356_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram16_run0 0 0 4 7 (-139403343787289) true).map Grid.toRows)
private def box26356_8_gram16_right : Option (Grid 12) := box26356_8_gram16_rightRows.map Grid.ofRows
private theorem box26356_8_gram16_right_eq : splitChild? row26356Orientation.signs box26356_8_gram16_run0 0 0 4 7 (-139403343787289) true = box26356_8_gram16_right := by decide +kernel

private def box26356_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b175b78171b8b195b57171b8b195b541b195b184b573b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340))).map Grid.toRows)
private def box26356_8_gram17_run0 : Option (Grid 12) := box26356_8_gram17_run0Rows.map Grid.ofRows
private theorem box26356_8_gram17_run0_eq : (box26356_8_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b175b78171b8b195b57171b8b195b541b195b184b573b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340)) = box26356_8_gram17_run0 := by decide +kernel

private def box26356_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram17_run0.bind (run row26356Orientation.signs 3 0x804384b1b175))).map Grid.toRows)
private def box26356_8_gram17_run32 : Option (Grid 12) := box26356_8_gram17_run32Rows.map Grid.ofRows
private theorem box26356_8_gram17_run32_eq : (box26356_8_gram17_run0.bind (run row26356Orientation.signs 3 0x804384b1b175)) = box26356_8_gram17_run32 := by decide +kernel

private theorem box26356_8_gram17_run : box26356_8_gram16_left.bind (run row26356Orientation.signs 35 0x804384b1b175b78171b8b195b57171b8b195b541b195b184b573b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340) = box26356_8_gram17_run32 :=
  run_from_eq row26356Orientation.signs 32 3 0x804384b1b175b78171b8b195b57171b8b195b541b195b184b573b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340 box26356_8_gram17_run0_eq (box26356_8_gram17_run32_eq)

def box26356_8_gram17 : Tree 12 := .close 35 0x804384b1b175b78171b8b195b57171b8b195b541b195b184b573b1877194b38471847364b16491325461634061408430213076206310b7848074927360728470327076407340
private theorem box26356_8_gram17_checked : box26356_8_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram17_run (by decide +kernel)

private def box26356_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram16_right.bind (run row26356Orientation.signs 22 0xb18771b5b17575b471b4b574b174b781b195b754b5715471b187b1957194b574b75491545471714071307340))).map Grid.toRows)
private def box26356_8_gram18_run0 : Option (Grid 12) := box26356_8_gram18_run0Rows.map Grid.ofRows
private theorem box26356_8_gram18_run0_eq : (box26356_8_gram16_right.bind (run row26356Orientation.signs 22 0xb18771b5b17575b471b4b574b174b781b195b754b5715471b187b1957194b574b75491545471714071307340)) = box26356_8_gram18_run0 := by decide +kernel

private theorem box26356_8_gram18_run : box26356_8_gram16_right.bind (run row26356Orientation.signs 22 0xb18771b5b17575b471b4b574b174b781b195b754b5715471b187b1957194b574b75491545471714071307340) = box26356_8_gram18_run0 :=
  box26356_8_gram18_run0_eq

def box26356_8_gram18 : Tree 12 := .close 22 0xb18771b5b17575b471b4b574b174b781b195b754b5715471b187b1957194b574b75491545471714071307340
private theorem box26356_8_gram18_checked : box26356_8_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram18_run (by decide +kernel)

def box26356_8_gram16 : Tree 12 := .split 4 0x9253527332707340 4 7 (-139403343787289) box26356_8_gram17 box26356_8_gram18
private theorem box26356_8_gram16_checked : box26356_8_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram16_run box26356_8_gram16_left_eq box26356_8_gram16_right_eq box26356_8_gram17_checked box26356_8_gram18_checked

private def box26356_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram15_right.bind (run row26356Orientation.signs 16 0xb384927392536072843021307620b08780745273607284703270764073407320))).map Grid.toRows)
private def box26356_8_gram19_run0 : Option (Grid 12) := box26356_8_gram19_run0Rows.map Grid.ofRows
private theorem box26356_8_gram19_run0_eq : (box26356_8_gram15_right.bind (run row26356Orientation.signs 16 0xb384927392536072843021307620b08780745273607284703270764073407320)) = box26356_8_gram19_run0 := by decide +kernel

private theorem box26356_8_gram19_run : box26356_8_gram15_right.bind (run row26356Orientation.signs 16 0xb384927392536072843021307620b08780745273607284703270764073407320) = box26356_8_gram19_run0 :=
  box26356_8_gram19_run0_eq

private def box26356_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram19_run0 0 0 4 7 (-139403343787289) false).map Grid.toRows)
private def box26356_8_gram19_left : Option (Grid 12) := box26356_8_gram19_leftRows.map Grid.ofRows
private theorem box26356_8_gram19_left_eq : splitChild? row26356Orientation.signs box26356_8_gram19_run0 0 0 4 7 (-139403343787289) false = box26356_8_gram19_left := by decide +kernel

private def box26356_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram19_run0 0 0 4 7 (-139403343787289) true).map Grid.toRows)
private def box26356_8_gram19_right : Option (Grid 12) := box26356_8_gram19_rightRows.map Grid.ofRows
private theorem box26356_8_gram19_right_eq : splitChild? row26356Orientation.signs box26356_8_gram19_run0 0 0 4 7 (-139403343787289) true = box26356_8_gram19_right := by decide +kernel

private def box26356_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram19_left.bind (run row26356Orientation.signs 1 0x3074))).map Grid.toRows)
private def box26356_8_gram20_run0 : Option (Grid 12) := box26356_8_gram20_run0Rows.map Grid.ofRows
private theorem box26356_8_gram20_run0_eq : (box26356_8_gram19_left.bind (run row26356Orientation.signs 1 0x3074)) = box26356_8_gram20_run0 := by decide +kernel

private theorem box26356_8_gram20_run : box26356_8_gram19_left.bind (run row26356Orientation.signs 1 0x3074) = box26356_8_gram20_run0 :=
  box26356_8_gram20_run0_eq

def box26356_8_gram20 : Tree 12 := .close 1 0x3074
private theorem box26356_8_gram20_checked : box26356_8_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram20_run (by decide +kernel)

private def box26356_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram19_right.bind (run row26356Orientation.signs 6 0x546161406072762060727620))).map Grid.toRows)
private def box26356_8_gram21_run0 : Option (Grid 12) := box26356_8_gram21_run0Rows.map Grid.ofRows
private theorem box26356_8_gram21_run0_eq : (box26356_8_gram19_right.bind (run row26356Orientation.signs 6 0x546161406072762060727620)) = box26356_8_gram21_run0 := by decide +kernel

private theorem box26356_8_gram21_run : box26356_8_gram19_right.bind (run row26356Orientation.signs 6 0x546161406072762060727620) = box26356_8_gram21_run0 :=
  box26356_8_gram21_run0_eq

private def box26356_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram21_run0 0 0 0 7 (195557695556982) false).map Grid.toRows)
private def box26356_8_gram21_left : Option (Grid 12) := box26356_8_gram21_leftRows.map Grid.ofRows
private theorem box26356_8_gram21_left_eq : splitChild? row26356Orientation.signs box26356_8_gram21_run0 0 0 0 7 (195557695556982) false = box26356_8_gram21_left := by decide +kernel

private def box26356_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram21_run0 0 0 0 7 (195557695556982) true).map Grid.toRows)
private def box26356_8_gram21_right : Option (Grid 12) := box26356_8_gram21_rightRows.map Grid.ofRows
private theorem box26356_8_gram21_right_eq : splitChild? row26356Orientation.signs box26356_8_gram21_run0 0 0 0 7 (195557695556982) true = box26356_8_gram21_right := by decide +kernel

private def box26356_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram21_left.bind (run row26356Orientation.signs 23 0xb083804384b1b341b041b195b587b18485b9b187b195b57491749832913285718471547182713270734071407130))).map Grid.toRows)
private def box26356_8_gram22_run0 : Option (Grid 12) := box26356_8_gram22_run0Rows.map Grid.ofRows
private theorem box26356_8_gram22_run0_eq : (box26356_8_gram21_left.bind (run row26356Orientation.signs 23 0xb083804384b1b341b041b195b587b18485b9b187b195b57491749832913285718471547182713270734071407130)) = box26356_8_gram22_run0 := by decide +kernel

private theorem box26356_8_gram22_run : box26356_8_gram21_left.bind (run row26356Orientation.signs 23 0xb083804384b1b341b041b195b587b18485b9b187b195b57491749832913285718471547182713270734071407130) = box26356_8_gram22_run0 :=
  box26356_8_gram22_run0_eq

def box26356_8_gram22 : Tree 12 := .close 23 0xb083804384b1b341b041b195b587b18485b9b187b195b57491749832913285718471547182713270734071407130
private theorem box26356_8_gram22_checked : box26356_8_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram22_run (by decide +kernel)

private def box26356_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram21_right.bind (run row26356Orientation.signs 32 0xb481b451845185b954b8b587b195b184987385739832b5715371b540b1408430713085b9b187b195b08491748074b5739273807350739832913284715471537182713270734071307320))).map Grid.toRows)
private def box26356_8_gram23_run0 : Option (Grid 12) := box26356_8_gram23_run0Rows.map Grid.ofRows
private theorem box26356_8_gram23_run0_eq : (box26356_8_gram21_right.bind (run row26356Orientation.signs 32 0xb481b451845185b954b8b587b195b184987385739832b5715371b540b1408430713085b9b187b195b08491748074b5739273807350739832913284715471537182713270734071307320)) = box26356_8_gram23_run0 := by decide +kernel

private def box26356_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram23_run0.bind (run row26356Orientation.signs 5 0xb481b451845185b954b8))).map Grid.toRows)
private def box26356_8_gram23_run32 : Option (Grid 12) := box26356_8_gram23_run32Rows.map Grid.ofRows
private theorem box26356_8_gram23_run32_eq : (box26356_8_gram23_run0.bind (run row26356Orientation.signs 5 0xb481b451845185b954b8)) = box26356_8_gram23_run32 := by decide +kernel

private theorem box26356_8_gram23_run : box26356_8_gram21_right.bind (run row26356Orientation.signs 37 0xb481b451845185b954b8b587b195b184987385739832b5715371b540b1408430713085b9b187b195b08491748074b5739273807350739832913284715471537182713270734071307320) = box26356_8_gram23_run32 :=
  run_from_eq row26356Orientation.signs 32 5 0xb481b451845185b954b8b587b195b184987385739832b5715371b540b1408430713085b9b187b195b08491748074b5739273807350739832913284715471537182713270734071307320 box26356_8_gram23_run0_eq (box26356_8_gram23_run32_eq)

def box26356_8_gram23 : Tree 12 := .close 37 0xb481b451845185b954b8b587b195b184987385739832b5715371b540b1408430713085b9b187b195b08491748074b5739273807350739832913284715471537182713270734071307320
private theorem box26356_8_gram23_checked : box26356_8_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram23_run (by decide +kernel)

def box26356_8_gram21 : Tree 12 := .split 6 0x546161406072762060727620 0 7 (195557695556982) box26356_8_gram22 box26356_8_gram23
private theorem box26356_8_gram21_checked : box26356_8_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram21_run box26356_8_gram21_left_eq box26356_8_gram21_right_eq box26356_8_gram22_checked box26356_8_gram23_checked

def box26356_8_gram19 : Tree 12 := .split 16 0xb384927392536072843021307620b08780745273607284703270764073407320 4 7 (-139403343787289) box26356_8_gram20 box26356_8_gram21
private theorem box26356_8_gram19_checked : box26356_8_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram19_run box26356_8_gram19_left_eq box26356_8_gram19_right_eq box26356_8_gram20_checked box26356_8_gram21_checked

def box26356_8_gram15 : Tree 12 := .split 0 0x0 0 7 (184002584813056) box26356_8_gram16 box26356_8_gram19
private theorem box26356_8_gram15_checked : box26356_8_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram15_run box26356_8_gram15_left_eq box26356_8_gram15_right_eq box26356_8_gram16_checked box26356_8_gram19_checked

def box26356_8_gram13 : Tree 12 := .split 1 0x7320 4 7 (-161973164625162) box26356_8_gram14 box26356_8_gram15
private theorem box26356_8_gram13_checked : box26356_8_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram13_run box26356_8_gram13_left_eq box26356_8_gram13_right_eq box26356_8_gram14_checked box26356_8_gram15_checked

def box26356_8_gram5 : Tree 12 := .split 1 0xb784 0 7 (160892363325204) box26356_8_gram6 box26356_8_gram13
private theorem box26356_8_gram5_checked : box26356_8_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram5_run box26356_8_gram5_left_eq box26356_8_gram5_right_eq box26356_8_gram6_checked box26356_8_gram13_checked

private theorem box26356_8_gram24_run : box26356_8_gram4_right.bind (run row26356Orientation.signs 0 0x0) = box26356_8_gram4_right :=
  run_from_zero row26356Orientation.signs 0 box26356_8_gram4_right

private def box26356_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram4_right 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box26356_8_gram24_left : Option (Grid 12) := box26356_8_gram24_leftRows.map Grid.ofRows
private theorem box26356_8_gram24_left_eq : splitChild? row26356Orientation.signs box26356_8_gram4_right 0 0 0 7 (160892363325204) false = box26356_8_gram24_left := by decide +kernel

private def box26356_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram4_right 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box26356_8_gram24_right : Option (Grid 12) := box26356_8_gram24_rightRows.map Grid.ofRows
private theorem box26356_8_gram24_right_eq : splitChild? row26356Orientation.signs box26356_8_gram4_right 0 0 0 7 (160892363325204) true = box26356_8_gram24_right := by decide +kernel

private def box26356_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram24_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_8_gram25_run0 : Option (Grid 12) := box26356_8_gram25_run0Rows.map Grid.ofRows
private theorem box26356_8_gram25_run0_eq : (box26356_8_gram24_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_8_gram25_run0 := by decide +kernel

private theorem box26356_8_gram25_run : box26356_8_gram24_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_8_gram25_run0 :=
  box26356_8_gram25_run0_eq

private def box26356_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram25_run0 0 0 4 7 (-71693881273669) false).map Grid.toRows)
private def box26356_8_gram25_left : Option (Grid 12) := box26356_8_gram25_leftRows.map Grid.ofRows
private theorem box26356_8_gram25_left_eq : splitChild? row26356Orientation.signs box26356_8_gram25_run0 0 0 4 7 (-71693881273669) false = box26356_8_gram25_left := by decide +kernel

private def box26356_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram25_run0 0 0 4 7 (-71693881273669) true).map Grid.toRows)
private def box26356_8_gram25_right : Option (Grid 12) := box26356_8_gram25_rightRows.map Grid.ofRows
private theorem box26356_8_gram25_right_eq : splitChild? row26356Orientation.signs box26356_8_gram25_run0 0 0 4 7 (-71693881273669) true = box26356_8_gram25_right := by decide +kernel

private def box26356_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram25_left.bind (run row26356Orientation.signs 10 0xb781b741b187b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_8_gram26_run0 : Option (Grid 12) := box26356_8_gram26_run0Rows.map Grid.ofRows
private theorem box26356_8_gram26_run0_eq : (box26356_8_gram25_left.bind (run row26356Orientation.signs 10 0xb781b741b187b1957194b574b754915454717140)) = box26356_8_gram26_run0 := by decide +kernel

private theorem box26356_8_gram26_run : box26356_8_gram25_left.bind (run row26356Orientation.signs 10 0xb781b741b187b1957194b574b754915454717140) = box26356_8_gram26_run0 :=
  box26356_8_gram26_run0_eq

def box26356_8_gram26 : Tree 12 := .close 10 0xb781b741b187b1957194b574b754915454717140
private theorem box26356_8_gram26_checked : box26356_8_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram26_run (by decide +kernel)

private def box26356_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram25_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_8_gram27_run0 : Option (Grid 12) := box26356_8_gram27_run0Rows.map Grid.ofRows
private theorem box26356_8_gram27_run0_eq : (box26356_8_gram25_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_8_gram27_run0 := by decide +kernel

private theorem box26356_8_gram27_run : box26356_8_gram25_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_8_gram27_run0 :=
  box26356_8_gram27_run0_eq

def box26356_8_gram27 : Tree 12 := .close 3 0x759454717140
private theorem box26356_8_gram27_checked : box26356_8_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram27_run (by decide +kernel)

def box26356_8_gram25 : Tree 12 := .split 2 0x71307340 4 7 (-71693881273669) box26356_8_gram26 box26356_8_gram27
private theorem box26356_8_gram25_checked : box26356_8_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram25_run box26356_8_gram25_left_eq box26356_8_gram25_right_eq box26356_8_gram26_checked box26356_8_gram27_checked

private def box26356_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram24_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_8_gram28_run0 : Option (Grid 12) := box26356_8_gram28_run0Rows.map Grid.ofRows
private theorem box26356_8_gram28_run0_eq : (box26356_8_gram24_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_8_gram28_run0 := by decide +kernel

private theorem box26356_8_gram28_run : box26356_8_gram24_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_8_gram28_run0 :=
  box26356_8_gram28_run0_eq

private def box26356_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram28_run0 0 0 4 7 (-71693881273669) false).map Grid.toRows)
private def box26356_8_gram28_left : Option (Grid 12) := box26356_8_gram28_leftRows.map Grid.ofRows
private theorem box26356_8_gram28_left_eq : splitChild? row26356Orientation.signs box26356_8_gram28_run0 0 0 4 7 (-71693881273669) false = box26356_8_gram28_left := by decide +kernel

private def box26356_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram28_run0 0 0 4 7 (-71693881273669) true).map Grid.toRows)
private def box26356_8_gram28_right : Option (Grid 12) := box26356_8_gram28_rightRows.map Grid.ofRows
private theorem box26356_8_gram28_right_eq : splitChild? row26356Orientation.signs box26356_8_gram28_run0 0 0 4 7 (-71693881273669) true = box26356_8_gram28_right := by decide +kernel

private def box26356_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram28_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_8_gram29_run0 : Option (Grid 12) := box26356_8_gram29_run0Rows.map Grid.ofRows
private theorem box26356_8_gram29_run0_eq : (box26356_8_gram28_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_8_gram29_run0 := by decide +kernel

private theorem box26356_8_gram29_run : box26356_8_gram28_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_8_gram29_run0 :=
  box26356_8_gram29_run0_eq

private def box26356_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram29_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box26356_8_gram29_left : Option (Grid 12) := box26356_8_gram29_leftRows.map Grid.ofRows
private theorem box26356_8_gram29_left_eq : splitChild? row26356Orientation.signs box26356_8_gram29_run0 0 0 0 7 (184002584813056) false = box26356_8_gram29_left := by decide +kernel

private def box26356_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram29_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box26356_8_gram29_right : Option (Grid 12) := box26356_8_gram29_rightRows.map Grid.ofRows
private theorem box26356_8_gram29_right_eq : splitChild? row26356Orientation.signs box26356_8_gram29_run0 0 0 0 7 (184002584813056) true = box26356_8_gram29_right := by decide +kernel

private def box26356_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram29_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_8_gram30_run0 : Option (Grid 12) := box26356_8_gram30_run0Rows.map Grid.ofRows
private theorem box26356_8_gram30_run0_eq : (box26356_8_gram29_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130)) = box26356_8_gram30_run0 := by decide +kernel

private theorem box26356_8_gram30_run : box26356_8_gram29_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130) = box26356_8_gram30_run0 :=
  box26356_8_gram30_run0_eq

def box26356_8_gram30 : Tree 12 := .close 11 0xb781b74171b8b187b195b574b7549154547171407130
private theorem box26356_8_gram30_checked : box26356_8_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram30_run (by decide +kernel)

private def box26356_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram29_right.bind (run row26356Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box26356_8_gram31_run0 : Option (Grid 12) := box26356_8_gram31_run0Rows.map Grid.ofRows
private theorem box26356_8_gram31_run0_eq : (box26356_8_gram29_right.bind (run row26356Orientation.signs 2 0x71307320)) = box26356_8_gram31_run0 := by decide +kernel

private theorem box26356_8_gram31_run : box26356_8_gram29_right.bind (run row26356Orientation.signs 2 0x71307320) = box26356_8_gram31_run0 :=
  box26356_8_gram31_run0_eq

private def box26356_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram31_run0 0 0 4 7 (-94263702111542) false).map Grid.toRows)
private def box26356_8_gram31_left : Option (Grid 12) := box26356_8_gram31_leftRows.map Grid.ofRows
private theorem box26356_8_gram31_left_eq : splitChild? row26356Orientation.signs box26356_8_gram31_run0 0 0 4 7 (-94263702111542) false = box26356_8_gram31_left := by decide +kernel

private def box26356_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram31_run0 0 0 4 7 (-94263702111542) true).map Grid.toRows)
private def box26356_8_gram31_right : Option (Grid 12) := box26356_8_gram31_rightRows.map Grid.ofRows
private theorem box26356_8_gram31_right_eq : splitChild? row26356Orientation.signs box26356_8_gram31_run0 0 0 4 7 (-94263702111542) true = box26356_8_gram31_right := by decide +kernel

private def box26356_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram31_left.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_8_gram32_run0 : Option (Grid 12) := box26356_8_gram32_run0Rows.map Grid.ofRows
private theorem box26356_8_gram32_run0_eq : (box26356_8_gram31_left.bind (run row26356Orientation.signs 1 0x5497)) = box26356_8_gram32_run0 := by decide +kernel

private theorem box26356_8_gram32_run : box26356_8_gram31_left.bind (run row26356Orientation.signs 1 0x5497) = box26356_8_gram32_run0 :=
  box26356_8_gram32_run0_eq

private def box26356_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram32_run0 0 0 0 7 (195557695556982) false).map Grid.toRows)
private def box26356_8_gram32_left : Option (Grid 12) := box26356_8_gram32_leftRows.map Grid.ofRows
private theorem box26356_8_gram32_left_eq : splitChild? row26356Orientation.signs box26356_8_gram32_run0 0 0 0 7 (195557695556982) false = box26356_8_gram32_left := by decide +kernel

private def box26356_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_8_gram32_run0 0 0 0 7 (195557695556982) true).map Grid.toRows)
private def box26356_8_gram32_right : Option (Grid 12) := box26356_8_gram32_rightRows.map Grid.ofRows
private theorem box26356_8_gram32_right_eq : splitChild? row26356Orientation.signs box26356_8_gram32_run0 0 0 0 7 (195557695556982) true = box26356_8_gram32_right := by decide +kernel

private def box26356_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram32_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_8_gram33_run0 : Option (Grid 12) := box26356_8_gram33_run0Rows.map Grid.ofRows
private theorem box26356_8_gram33_run0_eq : (box26356_8_gram32_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130)) = box26356_8_gram33_run0 := by decide +kernel

private theorem box26356_8_gram33_run : box26356_8_gram32_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130) = box26356_8_gram33_run0 :=
  box26356_8_gram33_run0_eq

def box26356_8_gram33 : Tree 12 := .close 8 0x71b8b195b574b7549154547171407130
private theorem box26356_8_gram33_checked : box26356_8_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box26356_8_gram33_run (by decide +kernel)

private def box26356_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram32_right.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307320))).map Grid.toRows)
private def box26356_8_gram34_run0 : Option (Grid 12) := box26356_8_gram34_run0Rows.map Grid.ofRows
private theorem box26356_8_gram34_run0_eq : (box26356_8_gram32_right.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307320)) = box26356_8_gram34_run0 := by decide +kernel

private theorem box26356_8_gram34_run : box26356_8_gram32_right.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307320) = box26356_8_gram34_run0 :=
  box26356_8_gram34_run0_eq

def box26356_8_gram34 : Tree 12 := .close 12 0xb781b74171b8b187b195b574b75491545471714071307320
private theorem box26356_8_gram34_checked : box26356_8_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram34_run (by decide +kernel)

def box26356_8_gram32 : Tree 12 := .split 1 0x5497 0 7 (195557695556982) box26356_8_gram33 box26356_8_gram34
private theorem box26356_8_gram32_checked : box26356_8_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram32_run box26356_8_gram32_left_eq box26356_8_gram32_right_eq box26356_8_gram33_checked box26356_8_gram34_checked

private def box26356_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_8_gram35_run0 : Option (Grid 12) := box26356_8_gram35_run0Rows.map Grid.ofRows
private theorem box26356_8_gram35_run0_eq : (box26356_8_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140)) = box26356_8_gram35_run0 := by decide +kernel

private theorem box26356_8_gram35_run : box26356_8_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140) = box26356_8_gram35_run0 :=
  box26356_8_gram35_run0_eq

def box26356_8_gram35 : Tree 12 := .close 7 0x71b8b195b574b754915454717140
private theorem box26356_8_gram35_checked : box26356_8_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram35_run (by decide +kernel)

def box26356_8_gram31 : Tree 12 := .split 2 0x71307320 4 7 (-94263702111542) box26356_8_gram32 box26356_8_gram35
private theorem box26356_8_gram31_checked : box26356_8_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram31_run box26356_8_gram31_left_eq box26356_8_gram31_right_eq box26356_8_gram32_checked box26356_8_gram35_checked

def box26356_8_gram29 : Tree 12 := .split 1 0x7340 0 7 (184002584813056) box26356_8_gram30 box26356_8_gram31
private theorem box26356_8_gram29_checked : box26356_8_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box26356_8_gram29_run box26356_8_gram29_left_eq box26356_8_gram29_right_eq box26356_8_gram30_checked box26356_8_gram31_checked

private def box26356_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_8_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497))).map Grid.toRows)
private def box26356_8_gram36_run0 : Option (Grid 12) := box26356_8_gram36_run0Rows.map Grid.ofRows
private theorem box26356_8_gram36_run0_eq : (box26356_8_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497)) = box26356_8_gram36_run0 := by decide +kernel

private theorem box26356_8_gram36_run : box26356_8_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497) = box26356_8_gram36_run0 :=
  box26356_8_gram36_run0_eq

def box26356_8_gram36 : Tree 12 := .close 5 0x75405410507450415497
private theorem box26356_8_gram36_checked : box26356_8_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box26356_8_gram36_run (by decide +kernel)

def box26356_8_gram28 : Tree 12 := .split 1 0x7320 4 7 (-71693881273669) box26356_8_gram29 box26356_8_gram36
private theorem box26356_8_gram28_checked : box26356_8_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram28_run box26356_8_gram28_left_eq box26356_8_gram28_right_eq box26356_8_gram29_checked box26356_8_gram36_checked

def box26356_8_gram24 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box26356_8_gram25 box26356_8_gram28
private theorem box26356_8_gram24_checked : box26356_8_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram24_run box26356_8_gram24_left_eq box26356_8_gram24_right_eq box26356_8_gram25_checked box26356_8_gram28_checked

def box26356_8_gram4 : Tree 12 := .split 0 0x0 4 7 (-116833522949415) box26356_8_gram5 box26356_8_gram24
private theorem box26356_8_gram4_checked : box26356_8_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_8_gram4_run box26356_8_gram4_left_eq box26356_8_gram4_right_eq box26356_8_gram5_checked box26356_8_gram24_checked

def box26356_8_gram0 : Tree 12 := .split 6 0x549350939153904352618531 0 7 (114671920349500) box26356_8_gram1 box26356_8_gram4
private theorem box26356_8_gram0_checked : box26356_8_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_8_start = true :=
  Tree.checkToFrom_split_eq box26356_8_gram0_run box26356_8_gram0_left_eq box26356_8_gram0_right_eq box26356_8_gram1_checked box26356_8_gram4_checked

def box26356_8 : CoherenceTree 12 := .box box26356_8_gram0

theorem box26356_8_checked : box26356_8.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26356_8_gram0)
    box26356_8_start_eq box26356_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
