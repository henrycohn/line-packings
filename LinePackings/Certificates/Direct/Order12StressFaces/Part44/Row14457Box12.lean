module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box14457_12_start : Option (Grid 12) := box14457_12_startRows.map Grid.ofRows
private theorem box14457_12_start_eq : (some (angleStart row14457Pattern row14457Cuts (208221114021707, 208590549928640))) = box14457_12_start := by decide +kernel

private def box14457_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_start.bind (run row14457Orientation.signs 8 0x8490b0974081b041b697b19743817230))).map Grid.toRows)
private def box14457_12_gram0_run0 : Option (Grid 12) := box14457_12_gram0_run0Rows.map Grid.ofRows
private theorem box14457_12_gram0_run0_eq : (box14457_12_start.bind (run row14457Orientation.signs 8 0x8490b0974081b041b697b19743817230)) = box14457_12_gram0_run0 := by decide +kernel

private theorem box14457_12_gram0_run : box14457_12_start.bind (run row14457Orientation.signs 8 0x8490b0974081b041b697b19743817230) = box14457_12_gram0_run0 :=
  box14457_12_gram0_run0_eq

private def box14457_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram0_run0 0 0 4 7 (-107237131334800) false).map Grid.toRows)
private def box14457_12_gram0_left : Option (Grid 12) := box14457_12_gram0_leftRows.map Grid.ofRows
private theorem box14457_12_gram0_left_eq : splitChild? row14457Orientation.signs box14457_12_gram0_run0 0 0 4 7 (-107237131334800) false = box14457_12_gram0_left := by decide +kernel

private def box14457_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram0_run0 0 0 4 7 (-107237131334800) true).map Grid.toRows)
private def box14457_12_gram0_right : Option (Grid 12) := box14457_12_gram0_rightRows.map Grid.ofRows
private theorem box14457_12_gram0_right_eq : splitChild? row14457Orientation.signs box14457_12_gram0_run0 0 0 4 7 (-107237131334800) true = box14457_12_gram0_right := by decide +kernel

private def box14457_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram0_left.bind (run row14457Orientation.signs 1 0x6497))).map Grid.toRows)
private def box14457_12_gram1_run0 : Option (Grid 12) := box14457_12_gram1_run0Rows.map Grid.ofRows
private theorem box14457_12_gram1_run0_eq : (box14457_12_gram0_left.bind (run row14457Orientation.signs 1 0x6497)) = box14457_12_gram1_run0 := by decide +kernel

private theorem box14457_12_gram1_run : box14457_12_gram0_left.bind (run row14457Orientation.signs 1 0x6497) = box14457_12_gram1_run0 :=
  box14457_12_gram1_run0_eq

private def box14457_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram1_run0 0 0 3 4 (85371421264623) false).map Grid.toRows)
private def box14457_12_gram1_left : Option (Grid 12) := box14457_12_gram1_leftRows.map Grid.ofRows
private theorem box14457_12_gram1_left_eq : splitChild? row14457Orientation.signs box14457_12_gram1_run0 0 0 3 4 (85371421264623) false = box14457_12_gram1_left := by decide +kernel

private def box14457_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram1_run0 0 0 3 4 (85371421264623) true).map Grid.toRows)
private def box14457_12_gram1_right : Option (Grid 12) := box14457_12_gram1_rightRows.map Grid.ofRows
private theorem box14457_12_gram1_right_eq : splitChild? row14457Orientation.signs box14457_12_gram1_run0 0 0 3 4 (85371421264623) true = box14457_12_gram1_right := by decide +kernel

private def box14457_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram1_left.bind (run row14457Orientation.signs 24 0x42102130849032606098649381938643914390438043603243814081b097819391439043804343813260649381939143))).map Grid.toRows)
private def box14457_12_gram2_run0 : Option (Grid 12) := box14457_12_gram2_run0Rows.map Grid.ofRows
private theorem box14457_12_gram2_run0_eq : (box14457_12_gram1_left.bind (run row14457Orientation.signs 24 0x42102130849032606098649381938643914390438043603243814081b097819391439043804343813260649381939143)) = box14457_12_gram2_run0 := by decide +kernel

private theorem box14457_12_gram2_run : box14457_12_gram1_left.bind (run row14457Orientation.signs 24 0x42102130849032606098649381938643914390438043603243814081b097819391439043804343813260649381939143) = box14457_12_gram2_run0 :=
  box14457_12_gram2_run0_eq

private def box14457_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram2_run0 0 0 4 7 (-131483207747386) false).map Grid.toRows)
private def box14457_12_gram2_left : Option (Grid 12) := box14457_12_gram2_leftRows.map Grid.ofRows
private theorem box14457_12_gram2_left_eq : splitChild? row14457Orientation.signs box14457_12_gram2_run0 0 0 4 7 (-131483207747386) false = box14457_12_gram2_left := by decide +kernel

private def box14457_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram2_run0 0 0 4 7 (-131483207747386) true).map Grid.toRows)
private def box14457_12_gram2_right : Option (Grid 12) := box14457_12_gram2_rightRows.map Grid.ofRows
private theorem box14457_12_gram2_right_eq : splitChild? row14457Orientation.signs box14457_12_gram2_run0 0 0 4 7 (-131483207747386) true = box14457_12_gram2_right := by decide +kernel

private def box14457_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram2_left.bind (run row14457Orientation.signs 1 0x6497))).map Grid.toRows)
private def box14457_12_gram3_run0 : Option (Grid 12) := box14457_12_gram3_run0Rows.map Grid.ofRows
private theorem box14457_12_gram3_run0_eq : (box14457_12_gram2_left.bind (run row14457Orientation.signs 1 0x6497)) = box14457_12_gram3_run0 := by decide +kernel

private theorem box14457_12_gram3_run : box14457_12_gram2_left.bind (run row14457Orientation.signs 1 0x6497) = box14457_12_gram3_run0 :=
  box14457_12_gram3_run0_eq

private def box14457_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram3_run0 0 0 4 7 (-143606245953679) false).map Grid.toRows)
private def box14457_12_gram3_left : Option (Grid 12) := box14457_12_gram3_leftRows.map Grid.ofRows
private theorem box14457_12_gram3_left_eq : splitChild? row14457Orientation.signs box14457_12_gram3_run0 0 0 4 7 (-143606245953679) false = box14457_12_gram3_left := by decide +kernel

private def box14457_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram3_run0 0 0 4 7 (-143606245953679) true).map Grid.toRows)
private def box14457_12_gram3_right : Option (Grid 12) := box14457_12_gram3_rightRows.map Grid.ofRows
private theorem box14457_12_gram3_right_eq : splitChild? row14457Orientation.signs box14457_12_gram3_run0 0 0 4 7 (-143606245953679) true = box14457_12_gram3_right := by decide +kernel

private def box14457_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram3_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_12_gram4_run0 : Option (Grid 12) := box14457_12_gram4_run0Rows.map Grid.ofRows
private theorem box14457_12_gram4_run0_eq : (box14457_12_gram3_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_12_gram4_run0 := by decide +kernel

private theorem box14457_12_gram4_run : box14457_12_gram3_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_12_gram4_run0 :=
  box14457_12_gram4_run0_eq

def box14457_12_gram4 : Tree 12 := .close 1 0x7043
private theorem box14457_12_gram4_checked : box14457_12_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram4_run (by decide +kernel)

private def box14457_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram3_right.bind (run row14457Orientation.signs 32 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4a084a9b1a8b7a3b7b3a7a896a3b4b3a4b1a4a184a9b1b840a8b7a3b7b3a7a896a3b4b3a4b1a4b041b840a9b7a3b7b3a7b1a7a9b4a3b4a0b4b6a4b3a4ba74b074))).map Grid.toRows)
private def box14457_12_gram5_run0 : Option (Grid 12) := box14457_12_gram5_run0Rows.map Grid.ofRows
private theorem box14457_12_gram5_run0_eq : (box14457_12_gram3_right.bind (run row14457Orientation.signs 32 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4a084a9b1a8b7a3b7b3a7a896a3b4b3a4b1a4a184a9b1b840a8b7a3b7b3a7a896a3b4b3a4b1a4b041b840a9b7a3b7b3a7b1a7a9b4a3b4a0b4b6a4b3a4ba74b074)) = box14457_12_gram5_run0 := by decide +kernel

private def box14457_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram5_run0.bind (run row14457Orientation.signs 12 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4))).map Grid.toRows)
private def box14457_12_gram5_run32 : Option (Grid 12) := box14457_12_gram5_run32Rows.map Grid.ofRows
private theorem box14457_12_gram5_run32_eq : (box14457_12_gram5_run0.bind (run row14457Orientation.signs 12 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4)) = box14457_12_gram5_run32 := by decide +kernel

private theorem box14457_12_gram5_run : box14457_12_gram3_right.bind (run row14457Orientation.signs 44 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4a084a9b1a8b7a3b7b3a7a896a3b4b3a4b1a4a184a9b1b840a8b7a3b7b3a7a896a3b4b3a4b1a4b041b840a9b7a3b7b3a7b1a7a9b4a3b4a0b4b6a4b3a4ba74b074) = box14457_12_gram5_run32 :=
  run_from_eq row14457Orientation.signs 32 12 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4a084a9b1a8b7a3b7b3a7a896a3b4b3a4b1a4a184a9b1b840a8b7a3b7b3a7a896a3b4b3a4b1a4b041b840a9b7a3b7b3a7b1a7a9b4a3b4a0b4b6a4b3a4ba74b074 box14457_12_gram5_run0_eq (box14457_12_gram5_run32_eq)

private def box14457_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram5_run32 0 0 3 4 (73476605579497) false).map Grid.toRows)
private def box14457_12_gram5_left : Option (Grid 12) := box14457_12_gram5_leftRows.map Grid.ofRows
private theorem box14457_12_gram5_left_eq : splitChild? row14457Orientation.signs box14457_12_gram5_run32 0 0 3 4 (73476605579497) false = box14457_12_gram5_left := by decide +kernel

private def box14457_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram5_run32 0 0 3 4 (73476605579497) true).map Grid.toRows)
private def box14457_12_gram5_right : Option (Grid 12) := box14457_12_gram5_rightRows.map Grid.ofRows
private theorem box14457_12_gram5_right_eq : splitChild? row14457Orientation.signs box14457_12_gram5_run32 0 0 3 4 (73476605579497) true = box14457_12_gram5_right := by decide +kernel

private def box14457_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram5_left.bind (run row14457Orientation.signs 32 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b074879381939783974387438643914371439043804370435062603276a143814081b940b84082403240a2304210609842a676a4a89461949584a184a084a874b07464938193409386439143714390438043438184312130))).map Grid.toRows)
private def box14457_12_gram6_run0 : Option (Grid 12) := box14457_12_gram6_run0Rows.map Grid.ofRows
private theorem box14457_12_gram6_run0_eq : (box14457_12_gram5_left.bind (run row14457Orientation.signs 32 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b074879381939783974387438643914371439043804370435062603276a143814081b940b84082403240a2304210609842a676a4a89461949584a184a084a874b07464938193409386439143714390438043438184312130)) = box14457_12_gram6_run0 := by decide +kernel

private def box14457_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram6_run0.bind (run row14457Orientation.signs 32 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b07487938193978397438743864391437143904380437043))).map Grid.toRows)
private def box14457_12_gram6_run32 : Option (Grid 12) := box14457_12_gram6_run32Rows.map Grid.ofRows
private theorem box14457_12_gram6_run32_eq : (box14457_12_gram6_run0.bind (run row14457Orientation.signs 32 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b07487938193978397438743864391437143904380437043)) = box14457_12_gram6_run32 := by decide +kernel

private def box14457_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram6_run32.bind (run row14457Orientation.signs 18 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480))).map Grid.toRows)
private def box14457_12_gram6_run64 : Option (Grid 12) := box14457_12_gram6_run64Rows.map Grid.ofRows
private theorem box14457_12_gram6_run64_eq : (box14457_12_gram6_run32.bind (run row14457Orientation.signs 18 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480)) = box14457_12_gram6_run64 := by decide +kernel

private theorem box14457_12_gram6_run : box14457_12_gram5_left.bind (run row14457Orientation.signs 82 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b074879381939783974387438643914371439043804370435062603276a143814081b940b84082403240a2304210609842a676a4a89461949584a184a084a874b07464938193409386439143714390438043438184312130) = box14457_12_gram6_run64 :=
  run_from_eq row14457Orientation.signs 32 50 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b074879381939783974387438643914371439043804370435062603276a143814081b940b84082403240a2304210609842a676a4a89461949584a184a084a874b07464938193409386439143714390438043438184312130 box14457_12_gram6_run0_eq (run_from_eq row14457Orientation.signs 32 18 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b07487938193978397438743864391437143904380437043 box14457_12_gram6_run32_eq (box14457_12_gram6_run64_eq))

def box14457_12_gram6 : Tree 12 := .close 82 0xa965a9b4a5b4ba9465b3a5926592b962a962a562b632b6a154b0a2b092b0b29095805480b180a260b940b840b340324053b850b86098619792b692a642a6b285b085b1a4a184a084a874b374b074879381939783974387438643914371439043804370435062603276a143814081b940b84082403240a2304210609842a676a4a89461949584a184a084a874b07464938193409386439143714390438043438184312130
private theorem box14457_12_gram6_checked : box14457_12_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram6_run (by decide +kernel)

private def box14457_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram5_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_12_gram7_run0 : Option (Grid 12) := box14457_12_gram7_run0Rows.map Grid.ofRows
private theorem box14457_12_gram7_run0_eq : (box14457_12_gram5_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_12_gram7_run0 := by decide +kernel

private theorem box14457_12_gram7_run : box14457_12_gram5_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_12_gram7_run0 :=
  box14457_12_gram7_run0_eq

def box14457_12_gram7 : Tree 12 := .close 1 0x7043
private theorem box14457_12_gram7_checked : box14457_12_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram7_run (by decide +kernel)

def box14457_12_gram5 : Tree 12 := .split 44 0x3240a23042a6a3b4a08465b3a23053b8b3a7a896a3b4b3a4a084a9b1a8b7a3b7b3a7a896a3b4b3a4b1a4a184a9b1b840a8b7a3b7b3a7a896a3b4b3a4b1a4b041b840a9b7a3b7b3a7b1a7a9b4a3b4a0b4b6a4b3a4ba74b074 3 4 (73476605579497) box14457_12_gram6 box14457_12_gram7
private theorem box14457_12_gram5_checked : box14457_12_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram5_run box14457_12_gram5_left_eq box14457_12_gram5_right_eq box14457_12_gram6_checked box14457_12_gram7_checked

def box14457_12_gram3 : Tree 12 := .split 1 0x6497 4 7 (-143606245953679) box14457_12_gram4 box14457_12_gram5
private theorem box14457_12_gram3_checked : box14457_12_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram3_run box14457_12_gram3_left_eq box14457_12_gram3_right_eq box14457_12_gram4_checked box14457_12_gram5_checked

private def box14457_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840a0b4ba74))).map Grid.toRows)
private def box14457_12_gram8_run0 : Option (Grid 12) := box14457_12_gram8_run0Rows.map Grid.ofRows
private theorem box14457_12_gram8_run0_eq : (box14457_12_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840a0b4ba74)) = box14457_12_gram8_run0 := by decide +kernel

private theorem box14457_12_gram8_run : box14457_12_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840a0b4ba74) = box14457_12_gram8_run0 :=
  box14457_12_gram8_run0_eq

private def box14457_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram8_run0 0 0 4 7 (-119360169541093) false).map Grid.toRows)
private def box14457_12_gram8_left : Option (Grid 12) := box14457_12_gram8_leftRows.map Grid.ofRows
private theorem box14457_12_gram8_left_eq : splitChild? row14457Orientation.signs box14457_12_gram8_run0 0 0 4 7 (-119360169541093) false = box14457_12_gram8_left := by decide +kernel

private def box14457_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram8_run0 0 0 4 7 (-119360169541093) true).map Grid.toRows)
private def box14457_12_gram8_right : Option (Grid 12) := box14457_12_gram8_rightRows.map Grid.ofRows
private theorem box14457_12_gram8_right_eq : splitChild? row14457Orientation.signs box14457_12_gram8_run0 0 0 4 7 (-119360169541093) true = box14457_12_gram8_right := by decide +kernel

private def box14457_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram8_left.bind (run row14457Orientation.signs 7 0xa230a3b4b6a4a084ba74a874b374))).map Grid.toRows)
private def box14457_12_gram9_run0 : Option (Grid 12) := box14457_12_gram9_run0Rows.map Grid.ofRows
private theorem box14457_12_gram9_run0_eq : (box14457_12_gram8_left.bind (run row14457Orientation.signs 7 0xa230a3b4b6a4a084ba74a874b374)) = box14457_12_gram9_run0 := by decide +kernel

private theorem box14457_12_gram9_run : box14457_12_gram8_left.bind (run row14457Orientation.signs 7 0xa230a3b4b6a4a084ba74a874b374) = box14457_12_gram9_run0 :=
  box14457_12_gram9_run0_eq

private def box14457_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram9_run0 0 0 3 4 (73476605579497) false).map Grid.toRows)
private def box14457_12_gram9_left : Option (Grid 12) := box14457_12_gram9_leftRows.map Grid.ofRows
private theorem box14457_12_gram9_left_eq : splitChild? row14457Orientation.signs box14457_12_gram9_run0 0 0 3 4 (73476605579497) false = box14457_12_gram9_left := by decide +kernel

private def box14457_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram9_run0 0 0 3 4 (73476605579497) true).map Grid.toRows)
private def box14457_12_gram9_right : Option (Grid 12) := box14457_12_gram9_rightRows.map Grid.ofRows
private theorem box14457_12_gram9_right_eq : splitChild? row14457Orientation.signs box14457_12_gram9_run0 0 0 3 4 (73476605579497) true = box14457_12_gram9_right := by decide +kernel

private def box14457_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram9_left.bind (run row14457Orientation.signs 32 0x20b9b0a792b6b285a0b470b4b062b63282903290b940609892b692a6b285b6a49031b940b84082403240421042a6b3a4a984a084b0746493409386439143904380438431))).map Grid.toRows)
private def box14457_12_gram10_run0 : Option (Grid 12) := box14457_12_gram10_run0Rows.map Grid.ofRows
private theorem box14457_12_gram10_run0_eq : (box14457_12_gram9_left.bind (run row14457Orientation.signs 32 0x20b9b0a792b6b285a0b470b4b062b63282903290b940609892b692a6b285b6a49031b940b84082403240421042a6b3a4a984a084b0746493409386439143904380438431)) = box14457_12_gram10_run0 := by decide +kernel

private def box14457_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram10_run0.bind (run row14457Orientation.signs 2 0x20b9b0a7))).map Grid.toRows)
private def box14457_12_gram10_run32 : Option (Grid 12) := box14457_12_gram10_run32Rows.map Grid.ofRows
private theorem box14457_12_gram10_run32_eq : (box14457_12_gram10_run0.bind (run row14457Orientation.signs 2 0x20b9b0a7)) = box14457_12_gram10_run32 := by decide +kernel

private theorem box14457_12_gram10_run : box14457_12_gram9_left.bind (run row14457Orientation.signs 34 0x20b9b0a792b6b285a0b470b4b062b63282903290b940609892b692a6b285b6a49031b940b84082403240421042a6b3a4a984a084b0746493409386439143904380438431) = box14457_12_gram10_run32 :=
  run_from_eq row14457Orientation.signs 32 2 0x20b9b0a792b6b285a0b470b4b062b63282903290b940609892b692a6b285b6a49031b940b84082403240421042a6b3a4a984a084b0746493409386439143904380438431 box14457_12_gram10_run0_eq (box14457_12_gram10_run32_eq)

def box14457_12_gram10 : Tree 12 := .close 34 0x20b9b0a792b6b285a0b470b4b062b63282903290b940609892b692a6b285b6a49031b940b84082403240421042a6b3a4a984a084b0746493409386439143904380438431
private theorem box14457_12_gram10_checked : box14457_12_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram10_run (by decide +kernel)

private def box14457_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram9_right.bind (run row14457Orientation.signs 32 0xb940b920b0a792b6b285a0b470b4b062b6328290324092b692a6b285b8a4a9714231b940b8408240324042a6b07440818490a2306098a084b374a3748193914390438043))).map Grid.toRows)
private def box14457_12_gram11_run0 : Option (Grid 12) := box14457_12_gram11_run0Rows.map Grid.ofRows
private theorem box14457_12_gram11_run0_eq : (box14457_12_gram9_right.bind (run row14457Orientation.signs 32 0xb940b920b0a792b6b285a0b470b4b062b6328290324092b692a6b285b8a4a9714231b940b8408240324042a6b07440818490a2306098a084b374a3748193914390438043)) = box14457_12_gram11_run0 := by decide +kernel

private def box14457_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram11_run0.bind (run row14457Orientation.signs 2 0xb940b920))).map Grid.toRows)
private def box14457_12_gram11_run32 : Option (Grid 12) := box14457_12_gram11_run32Rows.map Grid.ofRows
private theorem box14457_12_gram11_run32_eq : (box14457_12_gram11_run0.bind (run row14457Orientation.signs 2 0xb940b920)) = box14457_12_gram11_run32 := by decide +kernel

private theorem box14457_12_gram11_run : box14457_12_gram9_right.bind (run row14457Orientation.signs 34 0xb940b920b0a792b6b285a0b470b4b062b6328290324092b692a6b285b8a4a9714231b940b8408240324042a6b07440818490a2306098a084b374a3748193914390438043) = box14457_12_gram11_run32 :=
  run_from_eq row14457Orientation.signs 32 2 0xb940b920b0a792b6b285a0b470b4b062b6328290324092b692a6b285b8a4a9714231b940b8408240324042a6b07440818490a2306098a084b374a3748193914390438043 box14457_12_gram11_run0_eq (box14457_12_gram11_run32_eq)

def box14457_12_gram11 : Tree 12 := .close 34 0xb940b920b0a792b6b285a0b470b4b062b6328290324092b692a6b285b8a4a9714231b940b8408240324042a6b07440818490a2306098a084b374a3748193914390438043
private theorem box14457_12_gram11_checked : box14457_12_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram11_run (by decide +kernel)

def box14457_12_gram9 : Tree 12 := .split 7 0xa230a3b4b6a4a084ba74a874b374 3 4 (73476605579497) box14457_12_gram10 box14457_12_gram11
private theorem box14457_12_gram9_checked : box14457_12_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram9_run box14457_12_gram9_left_eq box14457_12_gram9_right_eq box14457_12_gram10_checked box14457_12_gram11_checked

private def box14457_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram8_right.bind (run row14457Orientation.signs 32 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285b09292b08290b940b840b62092b6b285b9a4b06260328290a9b792b692a6b285b9a48240a9b742a6b9a4a230a9b7a381b940a0b4b8a4b6a4a184ba74a874b074))).map Grid.toRows)
private def box14457_12_gram12_run0 : Option (Grid 12) := box14457_12_gram12_run0Rows.map Grid.ofRows
private theorem box14457_12_gram12_run0_eq : (box14457_12_gram8_right.bind (run row14457Orientation.signs 32 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285b09292b08290b940b840b62092b6b285b9a4b06260328290a9b792b692a6b285b9a48240a9b742a6b9a4a230a9b7a381b940a0b4b8a4b6a4a184ba74a874b074)) = box14457_12_gram12_run0 := by decide +kernel

private def box14457_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram12_run0.bind (run row14457Orientation.signs 18 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285))).map Grid.toRows)
private def box14457_12_gram12_run32 : Option (Grid 12) := box14457_12_gram12_run32Rows.map Grid.ofRows
private theorem box14457_12_gram12_run32_eq : (box14457_12_gram12_run0.bind (run row14457Orientation.signs 18 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285)) = box14457_12_gram12_run32 := by decide +kernel

private theorem box14457_12_gram12_run : box14457_12_gram8_right.bind (run row14457Orientation.signs 50 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285b09292b08290b940b840b62092b6b285b9a4b06260328290a9b792b692a6b285b9a48240a9b742a6b9a4a230a9b7a381b940a0b4b8a4b6a4a184ba74a874b074) = box14457_12_gram12_run32 :=
  run_from_eq row14457Orientation.signs 32 18 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285b09292b08290b940b840b62092b6b285b9a4b06260328290a9b792b692a6b285b9a48240a9b742a6b9a4a230a9b7a381b940a0b4b8a4b6a4a184ba74a874b074 box14457_12_gram12_run0_eq (box14457_12_gram12_run32_eq)

def box14457_12_gram12 : Tree 12 := .close 50 0xb096b6a460b2b6926092b962b632643292b042b0b390b2904290b940324092b64296b285b09292b08290b940b840b62092b6b285b9a4b06260328290a9b792b692a6b285b9a48240a9b742a6b9a4a230a9b7a381b940a0b4b8a4b6a4a184ba74a874b074
private theorem box14457_12_gram12_checked : box14457_12_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram12_run (by decide +kernel)

def box14457_12_gram8 : Tree 12 := .split 4 0xa8b7b840a0b4ba74 4 7 (-119360169541093) box14457_12_gram9 box14457_12_gram12
private theorem box14457_12_gram8_checked : box14457_12_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram8_run box14457_12_gram8_left_eq box14457_12_gram8_right_eq box14457_12_gram9_checked box14457_12_gram12_checked

def box14457_12_gram2 : Tree 12 := .split 24 0x42102130849032606098649381938643914390438043603243814081b097819391439043804343813260649381939143 4 7 (-131483207747386) box14457_12_gram3 box14457_12_gram8
private theorem box14457_12_gram2_checked : box14457_12_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram2_run box14457_12_gram2_left_eq box14457_12_gram2_right_eq box14457_12_gram3_checked box14457_12_gram8_checked

private theorem box14457_12_gram13_run : box14457_12_gram1_right.bind (run row14457Orientation.signs 0 0x0) = box14457_12_gram1_right :=
  run_from_zero row14457Orientation.signs 0 box14457_12_gram1_right

private def box14457_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram1_right 0 0 4 7 (-124246318678341) false).map Grid.toRows)
private def box14457_12_gram13_left : Option (Grid 12) := box14457_12_gram13_leftRows.map Grid.ofRows
private theorem box14457_12_gram13_left_eq : splitChild? row14457Orientation.signs box14457_12_gram1_right 0 0 4 7 (-124246318678341) false = box14457_12_gram13_left := by decide +kernel

private def box14457_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram1_right 0 0 4 7 (-124246318678341) true).map Grid.toRows)
private def box14457_12_gram13_right : Option (Grid 12) := box14457_12_gram13_rightRows.map Grid.ofRows
private theorem box14457_12_gram13_right_eq : splitChild? row14457Orientation.signs box14457_12_gram1_right 0 0 4 7 (-124246318678341) true = box14457_12_gram13_right := by decide +kernel

private def box14457_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram13_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_12_gram14_run0 : Option (Grid 12) := box14457_12_gram14_run0Rows.map Grid.ofRows
private theorem box14457_12_gram14_run0_eq : (box14457_12_gram13_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_12_gram14_run0 := by decide +kernel

private theorem box14457_12_gram14_run : box14457_12_gram13_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_12_gram14_run0 :=
  box14457_12_gram14_run0_eq

def box14457_12_gram14 : Tree 12 := .close 1 0x7043
private theorem box14457_12_gram14_checked : box14457_12_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram14_run (by decide +kernel)

private def box14457_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram13_right.bind (run row14457Orientation.signs 32 0xa0b4a374b07440818490326080436032408143108193914340818490431081939143804340818490431081939143804340818490326043108043408184904310b6a46094ba74804340814310))).map Grid.toRows)
private def box14457_12_gram15_run0 : Option (Grid 12) := box14457_12_gram15_run0Rows.map Grid.ofRows
private theorem box14457_12_gram15_run0_eq : (box14457_12_gram13_right.bind (run row14457Orientation.signs 32 0xa0b4a374b07440818490326080436032408143108193914340818490431081939143804340818490431081939143804340818490326043108043408184904310b6a46094ba74804340814310)) = box14457_12_gram15_run0 := by decide +kernel

private def box14457_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram15_run0.bind (run row14457Orientation.signs 6 0xa0b4a374b074408184903260))).map Grid.toRows)
private def box14457_12_gram15_run32 : Option (Grid 12) := box14457_12_gram15_run32Rows.map Grid.ofRows
private theorem box14457_12_gram15_run32_eq : (box14457_12_gram15_run0.bind (run row14457Orientation.signs 6 0xa0b4a374b074408184903260)) = box14457_12_gram15_run32 := by decide +kernel

private theorem box14457_12_gram15_run : box14457_12_gram13_right.bind (run row14457Orientation.signs 38 0xa0b4a374b07440818490326080436032408143108193914340818490431081939143804340818490431081939143804340818490326043108043408184904310b6a46094ba74804340814310) = box14457_12_gram15_run32 :=
  run_from_eq row14457Orientation.signs 32 6 0xa0b4a374b07440818490326080436032408143108193914340818490431081939143804340818490431081939143804340818490326043108043408184904310b6a46094ba74804340814310 box14457_12_gram15_run0_eq (box14457_12_gram15_run32_eq)

private def box14457_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram15_run32 0 0 3 4 (98077603513014) false).map Grid.toRows)
private def box14457_12_gram15_left : Option (Grid 12) := box14457_12_gram15_leftRows.map Grid.ofRows
private theorem box14457_12_gram15_left_eq : splitChild? row14457Orientation.signs box14457_12_gram15_run32 0 0 3 4 (98077603513014) false = box14457_12_gram15_left := by decide +kernel

private def box14457_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram15_run32 0 0 3 4 (98077603513014) true).map Grid.toRows)
private def box14457_12_gram15_right : Option (Grid 12) := box14457_12_gram15_rightRows.map Grid.ofRows
private theorem box14457_12_gram15_right_eq : splitChild? row14457Orientation.signs box14457_12_gram15_run32 0 0 3 4 (98077603513014) true = box14457_12_gram15_right := by decide +kernel

private def box14457_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram15_left.bind (run row14457Orientation.signs 32 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a642a6b285a9714231b940b84082403240a230213042a6a0b4b074b0439043408142313240a230421042a6a0b4b374a374b07484938193914380434031a2302130))).map Grid.toRows)
private def box14457_12_gram16_run0 : Option (Grid 12) := box14457_12_gram16_run0Rows.map Grid.ofRows
private theorem box14457_12_gram16_run0_eq : (box14457_12_gram15_left.bind (run row14457Orientation.signs 32 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a642a6b285a9714231b940b84082403240a230213042a6a0b4b074b0439043408142313240a230421042a6a0b4b374a374b07484938193914380434031a2302130)) = box14457_12_gram16_run0 := by decide +kernel

private def box14457_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram16_run0.bind (run row14457Orientation.signs 32 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a6))).map Grid.toRows)
private def box14457_12_gram16_run32 : Option (Grid 12) := box14457_12_gram16_run32Rows.map Grid.ofRows
private theorem box14457_12_gram16_run32_eq : (box14457_12_gram16_run0.bind (run row14457Orientation.signs 32 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a6)) = box14457_12_gram16_run32 := by decide +kernel

private theorem box14457_12_gram16_run : box14457_12_gram15_left.bind (run row14457Orientation.signs 64 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a642a6b285a9714231b940b84082403240a230213042a6a0b4b074b0439043408142313240a230421042a6a0b4b374a374b07484938193914380434031a2302130) = box14457_12_gram16_run32 :=
  run_from_eq row14457Orientation.signs 32 32 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a642a6b285a9714231b940b84082403240a230213042a6a0b4b074b0439043408142313240a230421042a6a0b4b374a374b07484938193914380434031a2302130 box14457_12_gram16_run0_eq (box14457_12_gram16_run32_eq)

def box14457_12_gram16 : Tree 12 := .close 64 0x429092b64296b285b6a4b63264324231b940b84092408240324021304296b285b092423192b0b94082403240213092b6b285b092423182403240213092b692a642a6b285a9714231b940b84082403240a230213042a6a0b4b074b0439043408142313240a230421042a6a0b4b374a374b07484938193914380434031a2302130
private theorem box14457_12_gram16_checked : box14457_12_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram16_run (by decide +kernel)

private def box14457_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram15_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_12_gram17_run0 : Option (Grid 12) := box14457_12_gram17_run0Rows.map Grid.ofRows
private theorem box14457_12_gram17_run0_eq : (box14457_12_gram15_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_12_gram17_run0 := by decide +kernel

private theorem box14457_12_gram17_run : box14457_12_gram15_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_12_gram17_run0 :=
  box14457_12_gram17_run0_eq

def box14457_12_gram17 : Tree 12 := .close 1 0x7043
private theorem box14457_12_gram17_checked : box14457_12_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram17_run (by decide +kernel)

def box14457_12_gram15 : Tree 12 := .split 38 0xa0b4a374b07440818490326080436032408143108193914340818490431081939143804340818490431081939143804340818490326043108043408184904310b6a46094ba74804340814310 3 4 (98077603513014) box14457_12_gram16 box14457_12_gram17
private theorem box14457_12_gram15_checked : box14457_12_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram15_run box14457_12_gram15_left_eq box14457_12_gram15_right_eq box14457_12_gram16_checked box14457_12_gram17_checked

def box14457_12_gram13 : Tree 12 := .split 0 0x0 4 7 (-124246318678341) box14457_12_gram14 box14457_12_gram15
private theorem box14457_12_gram13_checked : box14457_12_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram13_run box14457_12_gram13_left_eq box14457_12_gram13_right_eq box14457_12_gram14_checked box14457_12_gram15_checked

def box14457_12_gram1 : Tree 12 := .split 1 0x6497 3 4 (85371421264623) box14457_12_gram2 box14457_12_gram13
private theorem box14457_12_gram1_checked : box14457_12_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram1_run box14457_12_gram1_left_eq box14457_12_gram1_right_eq box14457_12_gram2_checked box14457_12_gram13_checked

private def box14457_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram0_right.bind (run row14457Orientation.signs 3 0xa8b7ba74b840))).map Grid.toRows)
private def box14457_12_gram18_run0 : Option (Grid 12) := box14457_12_gram18_run0Rows.map Grid.ofRows
private theorem box14457_12_gram18_run0_eq : (box14457_12_gram0_right.bind (run row14457Orientation.signs 3 0xa8b7ba74b840)) = box14457_12_gram18_run0 := by decide +kernel

private theorem box14457_12_gram18_run : box14457_12_gram0_right.bind (run row14457Orientation.signs 3 0xa8b7ba74b840) = box14457_12_gram18_run0 :=
  box14457_12_gram18_run0_eq

private def box14457_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram18_run0 0 0 3 4 (85371421264623) false).map Grid.toRows)
private def box14457_12_gram18_left : Option (Grid 12) := box14457_12_gram18_leftRows.map Grid.ofRows
private theorem box14457_12_gram18_left_eq : splitChild? row14457Orientation.signs box14457_12_gram18_run0 0 0 3 4 (85371421264623) false = box14457_12_gram18_left := by decide +kernel

private def box14457_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram18_run0 0 0 3 4 (85371421264623) true).map Grid.toRows)
private def box14457_12_gram18_right : Option (Grid 12) := box14457_12_gram18_rightRows.map Grid.ofRows
private theorem box14457_12_gram18_right_eq : splitChild? row14457Orientation.signs box14457_12_gram18_run0 0 0 3 4 (85371421264623) true = box14457_12_gram18_right := by decide +kernel

private def box14457_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram18_left.bind (run row14457Orientation.signs 14 0x21304081a87132606094ba74a174a074649381937483914390438043))).map Grid.toRows)
private def box14457_12_gram19_run0 : Option (Grid 12) := box14457_12_gram19_run0Rows.map Grid.ofRows
private theorem box14457_12_gram19_run0_eq : (box14457_12_gram18_left.bind (run row14457Orientation.signs 14 0x21304081a87132606094ba74a174a074649381937483914390438043)) = box14457_12_gram19_run0 := by decide +kernel

private theorem box14457_12_gram19_run : box14457_12_gram18_left.bind (run row14457Orientation.signs 14 0x21304081a87132606094ba74a174a074649381937483914390438043) = box14457_12_gram19_run0 :=
  box14457_12_gram19_run0_eq

private def box14457_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram19_run0 0 0 3 4 (73476605579497) false).map Grid.toRows)
private def box14457_12_gram19_left : Option (Grid 12) := box14457_12_gram19_leftRows.map Grid.ofRows
private theorem box14457_12_gram19_left_eq : splitChild? row14457Orientation.signs box14457_12_gram19_run0 0 0 3 4 (73476605579497) false = box14457_12_gram19_left := by decide +kernel

private def box14457_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram19_run0 0 0 3 4 (73476605579497) true).map Grid.toRows)
private def box14457_12_gram19_right : Option (Grid 12) := box14457_12_gram19_rightRows.map Grid.ofRows
private theorem box14457_12_gram19_right_eq : splitChild? row14457Orientation.signs box14457_12_gram19_run0 0 0 3 4 (73476605579497) true = box14457_12_gram19_right := by decide +kernel

private def box14457_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram19_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_12_gram20_run0 : Option (Grid 12) := box14457_12_gram20_run0Rows.map Grid.ofRows
private theorem box14457_12_gram20_run0_eq : (box14457_12_gram19_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_12_gram20_run0 := by decide +kernel

private theorem box14457_12_gram20_run : box14457_12_gram19_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_12_gram20_run0 :=
  box14457_12_gram20_run0_eq

def box14457_12_gram20 : Tree 12 := .close 1 0x7043
private theorem box14457_12_gram20_checked : box14457_12_gram20.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram20_run (by decide +kernel)

private def box14457_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram19_right.bind (run row14457Orientation.signs 25 0x423132402130423132404231324021304231324042312130324042b08490b840a9b7b0744081649381939143904380434210))).map Grid.toRows)
private def box14457_12_gram21_run0 : Option (Grid 12) := box14457_12_gram21_run0Rows.map Grid.ofRows
private theorem box14457_12_gram21_run0_eq : (box14457_12_gram19_right.bind (run row14457Orientation.signs 25 0x423132402130423132404231324021304231324042312130324042b08490b840a9b7b0744081649381939143904380434210)) = box14457_12_gram21_run0 := by decide +kernel

private theorem box14457_12_gram21_run : box14457_12_gram19_right.bind (run row14457Orientation.signs 25 0x423132402130423132404231324021304231324042312130324042b08490b840a9b7b0744081649381939143904380434210) = box14457_12_gram21_run0 :=
  box14457_12_gram21_run0_eq

private def box14457_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram21_run0 0 0 4 7 (-97768335682699) false).map Grid.toRows)
private def box14457_12_gram21_left : Option (Grid 12) := box14457_12_gram21_leftRows.map Grid.ofRows
private theorem box14457_12_gram21_left_eq : splitChild? row14457Orientation.signs box14457_12_gram21_run0 0 0 4 7 (-97768335682699) false = box14457_12_gram21_left := by decide +kernel

private def box14457_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram21_run0 0 0 4 7 (-97768335682699) true).map Grid.toRows)
private def box14457_12_gram21_right : Option (Grid 12) := box14457_12_gram21_rightRows.map Grid.ofRows
private theorem box14457_12_gram21_right_eq : splitChild? row14457Orientation.signs box14457_12_gram21_run0 0 0 4 7 (-97768335682699) true = box14457_12_gram21_right := by decide +kernel

private def box14457_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram21_left.bind (run row14457Orientation.signs 32 0x407370427032724172904290724032402140213072b992a642a6a296b285423192b0b8403240a2302130b285b9a4b8a4a394a084ba74a974a874b0744231824032402130))).map Grid.toRows)
private def box14457_12_gram22_run0 : Option (Grid 12) := box14457_12_gram22_run0Rows.map Grid.ofRows
private theorem box14457_12_gram22_run0_eq : (box14457_12_gram21_left.bind (run row14457Orientation.signs 32 0x407370427032724172904290724032402140213072b992a642a6a296b285423192b0b8403240a2302130b285b9a4b8a4a394a084ba74a974a874b0744231824032402130)) = box14457_12_gram22_run0 := by decide +kernel

private def box14457_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram22_run0.bind (run row14457Orientation.signs 2 0x40737042))).map Grid.toRows)
private def box14457_12_gram22_run32 : Option (Grid 12) := box14457_12_gram22_run32Rows.map Grid.ofRows
private theorem box14457_12_gram22_run32_eq : (box14457_12_gram22_run0.bind (run row14457Orientation.signs 2 0x40737042)) = box14457_12_gram22_run32 := by decide +kernel

private theorem box14457_12_gram22_run : box14457_12_gram21_left.bind (run row14457Orientation.signs 34 0x407370427032724172904290724032402140213072b992a642a6a296b285423192b0b8403240a2302130b285b9a4b8a4a394a084ba74a974a874b0744231824032402130) = box14457_12_gram22_run32 :=
  run_from_eq row14457Orientation.signs 32 2 0x407370427032724172904290724032402140213072b992a642a6a296b285423192b0b8403240a2302130b285b9a4b8a4a394a084ba74a974a874b0744231824032402130 box14457_12_gram22_run0_eq (box14457_12_gram22_run32_eq)

def box14457_12_gram22 : Tree 12 := .close 34 0x407370427032724172904290724032402140213072b992a642a6a296b285423192b0b8403240a2302130b285b9a4b8a4a394a084ba74a974a874b0744231824032402130
private theorem box14457_12_gram22_checked : box14457_12_gram22.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram22_run (by decide +kernel)

private def box14457_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram21_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_12_gram23_run0 : Option (Grid 12) := box14457_12_gram23_run0Rows.map Grid.ofRows
private theorem box14457_12_gram23_run0_eq : (box14457_12_gram21_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_12_gram23_run0 := by decide +kernel

private theorem box14457_12_gram23_run : box14457_12_gram21_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_12_gram23_run0 :=
  box14457_12_gram23_run0_eq

def box14457_12_gram23 : Tree 12 := .close 1 0x7043
private theorem box14457_12_gram23_checked : box14457_12_gram23.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram23_run (by decide +kernel)

def box14457_12_gram21 : Tree 12 := .split 25 0x423132402130423132404231324021304231324042312130324042b08490b840a9b7b0744081649381939143904380434210 4 7 (-97768335682699) box14457_12_gram22 box14457_12_gram23
private theorem box14457_12_gram21_checked : box14457_12_gram21.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram21_run box14457_12_gram21_left_eq box14457_12_gram21_right_eq box14457_12_gram22_checked box14457_12_gram23_checked

def box14457_12_gram19 : Tree 12 := .split 14 0x21304081a87132606094ba74a174a074649381937483914390438043 3 4 (73476605579497) box14457_12_gram20 box14457_12_gram21
private theorem box14457_12_gram19_checked : box14457_12_gram19.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram19_run box14457_12_gram19_left_eq box14457_12_gram19_right_eq box14457_12_gram20_checked box14457_12_gram21_checked

private def box14457_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram18_right.bind (run row14457Orientation.signs 19 0x8043408184904310819391438043408184904310819391438043403143104031431040314310))).map Grid.toRows)
private def box14457_12_gram24_run0 : Option (Grid 12) := box14457_12_gram24_run0Rows.map Grid.ofRows
private theorem box14457_12_gram24_run0_eq : (box14457_12_gram18_right.bind (run row14457Orientation.signs 19 0x8043408184904310819391438043408184904310819391438043403143104031431040314310)) = box14457_12_gram24_run0 := by decide +kernel

private theorem box14457_12_gram24_run : box14457_12_gram18_right.bind (run row14457Orientation.signs 19 0x8043408184904310819391438043408184904310819391438043403143104031431040314310) = box14457_12_gram24_run0 :=
  box14457_12_gram24_run0_eq

private def box14457_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram24_run0 0 0 4 7 (-81285697001776) false).map Grid.toRows)
private def box14457_12_gram24_left : Option (Grid 12) := box14457_12_gram24_leftRows.map Grid.ofRows
private theorem box14457_12_gram24_left_eq : splitChild? row14457Orientation.signs box14457_12_gram24_run0 0 0 4 7 (-81285697001776) false = box14457_12_gram24_left := by decide +kernel

private def box14457_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram24_run0 0 0 4 7 (-81285697001776) true).map Grid.toRows)
private def box14457_12_gram24_right : Option (Grid 12) := box14457_12_gram24_rightRows.map Grid.ofRows
private theorem box14457_12_gram24_right_eq : splitChild? row14457Orientation.signs box14457_12_gram24_run0 0 0 4 7 (-81285697001776) true = box14457_12_gram24_right := by decide +kernel

private theorem box14457_12_gram25_run : box14457_12_gram24_left.bind (run row14457Orientation.signs 0 0x0) = box14457_12_gram24_left :=
  run_from_zero row14457Orientation.signs 0 box14457_12_gram24_left

private def box14457_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram24_left 0 0 4 7 (-94261414168288) false).map Grid.toRows)
private def box14457_12_gram25_left : Option (Grid 12) := box14457_12_gram25_leftRows.map Grid.ofRows
private theorem box14457_12_gram25_left_eq : splitChild? row14457Orientation.signs box14457_12_gram24_left 0 0 4 7 (-94261414168288) false = box14457_12_gram25_left := by decide +kernel

private def box14457_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram24_left 0 0 4 7 (-94261414168288) true).map Grid.toRows)
private def box14457_12_gram25_right : Option (Grid 12) := box14457_12_gram25_rightRows.map Grid.ofRows
private theorem box14457_12_gram25_right_eq : splitChild? row14457Orientation.signs box14457_12_gram24_left 0 0 4 7 (-94261414168288) true = box14457_12_gram25_right := by decide +kernel

private def box14457_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram25_left.bind (run row14457Orientation.signs 32 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a230213043104210a1b4b9a4a394a094a974b174b0748193914380434081a87142b08490326021304310a9b7b1a7ba74b074a074819391438043604360324081849032604310))).map Grid.toRows)
private def box14457_12_gram26_run0 : Option (Grid 12) := box14457_12_gram26_run0Rows.map Grid.ofRows
private theorem box14457_12_gram26_run0_eq : (box14457_12_gram25_left.bind (run row14457Orientation.signs 32 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a230213043104210a1b4b9a4a394a094a974b174b0748193914380434081a87142b08490326021304310a9b7b1a7ba74b074a074819391438043604360324081849032604310)) = box14457_12_gram26_run0 := by decide +kernel

private def box14457_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram26_run0.bind (run row14457Orientation.signs 32 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a23021304310))).map Grid.toRows)
private def box14457_12_gram26_run32 : Option (Grid 12) := box14457_12_gram26_run32Rows.map Grid.ofRows
private theorem box14457_12_gram26_run32_eq : (box14457_12_gram26_run0.bind (run row14457Orientation.signs 32 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a23021304310)) = box14457_12_gram26_run32 := by decide +kernel

private def box14457_12_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram26_run32.bind (run row14457Orientation.signs 32 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394))).map Grid.toRows)
private def box14457_12_gram26_run64 : Option (Grid 12) := box14457_12_gram26_run64Rows.map Grid.ofRows
private theorem box14457_12_gram26_run64_eq : (box14457_12_gram26_run32.bind (run row14457Orientation.signs 32 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394)) = box14457_12_gram26_run64 := by decide +kernel

private def box14457_12_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram26_run64.bind (run row14457Orientation.signs 27 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a094))).map Grid.toRows)
private def box14457_12_gram26_run96 : Option (Grid 12) := box14457_12_gram26_run96Rows.map Grid.ofRows
private theorem box14457_12_gram26_run96_eq : (box14457_12_gram26_run64.bind (run row14457Orientation.signs 27 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a094)) = box14457_12_gram26_run96 := by decide +kernel

private theorem box14457_12_gram26_run : box14457_12_gram25_left.bind (run row14457Orientation.signs 123 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a230213043104210a1b4b9a4a394a094a974b174b0748193914380434081a87142b08490326021304310a9b7b1a7ba74b074a074819391438043604360324081849032604310) = box14457_12_gram26_run96 :=
  run_from_eq row14457Orientation.signs 32 91 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a230213043104210a1b4b9a4a394a094a974b174b0748193914380434081a87142b08490326021304310a9b7b1a7ba74b074a074819391438043604360324081849032604310 box14457_12_gram26_run0_eq (run_from_eq row14457Orientation.signs 32 59 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a23021304310 box14457_12_gram26_run32_eq (run_from_eq row14457Orientation.signs 32 27 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394 box14457_12_gram26_run64_eq (box14457_12_gram26_run96_eq)))

private def box14457_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram26_run96 0 0 3 4 (98077314367794) false).map Grid.toRows)
private def box14457_12_gram26_left : Option (Grid 12) := box14457_12_gram26_leftRows.map Grid.ofRows
private theorem box14457_12_gram26_left_eq : splitChild? row14457Orientation.signs box14457_12_gram26_run96 0 0 3 4 (98077314367794) false = box14457_12_gram26_left := by decide +kernel

private def box14457_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_12_gram26_run96 0 0 3 4 (98077314367794) true).map Grid.toRows)
private def box14457_12_gram26_right : Option (Grid 12) := box14457_12_gram26_rightRows.map Grid.ofRows
private theorem box14457_12_gram26_right_eq : splitChild? row14457Orientation.signs box14457_12_gram26_run96 0 0 3 4 (98077314367794) true = box14457_12_gram26_right := by decide +kernel

private def box14457_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram26_left.bind (run row14457Orientation.signs 32 0x312021a8329892a6a29682b5a294423192b042b0b2908290b840213092a6b285b07440818290b84082403240a230a394a084a874b074849381939143904380434031))).map Grid.toRows)
private def box14457_12_gram27_run0 : Option (Grid 12) := box14457_12_gram27_run0Rows.map Grid.ofRows
private theorem box14457_12_gram27_run0_eq : (box14457_12_gram26_left.bind (run row14457Orientation.signs 32 0x312021a8329892a6a29682b5a294423192b042b0b2908290b840213092a6b285b07440818290b84082403240a230a394a084a874b074849381939143904380434031)) = box14457_12_gram27_run0 := by decide +kernel

private def box14457_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram27_run0.bind (run row14457Orientation.signs 1 0x3120))).map Grid.toRows)
private def box14457_12_gram27_run32 : Option (Grid 12) := box14457_12_gram27_run32Rows.map Grid.ofRows
private theorem box14457_12_gram27_run32_eq : (box14457_12_gram27_run0.bind (run row14457Orientation.signs 1 0x3120)) = box14457_12_gram27_run32 := by decide +kernel

private theorem box14457_12_gram27_run : box14457_12_gram26_left.bind (run row14457Orientation.signs 33 0x312021a8329892a6a29682b5a294423192b042b0b2908290b840213092a6b285b07440818290b84082403240a230a394a084a874b074849381939143904380434031) = box14457_12_gram27_run32 :=
  run_from_eq row14457Orientation.signs 32 1 0x312021a8329892a6a29682b5a294423192b042b0b2908290b840213092a6b285b07440818290b84082403240a230a394a084a874b074849381939143904380434031 box14457_12_gram27_run0_eq (box14457_12_gram27_run32_eq)

def box14457_12_gram27 : Tree 12 := .close 33 0x312021a8329892a6a29682b5a294423192b042b0b2908290b840213092a6b285b07440818290b84082403240a230a394a084a874b074849381939143904380434031
private theorem box14457_12_gram27_checked : box14457_12_gram27.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box14457_12_gram27_run (by decide +kernel)

private def box14457_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram26_right.bind (run row14457Orientation.signs 31 0x4092904292314231403142b0b29021304310321021b992a6b285b8a4a294a874b07442b38493a8439143b0439043b34142314031b8408240324021304310))).map Grid.toRows)
private def box14457_12_gram28_run0 : Option (Grid 12) := box14457_12_gram28_run0Rows.map Grid.ofRows
private theorem box14457_12_gram28_run0_eq : (box14457_12_gram26_right.bind (run row14457Orientation.signs 31 0x4092904292314231403142b0b29021304310321021b992a6b285b8a4a294a874b07442b38493a8439143b0439043b34142314031b8408240324021304310)) = box14457_12_gram28_run0 := by decide +kernel

private theorem box14457_12_gram28_run : box14457_12_gram26_right.bind (run row14457Orientation.signs 31 0x4092904292314231403142b0b29021304310321021b992a6b285b8a4a294a874b07442b38493a8439143b0439043b34142314031b8408240324021304310) = box14457_12_gram28_run0 :=
  box14457_12_gram28_run0_eq

def box14457_12_gram28 : Tree 12 := .close 31 0x4092904292314231403142b0b29021304310321021b992a6b285b8a4a294a874b07442b38493a8439143b0439043b34142314031b8408240324021304310
private theorem box14457_12_gram28_checked : box14457_12_gram28.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram28_run (by decide +kernel)

def box14457_12_gram26 : Tree 12 := .split 123 0x92a642964081423184903240a2302130431092a64296a094b0748193914380434081423184903240a2302130431092a64296a394a0948193914380434081423184903240a2302130431092a6a394a094408142318490324081939143804342313240a23021304310408142318490324021304296a394a094819391438043408142318490324021304310421092a64296408184903240a2302130421092a6a394a094819391438043408142b084903240a230213043104210a1b4b9a4a394a094a974b174b0748193914380434081a87142b08490326021304310a9b7b1a7ba74b074a074819391438043604360324081849032604310 3 4 (98077314367794) box14457_12_gram27 box14457_12_gram28
private theorem box14457_12_gram26_checked : box14457_12_gram26.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram26_run box14457_12_gram26_left_eq box14457_12_gram26_right_eq box14457_12_gram27_checked box14457_12_gram28_checked

private def box14457_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram25_right.bind (run row14457Orientation.signs 32 0x312021b9329892a682b5b285a2949143423142b0b2908290b840213043103210219792a64081b0418490a2307230421072b9b9a4a394a094a974b174b07481938043408121304310a9b7b1a77094ba749174a074819391433260))).map Grid.toRows)
private def box14457_12_gram29_run0 : Option (Grid 12) := box14457_12_gram29_run0Rows.map Grid.ofRows
private theorem box14457_12_gram29_run0_eq : (box14457_12_gram25_right.bind (run row14457Orientation.signs 32 0x312021b9329892a682b5b285a2949143423142b0b2908290b840213043103210219792a64081b0418490a2307230421072b9b9a4a394a094a974b174b07481938043408121304310a9b7b1a77094ba749174a074819391433260)) = box14457_12_gram29_run0 := by decide +kernel

private def box14457_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram29_run0.bind (run row14457Orientation.signs 13 0x312021b9329892a682b5b285a2949143423142b0b2908290b840))).map Grid.toRows)
private def box14457_12_gram29_run32 : Option (Grid 12) := box14457_12_gram29_run32Rows.map Grid.ofRows
private theorem box14457_12_gram29_run32_eq : (box14457_12_gram29_run0.bind (run row14457Orientation.signs 13 0x312021b9329892a682b5b285a2949143423142b0b2908290b840)) = box14457_12_gram29_run32 := by decide +kernel

private theorem box14457_12_gram29_run : box14457_12_gram25_right.bind (run row14457Orientation.signs 45 0x312021b9329892a682b5b285a2949143423142b0b2908290b840213043103210219792a64081b0418490a2307230421072b9b9a4a394a094a974b174b07481938043408121304310a9b7b1a77094ba749174a074819391433260) = box14457_12_gram29_run32 :=
  run_from_eq row14457Orientation.signs 32 13 0x312021b9329892a682b5b285a2949143423142b0b2908290b840213043103210219792a64081b0418490a2307230421072b9b9a4a394a094a974b174b07481938043408121304310a9b7b1a77094ba749174a074819391433260 box14457_12_gram29_run0_eq (box14457_12_gram29_run32_eq)

def box14457_12_gram29 : Tree 12 := .close 45 0x312021b9329892a682b5b285a2949143423142b0b2908290b840213043103210219792a64081b0418490a2307230421072b9b9a4a394a094a974b174b07481938043408121304310a9b7b1a77094ba749174a074819391433260
private theorem box14457_12_gram29_checked : box14457_12_gram29.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram29_run (by decide +kernel)

def box14457_12_gram25 : Tree 12 := .split 0 0x0 4 7 (-94261414168288) box14457_12_gram26 box14457_12_gram29
private theorem box14457_12_gram25_checked : box14457_12_gram25.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box14457_12_gram25_run box14457_12_gram25_left_eq box14457_12_gram25_right_eq box14457_12_gram26_checked box14457_12_gram29_checked

private def box14457_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_12_gram24_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310))).map Grid.toRows)
private def box14457_12_gram30_run0 : Option (Grid 12) := box14457_12_gram30_run0Rows.map Grid.ofRows
private theorem box14457_12_gram30_run0_eq : (box14457_12_gram24_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310)) = box14457_12_gram30_run0 := by decide +kernel

private theorem box14457_12_gram30_run : box14457_12_gram24_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310) = box14457_12_gram30_run0 :=
  box14457_12_gram30_run0_eq

def box14457_12_gram30 : Tree 12 := .close 6 0x837474838743874184904310
private theorem box14457_12_gram30_checked : box14457_12_gram30.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box14457_12_gram30_run (by decide +kernel)

def box14457_12_gram24 : Tree 12 := .split 19 0x8043408184904310819391438043408184904310819391438043403143104031431040314310 4 7 (-81285697001776) box14457_12_gram25 box14457_12_gram30
private theorem box14457_12_gram24_checked : box14457_12_gram24.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram24_run box14457_12_gram24_left_eq box14457_12_gram24_right_eq box14457_12_gram25_checked box14457_12_gram30_checked

def box14457_12_gram18 : Tree 12 := .split 3 0xa8b7ba74b840 3 4 (85371421264623) box14457_12_gram19 box14457_12_gram24
private theorem box14457_12_gram18_checked : box14457_12_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_12_gram18_run box14457_12_gram18_left_eq box14457_12_gram18_right_eq box14457_12_gram19_checked box14457_12_gram24_checked

def box14457_12_gram0 : Tree 12 := .split 8 0x8490b0974081b041b697b19743817230 4 7 (-107237131334800) box14457_12_gram1 box14457_12_gram18
private theorem box14457_12_gram0_checked : box14457_12_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_12_start = true :=
  Tree.checkToFrom_split_eq box14457_12_gram0_run box14457_12_gram0_left_eq box14457_12_gram0_right_eq box14457_12_gram1_checked box14457_12_gram18_checked

def box14457_12 : CoherenceTree 12 := .box box14457_12_gram0

theorem box14457_12_checked : box14457_12.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box14457_12_gram0)
    box14457_12_start_eq box14457_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
