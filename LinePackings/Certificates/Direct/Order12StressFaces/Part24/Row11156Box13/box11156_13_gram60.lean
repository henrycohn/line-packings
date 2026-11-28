module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

/-! # Gram checks for row 11156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram22_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_13_gram60_run0 : Option (Grid 12) := box11156_13_gram60_run0Rows.map Grid.ofRows
private theorem box11156_13_gram60_run0_eq : (box11156_13_gram22_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_13_gram60_run0 := by decide +kernel

private theorem box11156_13_gram60_run : box11156_13_gram22_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_13_gram60_run0 :=
  box11156_13_gram60_run0_eq

private def box11156_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram60_run0 0 0 3 6 (91250198188915) false).map Grid.toRows)
private def box11156_13_gram60_left : Option (Grid 12) := box11156_13_gram60_leftRows.map Grid.ofRows
private theorem box11156_13_gram60_left_eq : splitChild? row11156Orientation.signs box11156_13_gram60_run0 0 0 3 6 (91250198188915) false = box11156_13_gram60_left := by decide +kernel

private def box11156_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram60_run0 0 0 3 6 (91250198188915) true).map Grid.toRows)
private def box11156_13_gram60_right : Option (Grid 12) := box11156_13_gram60_rightRows.map Grid.ofRows
private theorem box11156_13_gram60_right_eq : splitChild? row11156Orientation.signs box11156_13_gram60_run0 0 0 3 6 (91250198188915) true = box11156_13_gram60_right := by decide +kernel

private def box11156_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram60_left.bind (run row11156Orientation.signs 6 0xb4a592645463726342636031))).map Grid.toRows)
private def box11156_13_gram61_run0 : Option (Grid 12) := box11156_13_gram61_run0Rows.map Grid.ofRows
private theorem box11156_13_gram61_run0_eq : (box11156_13_gram60_left.bind (run row11156Orientation.signs 6 0xb4a592645463726342636031)) = box11156_13_gram61_run0 := by decide +kernel

private theorem box11156_13_gram61_run : box11156_13_gram60_left.bind (run row11156Orientation.signs 6 0xb4a592645463726342636031) = box11156_13_gram61_run0 :=
  box11156_13_gram61_run0_eq

private def box11156_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram61_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11156_13_gram61_left : Option (Grid 12) := box11156_13_gram61_leftRows.map Grid.ofRows
private theorem box11156_13_gram61_left_eq : splitChild? row11156Orientation.signs box11156_13_gram61_run0 0 0 3 4 (85743634662212) false = box11156_13_gram61_left := by decide +kernel

private def box11156_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram61_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11156_13_gram61_right : Option (Grid 12) := box11156_13_gram61_rightRows.map Grid.ofRows
private theorem box11156_13_gram61_right_eq : splitChild? row11156Orientation.signs box11156_13_gram61_run0 0 0 3 4 (85743634662212) true = box11156_13_gram61_right := by decide +kernel

private def box11156_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram61_left.bind (run row11156Orientation.signs 32 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a0849264b0734263706380439362906260428490a3403240a098926442639043804390626042603284903240936492647463426390439062b3427432603240313240))).map Grid.toRows)
private def box11156_13_gram62_run0 : Option (Grid 12) := box11156_13_gram62_run0Rows.map Grid.ofRows
private theorem box11156_13_gram62_run0_eq : (box11156_13_gram61_left.bind (run row11156Orientation.signs 32 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a0849264b0734263706380439362906260428490a3403240a098926442639043804390626042603284903240936492647463426390439062b3427432603240313240)) = box11156_13_gram62_run0 := by decide +kernel

private def box11156_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram62_run0.bind (run row11156Orientation.signs 32 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a084))).map Grid.toRows)
private def box11156_13_gram62_run32 : Option (Grid 12) := box11156_13_gram62_run32Rows.map Grid.ofRows
private theorem box11156_13_gram62_run32_eq : (box11156_13_gram62_run0.bind (run row11156Orientation.signs 32 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a084)) = box11156_13_gram62_run32 := by decide +kernel

private def box11156_13_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram62_run32.bind (run row11156Orientation.signs 11 0x32b7b376b2a5b3a4a384a25484a3a243b472b6327261))).map Grid.toRows)
private def box11156_13_gram62_run64 : Option (Grid 12) := box11156_13_gram62_run64Rows.map Grid.ofRows
private theorem box11156_13_gram62_run64_eq : (box11156_13_gram62_run32.bind (run row11156Orientation.signs 11 0x32b7b376b2a5b3a4a384a25484a3a243b472b6327261)) = box11156_13_gram62_run64 := by decide +kernel

private theorem box11156_13_gram62_run : box11156_13_gram61_left.bind (run row11156Orientation.signs 75 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a0849264b0734263706380439362906260428490a3403240a098926442639043804390626042603284903240936492647463426390439062b3427432603240313240) = box11156_13_gram62_run64 :=
  run_from_eq row11156Orientation.signs 32 43 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a0849264b0734263706380439362906260428490a3403240a098926442639043804390626042603284903240936492647463426390439062b3427432603240313240 box11156_13_gram62_run0_eq (run_from_eq row11156Orientation.signs 32 11 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a084 box11156_13_gram62_run32_eq (box11156_13_gram62_run64_eq))

def box11156_13_gram62 : Tree 12 := .close 75 0x32b7b376b2a5b3a4a384a25484a3a243b472b63272618490b480b840743054bab285a38484a3b673214380438490b480b840a3408240a08484a3b07372637063a04380439062b342b0426042a3418490a140a398a0849264b0734263706380439362906260428490a3403240a098926442639043804390626042603284903240936492647463426390439062b3427432603240313240
private theorem box11156_13_gram62_checked : box11156_13_gram62.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram62_run (by decide +kernel)

private def box11156_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram61_right.bind (run row11156Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11156_13_gram63_run0 : Option (Grid 12) := box11156_13_gram63_run0Rows.map Grid.ofRows
private theorem box11156_13_gram63_run0_eq : (box11156_13_gram61_right.bind (run row11156Orientation.signs 2 0x43203264)) = box11156_13_gram63_run0 := by decide +kernel

private theorem box11156_13_gram63_run : box11156_13_gram61_right.bind (run row11156Orientation.signs 2 0x43203264) = box11156_13_gram63_run0 :=
  box11156_13_gram63_run0_eq

def box11156_13_gram63 : Tree 12 := .close 2 0x43203264
private theorem box11156_13_gram63_checked : box11156_13_gram63.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram63_run (by decide +kernel)

def box11156_13_gram61 : Tree 12 := .split 6 0xb4a592645463726342636031 3 4 (85743634662212) box11156_13_gram62 box11156_13_gram63
private theorem box11156_13_gram61_checked : box11156_13_gram61.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram61_run box11156_13_gram61_left_eq box11156_13_gram61_right_eq box11156_13_gram62_checked box11156_13_gram63_checked

private def box11156_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram60_right.bind (run row11156Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11156_13_gram64_run0 : Option (Grid 12) := box11156_13_gram64_run0Rows.map Grid.ofRows
private theorem box11156_13_gram64_run0_eq : (box11156_13_gram60_right.bind (run row11156Orientation.signs 2 0x43203264)) = box11156_13_gram64_run0 := by decide +kernel

private theorem box11156_13_gram64_run : box11156_13_gram60_right.bind (run row11156Orientation.signs 2 0x43203264) = box11156_13_gram64_run0 :=
  box11156_13_gram64_run0_eq

def box11156_13_gram64 : Tree 12 := .close 2 0x43203264
private theorem box11156_13_gram64_checked : box11156_13_gram64.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram64_run (by decide +kernel)

def box11156_13_gram60 : Tree 12 := .split 4 0x9243324093644031 3 6 (91250198188915) box11156_13_gram61 box11156_13_gram64
theorem box11156_13_gram60_checked : box11156_13_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram60_run box11156_13_gram60_left_eq box11156_13_gram60_right_eq box11156_13_gram61_checked box11156_13_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
