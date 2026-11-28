module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box12135_13_start : Option (Grid 12) := box12135_13_startRows.map Grid.ofRows
private theorem box12135_13_start_eq : (some (angleStart row12135Pattern row12135Cuts (208959985835573, 209698857649439))) = box12135_13_start := by decide +kernel

private def box12135_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_13_start.bind (run row12135Orientation.signs 32 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b2652130321096b865b875986387b7869586b28696b586b582b5a685b385b86595b865b8b5869586b286a8b596b586b582b5b8652130321065b8b5869586b28686b582b5b865))).map Grid.toRows)
private def box12135_13_gram0_run0 : Option (Grid 12) := box12135_13_gram0_run0Rows.map Grid.ofRows
private theorem box12135_13_gram0_run0_eq : (box12135_13_start.bind (run row12135Orientation.signs 32 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b2652130321096b865b875986387b7869586b28696b586b582b5a685b385b86595b865b8b5869586b286a8b596b586b582b5b8652130321065b8b5869586b28686b582b5b865)) = box12135_13_gram0_run0 := by decide +kernel

private def box12135_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_13_gram0_run0.bind (run row12135Orientation.signs 19 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b26521303210))).map Grid.toRows)
private def box12135_13_gram0_run32 : Option (Grid 12) := box12135_13_gram0_run32Rows.map Grid.ofRows
private theorem box12135_13_gram0_run32_eq : (box12135_13_gram0_run0.bind (run row12135Orientation.signs 19 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b26521303210)) = box12135_13_gram0_run32 := by decide +kernel

private theorem box12135_13_gram0_run : box12135_13_start.bind (run row12135Orientation.signs 51 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b2652130321096b865b875986387b7869586b28696b586b582b5a685b385b86595b865b8b5869586b286a8b596b586b582b5b8652130321065b8b5869586b28686b582b5b865) = box12135_13_gram0_run32 :=
  run_from_eq row12135Orientation.signs 32 19 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b2652130321096b865b875986387b7869586b28696b586b582b5a685b385b86595b865b8b5869586b286a8b596b586b582b5b8652130321065b8b5869586b28686b582b5b865 box12135_13_gram0_run0_eq (box12135_13_gram0_run32_eq)

private def box12135_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_13_gram0_run32 0 0 7 11 (127883817821541) false).map Grid.toRows)
private def box12135_13_gram0_left : Option (Grid 12) := box12135_13_gram0_leftRows.map Grid.ofRows
private theorem box12135_13_gram0_left_eq : splitChild? row12135Orientation.signs box12135_13_gram0_run32 0 0 7 11 (127883817821541) false = box12135_13_gram0_left := by decide +kernel

private def box12135_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_13_gram0_run32 0 0 7 11 (127883817821541) true).map Grid.toRows)
private def box12135_13_gram0_right : Option (Grid 12) := box12135_13_gram0_rightRows.map Grid.ofRows
private theorem box12135_13_gram0_right_eq : splitChild? row12135Orientation.signs box12135_13_gram0_run32 0 0 7 11 (127883817821541) true = box12135_13_gram0_right := by decide +kernel

private def box12135_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_13_gram0_left.bind (run row12135Orientation.signs 26 0x431040b8b08643a5846560844031431064b854b7a3875387408643a5b475a865b7658465b06275ba64baa6b754b775b65486b495))).map Grid.toRows)
private def box12135_13_gram1_run0 : Option (Grid 12) := box12135_13_gram1_run0Rows.map Grid.ofRows
private theorem box12135_13_gram1_run0_eq : (box12135_13_gram0_left.bind (run row12135Orientation.signs 26 0x431040b8b08643a5846560844031431064b854b7a3875387408643a5b475a865b7658465b06275ba64baa6b754b775b65486b495)) = box12135_13_gram1_run0 := by decide +kernel

private theorem box12135_13_gram1_run : box12135_13_gram0_left.bind (run row12135Orientation.signs 26 0x431040b8b08643a5846560844031431064b854b7a3875387408643a5b475a865b7658465b06275ba64baa6b754b775b65486b495) = box12135_13_gram1_run0 :=
  box12135_13_gram1_run0_eq

def box12135_13_gram1 : Tree 12 := .close 26 0x431040b8b08643a5846560844031431064b854b7a3875387408643a5b475a865b7658465b06275ba64baa6b754b775b65486b495
private theorem box12135_13_gram1_checked : box12135_13_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_13_gram1_run (by decide +kernel)

private def box12135_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_13_gram0_right.bind (run row12135Orientation.signs 8 0x4297b1949271917474ba64b9b49772b6))).map Grid.toRows)
private def box12135_13_gram2_run0 : Option (Grid 12) := box12135_13_gram2_run0Rows.map Grid.ofRows
private theorem box12135_13_gram2_run0_eq : (box12135_13_gram0_right.bind (run row12135Orientation.signs 8 0x4297b1949271917474ba64b9b49772b6)) = box12135_13_gram2_run0 := by decide +kernel

private theorem box12135_13_gram2_run : box12135_13_gram0_right.bind (run row12135Orientation.signs 8 0x4297b1949271917474ba64b9b49772b6) = box12135_13_gram2_run0 :=
  box12135_13_gram2_run0_eq

private def box12135_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_13_gram2_run0 0 0 7 11 (157655882670709) false).map Grid.toRows)
private def box12135_13_gram2_left : Option (Grid 12) := box12135_13_gram2_leftRows.map Grid.ofRows
private theorem box12135_13_gram2_left_eq : splitChild? row12135Orientation.signs box12135_13_gram2_run0 0 0 7 11 (157655882670709) false = box12135_13_gram2_left := by decide +kernel

private def box12135_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_13_gram2_run0 0 0 7 11 (157655882670709) true).map Grid.toRows)
private def box12135_13_gram2_right : Option (Grid 12) := box12135_13_gram2_rightRows.map Grid.ofRows
private theorem box12135_13_gram2_right_eq : splitChild? row12135Orientation.signs box12135_13_gram2_run0 0 0 7 11 (157655882670709) true = box12135_13_gram2_right := by decide +kernel

private def box12135_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_13_gram2_left.bind (run row12135Orientation.signs 17 0x312021b772b6b276b1949174b27172412130321074ba42b721b742a772b6b476b174))).map Grid.toRows)
private def box12135_13_gram3_run0 : Option (Grid 12) := box12135_13_gram3_run0Rows.map Grid.ofRows
private theorem box12135_13_gram3_run0_eq : (box12135_13_gram2_left.bind (run row12135Orientation.signs 17 0x312021b772b6b276b1949174b27172412130321074ba42b721b742a772b6b476b174)) = box12135_13_gram3_run0 := by decide +kernel

private theorem box12135_13_gram3_run : box12135_13_gram2_left.bind (run row12135Orientation.signs 17 0x312021b772b6b276b1949174b27172412130321074ba42b721b742a772b6b476b174) = box12135_13_gram3_run0 :=
  box12135_13_gram3_run0_eq

def box12135_13_gram3 : Tree 12 := .close 17 0x312021b772b6b276b1949174b27172412130321074ba42b721b742a772b6b476b174
private theorem box12135_13_gram3_checked : box12135_13_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_13_gram3_run (by decide +kernel)

private def box12135_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_13_gram2_right.bind (run row12135Orientation.signs 27 0x4031431043baa3874086a86584656084806440316480431064ba43baa687b37663756084403143ba84b975b8a8b7a6b7b497b38775b6))).map Grid.toRows)
private def box12135_13_gram4_run0 : Option (Grid 12) := box12135_13_gram4_run0Rows.map Grid.ofRows
private theorem box12135_13_gram4_run0_eq : (box12135_13_gram2_right.bind (run row12135Orientation.signs 27 0x4031431043baa3874086a86584656084806440316480431064ba43baa687b37663756084403143ba84b975b8a8b7a6b7b497b38775b6)) = box12135_13_gram4_run0 := by decide +kernel

private theorem box12135_13_gram4_run : box12135_13_gram2_right.bind (run row12135Orientation.signs 27 0x4031431043baa3874086a86584656084806440316480431064ba43baa687b37663756084403143ba84b975b8a8b7a6b7b497b38775b6) = box12135_13_gram4_run0 :=
  box12135_13_gram4_run0_eq

def box12135_13_gram4 : Tree 12 := .close 27 0x4031431043baa3874086a86584656084806440316480431064ba43baa687b37663756084403143ba84b975b8a8b7a6b7b497b38775b6
private theorem box12135_13_gram4_checked : box12135_13_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_13_gram4_run (by decide +kernel)

def box12135_13_gram2 : Tree 12 := .split 8 0x4297b1949271917474ba64b9b49772b6 7 11 (157655882670709) box12135_13_gram3 box12135_13_gram4
private theorem box12135_13_gram2_checked : box12135_13_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_13_gram2_run box12135_13_gram2_left_eq box12135_13_gram2_right_eq box12135_13_gram3_checked box12135_13_gram4_checked

def box12135_13_gram0 : Tree 12 := .split 51 0x96b592b52130321064979586b28696b582b5b765213032109586b28696b582b5b2652130321096b865b875986387b7869586b28696b586b582b5a685b385b86595b865b8b5869586b286a8b596b586b582b5b8652130321065b8b5869586b28686b582b5b865 7 11 (127883817821541) box12135_13_gram1 box12135_13_gram2
private theorem box12135_13_gram0_checked : box12135_13_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_13_start = true :=
  Tree.checkToFrom_split_eq box12135_13_gram0_run box12135_13_gram0_left_eq box12135_13_gram0_right_eq box12135_13_gram1_checked box12135_13_gram2_checked

def box12135_13 : CoherenceTree 12 := .box box12135_13_gram0

theorem box12135_13_checked : box12135_13.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box12135_13_gram0)
    box12135_13_start_eq box12135_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
