module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram20_right.bind (run row11156Orientation.signs 6 0x324042639243324093644031))).map Grid.toRows)
private def box11156_12_gram56_run0 : Option (Grid 12) := box11156_12_gram56_run0Rows.map Grid.ofRows
private theorem box11156_12_gram56_run0_eq : (box11156_12_gram20_right.bind (run row11156Orientation.signs 6 0x324042639243324093644031)) = box11156_12_gram56_run0 := by decide +kernel

private theorem box11156_12_gram56_run : box11156_12_gram20_right.bind (run row11156Orientation.signs 6 0x324042639243324093644031) = box11156_12_gram56_run0 :=
  box11156_12_gram56_run0_eq

private def box11156_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram56_run0 0 0 3 6 (91194379029624) false).map Grid.toRows)
private def box11156_12_gram56_left : Option (Grid 12) := box11156_12_gram56_leftRows.map Grid.ofRows
private theorem box11156_12_gram56_left_eq : splitChild? row11156Orientation.signs box11156_12_gram56_run0 0 0 3 6 (91194379029624) false = box11156_12_gram56_left := by decide +kernel

private def box11156_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram56_run0 0 0 3 6 (91194379029624) true).map Grid.toRows)
private def box11156_12_gram56_right : Option (Grid 12) := box11156_12_gram56_rightRows.map Grid.ofRows
private theorem box11156_12_gram56_right_eq : splitChild? row11156Orientation.signs box11156_12_gram56_run0 0 0 3 6 (91194379029624) true = box11156_12_gram56_right := by decide +kernel

private def box11156_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram56_left.bind (run row11156Orientation.signs 11 0x84909043936290626032b4a592645463726342636031))).map Grid.toRows)
private def box11156_12_gram57_run0 : Option (Grid 12) := box11156_12_gram57_run0Rows.map Grid.ofRows
private theorem box11156_12_gram57_run0_eq : (box11156_12_gram56_left.bind (run row11156Orientation.signs 11 0x84909043936290626032b4a592645463726342636031)) = box11156_12_gram57_run0 := by decide +kernel

private theorem box11156_12_gram57_run : box11156_12_gram56_left.bind (run row11156Orientation.signs 11 0x84909043936290626032b4a592645463726342636031) = box11156_12_gram57_run0 :=
  box11156_12_gram57_run0_eq

private def box11156_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram57_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11156_12_gram57_left : Option (Grid 12) := box11156_12_gram57_leftRows.map Grid.ofRows
private theorem box11156_12_gram57_left_eq : splitChild? row11156Orientation.signs box11156_12_gram57_run0 0 0 3 4 (85113871713007) false = box11156_12_gram57_left := by decide +kernel

private def box11156_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram57_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11156_12_gram57_right : Option (Grid 12) := box11156_12_gram57_rightRows.map Grid.ofRows
private theorem box11156_12_gram57_right_eq : splitChild? row11156Orientation.signs box11156_12_gram57_run0 0 0 3 4 (85113871713007) true = box11156_12_gram57_right := by decide +kernel

private def box11156_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram57_left.bind (run row11156Orientation.signs 32 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b0426042a34184903240a140a398a0989264b073426370639043804393629062b34260428490a3403240a09893649264746342638043906274326032a04140313240))).map Grid.toRows)
private def box11156_12_gram58_run0 : Option (Grid 12) := box11156_12_gram58_run0Rows.map Grid.ofRows
private theorem box11156_12_gram58_run0_eq : (box11156_12_gram57_left.bind (run row11156Orientation.signs 32 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b0426042a34184903240a140a398a0989264b073426370639043804393629062b34260428490a3403240a09893649264746342638043906274326032a04140313240)) = box11156_12_gram58_run0 := by decide +kernel

private def box11156_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram58_run0.bind (run row11156Orientation.signs 32 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b042))).map Grid.toRows)
private def box11156_12_gram58_run32 : Option (Grid 12) := box11156_12_gram58_run32Rows.map Grid.ofRows
private theorem box11156_12_gram58_run32_eq : (box11156_12_gram58_run0.bind (run row11156Orientation.signs 32 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b042)) = box11156_12_gram58_run32 := by decide +kernel

private def box11156_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram58_run32.bind (run row11156Orientation.signs 12 0x6321213032b7b376b285b3a4a38484a3b673b472b342b632))).map Grid.toRows)
private def box11156_12_gram58_run64 : Option (Grid 12) := box11156_12_gram58_run64Rows.map Grid.ofRows
private theorem box11156_12_gram58_run64_eq : (box11156_12_gram58_run32.bind (run row11156Orientation.signs 12 0x6321213032b7b376b285b3a4a38484a3b673b472b342b632)) = box11156_12_gram58_run64 := by decide +kernel

private theorem box11156_12_gram58_run : box11156_12_gram57_left.bind (run row11156Orientation.signs 76 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b0426042a34184903240a140a398a0989264b073426370639043804393629062b34260428490a3403240a09893649264746342638043906274326032a04140313240) = box11156_12_gram58_run64 :=
  run_from_eq row11156Orientation.signs 32 44 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b0426042a34184903240a140a398a0989264b073426370639043804393629062b34260428490a3403240a09893649264746342638043906274326032a04140313240 box11156_12_gram58_run0_eq (run_from_eq row11156Orientation.signs 32 12 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b042 box11156_12_gram58_run32_eq (box11156_12_gram58_run64_eq))

def box11156_12_gram58 : Tree 12 := .close 76 0x6321213032b7b376b285b3a4a38484a3b673b472b342b63272618490b480b840a3408240b285a08484a38243214380439062a3418490b840a1407430a398a084926484a3b0737263426321637063804393629062b342b0426042a34184903240a140a398a0989264b073426370639043804393629062b34260428490a3403240a09893649264746342638043906274326032a04140313240
private theorem box11156_12_gram58_checked : box11156_12_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram58_run (by decide +kernel)

private def box11156_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram57_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_12_gram59_run0 : Option (Grid 12) := box11156_12_gram59_run0Rows.map Grid.ofRows
private theorem box11156_12_gram59_run0_eq : (box11156_12_gram57_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_12_gram59_run0 := by decide +kernel

private theorem box11156_12_gram59_run : box11156_12_gram57_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_12_gram59_run0 :=
  box11156_12_gram59_run0_eq

def box11156_12_gram59 : Tree 12 := .close 3 0x432032644031
private theorem box11156_12_gram59_checked : box11156_12_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram59_run (by decide +kernel)

def box11156_12_gram57 : Tree 12 := .split 11 0x84909043936290626032b4a592645463726342636031 3 4 (85113871713007) box11156_12_gram58 box11156_12_gram59
private theorem box11156_12_gram57_checked : box11156_12_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram57_run box11156_12_gram57_left_eq box11156_12_gram57_right_eq box11156_12_gram58_checked box11156_12_gram59_checked

private def box11156_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram56_right.bind (run row11156Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11156_12_gram60_run0 : Option (Grid 12) := box11156_12_gram60_run0Rows.map Grid.ofRows
private theorem box11156_12_gram60_run0_eq : (box11156_12_gram56_right.bind (run row11156Orientation.signs 4 0x3120326421434362)) = box11156_12_gram60_run0 := by decide +kernel

private theorem box11156_12_gram60_run : box11156_12_gram56_right.bind (run row11156Orientation.signs 4 0x3120326421434362) = box11156_12_gram60_run0 :=
  box11156_12_gram60_run0_eq

def box11156_12_gram60 : Tree 12 := .close 4 0x3120326421434362
private theorem box11156_12_gram60_checked : box11156_12_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram60_run (by decide +kernel)

def box11156_12_gram56 : Tree 12 := .split 6 0x324042639243324093644031 3 6 (91194379029624) box11156_12_gram57 box11156_12_gram60
theorem box11156_12_gram56_checked : box11156_12_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram56_run box11156_12_gram56_left_eq box11156_12_gram56_right_eq box11156_12_gram57_checked box11156_12_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
