module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

/-! # Gram checks for row 11156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram26_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_14_gram70_run0 : Option (Grid 12) := box11156_14_gram70_run0Rows.map Grid.ofRows
private theorem box11156_14_gram70_run0_eq : (box11156_14_gram26_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_14_gram70_run0 := by decide +kernel

private theorem box11156_14_gram70_run : box11156_14_gram26_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_14_gram70_run0 :=
  box11156_14_gram70_run0_eq

private def box11156_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram70_run0 0 0 3 6 (91302213281259) false).map Grid.toRows)
private def box11156_14_gram70_left : Option (Grid 12) := box11156_14_gram70_leftRows.map Grid.ofRows
private theorem box11156_14_gram70_left_eq : splitChild? row11156Orientation.signs box11156_14_gram70_run0 0 0 3 6 (91302213281259) false = box11156_14_gram70_left := by decide +kernel

private def box11156_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram70_run0 0 0 3 6 (91302213281259) true).map Grid.toRows)
private def box11156_14_gram70_right : Option (Grid 12) := box11156_14_gram70_rightRows.map Grid.ofRows
private theorem box11156_14_gram70_right_eq : splitChild? row11156Orientation.signs box11156_14_gram70_run0 0 0 3 6 (91302213281259) true = box11156_14_gram70_right := by decide +kernel

private def box11156_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram70_left.bind (run row11156Orientation.signs 7 0x72633240b4a59264546342636031))).map Grid.toRows)
private def box11156_14_gram71_run0 : Option (Grid 12) := box11156_14_gram71_run0Rows.map Grid.ofRows
private theorem box11156_14_gram71_run0_eq : (box11156_14_gram70_left.bind (run row11156Orientation.signs 7 0x72633240b4a59264546342636031)) = box11156_14_gram71_run0 := by decide +kernel

private theorem box11156_14_gram71_run : box11156_14_gram70_left.bind (run row11156Orientation.signs 7 0x72633240b4a59264546342636031) = box11156_14_gram71_run0 :=
  box11156_14_gram71_run0_eq

private def box11156_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram71_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11156_14_gram71_left : Option (Grid 12) := box11156_14_gram71_leftRows.map Grid.ofRows
private theorem box11156_14_gram71_left_eq : splitChild? row11156Orientation.signs box11156_14_gram71_run0 0 0 3 4 (86370567182594) false = box11156_14_gram71_left := by decide +kernel

private def box11156_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram71_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11156_14_gram71_right : Option (Grid 12) := box11156_14_gram71_rightRows.map Grid.ofRows
private theorem box11156_14_gram71_right_eq : splitChild? row11156Orientation.signs box11156_14_gram71_run0 0 0 3 4 (86370567182594) true = box11156_14_gram71_right := by decide +kernel

private def box11156_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram71_left.bind (run row11156Orientation.signs 32 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264b0734263706380439062b342604284903240a0989264426321439043804390626032603184903240936492647463426361439043906274326032a04140313240))).map Grid.toRows)
private def box11156_14_gram72_run0 : Option (Grid 12) := box11156_14_gram72_run0Rows.map Grid.ofRows
private theorem box11156_14_gram72_run0_eq : (box11156_14_gram71_left.bind (run row11156Orientation.signs 32 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264b0734263706380439062b342604284903240a0989264426321439043804390626032603184903240936492647463426361439043906274326032a04140313240)) = box11156_14_gram72_run0 := by decide +kernel

private def box11156_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram72_run0.bind (run row11156Orientation.signs 32 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264))).map Grid.toRows)
private def box11156_14_gram72_run32 : Option (Grid 12) := box11156_14_gram72_run32Rows.map Grid.ofRows
private theorem box11156_14_gram72_run32_eq : (box11156_14_gram72_run0.bind (run row11156Orientation.signs 32 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264)) = box11156_14_gram72_run32 := by decide +kernel

private def box11156_14_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram72_run32.bind (run row11156Orientation.signs 19 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342))).map Grid.toRows)
private def box11156_14_gram72_run64 : Option (Grid 12) := box11156_14_gram72_run64Rows.map Grid.ofRows
private theorem box11156_14_gram72_run64_eq : (box11156_14_gram72_run32.bind (run row11156Orientation.signs 19 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342)) = box11156_14_gram72_run64 := by decide +kernel

private theorem box11156_14_gram72_run : box11156_14_gram71_left.bind (run row11156Orientation.signs 83 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264b0734263706380439062b342604284903240a0989264426321439043804390626032603184903240936492647463426361439043906274326032a04140313240) = box11156_14_gram72_run64 :=
  run_from_eq row11156Orientation.signs 32 51 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264b0734263706380439062b342604284903240a0989264426321439043804390626032603184903240936492647463426361439043906274326032a04140313240 box11156_14_gram72_run0_eq (run_from_eq row11156Orientation.signs 32 19 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264 box11156_14_gram72_run32_eq (box11156_14_gram72_run64_eq))

def box11156_14_gram72 : Tree 12 := .close 83 0x724374b2b472b4807430b4a5b285b0737263b342b8408240324054bab4a584a3b0738043b342b0428490b480b840a34054bab285a08484a3b07342637063824380438490b480b840a340a084a04380439062b342b04260427261a34184903240a140a0849264b0734263706380439062b342604284903240a0989264426321439043804390626032603184903240936492647463426361439043906274326032a04140313240
private theorem box11156_14_gram72_checked : box11156_14_gram72.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram72_run (by decide +kernel)

private def box11156_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram71_right.bind (run row11156Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11156_14_gram73_run0 : Option (Grid 12) := box11156_14_gram73_run0Rows.map Grid.ofRows
private theorem box11156_14_gram73_run0_eq : (box11156_14_gram71_right.bind (run row11156Orientation.signs 2 0x43203264)) = box11156_14_gram73_run0 := by decide +kernel

private theorem box11156_14_gram73_run : box11156_14_gram71_right.bind (run row11156Orientation.signs 2 0x43203264) = box11156_14_gram73_run0 :=
  box11156_14_gram73_run0_eq

def box11156_14_gram73 : Tree 12 := .close 2 0x43203264
private theorem box11156_14_gram73_checked : box11156_14_gram73.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram73_run (by decide +kernel)

def box11156_14_gram71 : Tree 12 := .split 7 0x72633240b4a59264546342636031 3 4 (86370567182594) box11156_14_gram72 box11156_14_gram73
private theorem box11156_14_gram71_checked : box11156_14_gram71.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram71_run box11156_14_gram71_left_eq box11156_14_gram71_right_eq box11156_14_gram72_checked box11156_14_gram73_checked

private def box11156_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram70_right.bind (run row11156Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11156_14_gram74_run0 : Option (Grid 12) := box11156_14_gram74_run0Rows.map Grid.ofRows
private theorem box11156_14_gram74_run0_eq : (box11156_14_gram70_right.bind (run row11156Orientation.signs 2 0x43203264)) = box11156_14_gram74_run0 := by decide +kernel

private theorem box11156_14_gram74_run : box11156_14_gram70_right.bind (run row11156Orientation.signs 2 0x43203264) = box11156_14_gram74_run0 :=
  box11156_14_gram74_run0_eq

def box11156_14_gram74 : Tree 12 := .close 2 0x43203264
private theorem box11156_14_gram74_checked : box11156_14_gram74.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram74_run (by decide +kernel)

def box11156_14_gram70 : Tree 12 := .split 4 0x9243324093644031 3 6 (91302213281259) box11156_14_gram71 box11156_14_gram74
theorem box11156_14_gram70_checked : box11156_14_gram70.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram70_run box11156_14_gram70_left_eq box11156_14_gram70_right_eq box11156_14_gram71_checked box11156_14_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
