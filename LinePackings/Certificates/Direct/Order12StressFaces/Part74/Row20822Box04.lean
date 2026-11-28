module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box20822_4_start : Option (Grid 12) := box20822_4_startRows.map Grid.ofRows
private theorem box20822_4_start_eq : (some (angleStart row20822Pattern row20822Cuts (206373934487043, 206743370393976))) = box20822_4_start := by decide +kernel

private def box20822_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_start.bind (run row20822Orientation.signs 26 0xb398b98361526532408121303210b398b983215321303210215321303210215321303210b397a263765361532153326072302130))).map Grid.toRows)
private def box20822_4_gram0_run0 : Option (Grid 12) := box20822_4_gram0_run0Rows.map Grid.ofRows
private theorem box20822_4_gram0_run0_eq : (box20822_4_start.bind (run row20822Orientation.signs 26 0xb398b98361526532408121303210b398b983215321303210215321303210215321303210b397a263765361532153326072302130)) = box20822_4_gram0_run0 := by decide +kernel

private theorem box20822_4_gram0_run : box20822_4_start.bind (run row20822Orientation.signs 26 0xb398b98361526532408121303210b398b983215321303210215321303210215321303210b397a263765361532153326072302130) = box20822_4_gram0_run0 :=
  box20822_4_gram0_run0_eq

private def box20822_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_4_gram0_run0 0 0 1 9 (167609686226497) false).map Grid.toRows)
private def box20822_4_gram0_left : Option (Grid 12) := box20822_4_gram0_leftRows.map Grid.ofRows
private theorem box20822_4_gram0_left_eq : splitChild? row20822Orientation.signs box20822_4_gram0_run0 0 0 1 9 (167609686226497) false = box20822_4_gram0_left := by decide +kernel

private def box20822_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_4_gram0_run0 0 0 1 9 (167609686226497) true).map Grid.toRows)
private def box20822_4_gram0_right : Option (Grid 12) := box20822_4_gram0_rightRows.map Grid.ofRows
private theorem box20822_4_gram0_right_eq : splitChild? row20822Orientation.signs box20822_4_gram0_run0 0 0 1 9 (167609686226497) true = box20822_4_gram0_right := by decide +kernel

private def box20822_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram0_left.bind (run row20822Orientation.signs 29 0x21602130612032106194609421636032408164313210619421536132648143818490864021303210619464a38193215360324391903121303210))).map Grid.toRows)
private def box20822_4_gram1_run0 : Option (Grid 12) := box20822_4_gram1_run0Rows.map Grid.ofRows
private theorem box20822_4_gram1_run0_eq : (box20822_4_gram0_left.bind (run row20822Orientation.signs 29 0x21602130612032106194609421636032408164313210619421536132648143818490864021303210619464a38193215360324391903121303210)) = box20822_4_gram1_run0 := by decide +kernel

private theorem box20822_4_gram1_run : box20822_4_gram0_left.bind (run row20822Orientation.signs 29 0x21602130612032106194609421636032408164313210619421536132648143818490864021303210619464a38193215360324391903121303210) = box20822_4_gram1_run0 :=
  box20822_4_gram1_run0_eq

def box20822_4_gram1 : Tree 12 := .close 29 0x21602130612032106194609421636032408164313210619421536132648143818490864021303210619464a38193215360324391903121303210
private theorem box20822_4_gram1_checked : box20822_4_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_4_gram1_run (by decide +kernel)

private def box20822_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram0_right.bind (run row20822Orientation.signs 32 0x619464816194648186406194b19361326481ba71923121303210b398b193b9832153502121303210b3986194b98321536032648143818490864021303210b398b9832153613240818031849021303210b3988193b9836453215360324391903121303210))).map Grid.toRows)
private def box20822_4_gram2_run0 : Option (Grid 12) := box20822_4_gram2_run0Rows.map Grid.ofRows
private theorem box20822_4_gram2_run0_eq : (box20822_4_gram0_right.bind (run row20822Orientation.signs 32 0x619464816194648186406194b19361326481ba71923121303210b398b193b9832153502121303210b3986194b98321536032648143818490864021303210b398b9832153613240818031849021303210b3988193b9836453215360324391903121303210)) = box20822_4_gram2_run0 := by decide +kernel

private def box20822_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram2_run0.bind (run row20822Orientation.signs 18 0x619464816194648186406194b19361326481ba71923121303210b398b193b98321535021))).map Grid.toRows)
private def box20822_4_gram2_run32 : Option (Grid 12) := box20822_4_gram2_run32Rows.map Grid.ofRows
private theorem box20822_4_gram2_run32_eq : (box20822_4_gram2_run0.bind (run row20822Orientation.signs 18 0x619464816194648186406194b19361326481ba71923121303210b398b193b98321535021)) = box20822_4_gram2_run32 := by decide +kernel

private theorem box20822_4_gram2_run : box20822_4_gram0_right.bind (run row20822Orientation.signs 50 0x619464816194648186406194b19361326481ba71923121303210b398b193b9832153502121303210b3986194b98321536032648143818490864021303210b398b9832153613240818031849021303210b3988193b9836453215360324391903121303210) = box20822_4_gram2_run32 :=
  run_from_eq row20822Orientation.signs 32 18 0x619464816194648186406194b19361326481ba71923121303210b398b193b9832153502121303210b3986194b98321536032648143818490864021303210b398b9832153613240818031849021303210b3988193b9836453215360324391903121303210 box20822_4_gram2_run0_eq (box20822_4_gram2_run32_eq)

private def box20822_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_4_gram2_run32 0 0 1 7 (47127771882890) false).map Grid.toRows)
private def box20822_4_gram2_left : Option (Grid 12) := box20822_4_gram2_leftRows.map Grid.ofRows
private theorem box20822_4_gram2_left_eq : splitChild? row20822Orientation.signs box20822_4_gram2_run32 0 0 1 7 (47127771882890) false = box20822_4_gram2_left := by decide +kernel

private def box20822_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_4_gram2_run32 0 0 1 7 (47127771882890) true).map Grid.toRows)
private def box20822_4_gram2_right : Option (Grid 12) := box20822_4_gram2_rightRows.map Grid.ofRows
private theorem box20822_4_gram2_right_eq : splitChild? row20822Orientation.signs box20822_4_gram2_run32 0 0 1 7 (47127771882890) true = box20822_4_gram2_right := by decide +kernel

private def box20822_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram2_left.bind (run row20822Orientation.signs 32 0x87b5879375639762653276a1927172618541543143217290429092402130321075b961972197429695769276a1849273726376a1a8719541b980a184a871421095b875b8a8b7b097a1844081ba71a87184908510a8b7b197a17497838073748187317031))).map Grid.toRows)
private def box20822_4_gram3_run0 : Option (Grid 12) := box20822_4_gram3_run0Rows.map Grid.ofRows
private theorem box20822_4_gram3_run0_eq : (box20822_4_gram2_left.bind (run row20822Orientation.signs 32 0x87b5879375639762653276a1927172618541543143217290429092402130321075b961972197429695769276a1849273726376a1a8719541b980a184a871421095b875b8a8b7b097a1844081ba71a87184908510a8b7b197a17497838073748187317031)) = box20822_4_gram3_run0 := by decide +kernel

private def box20822_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram3_run0.bind (run row20822Orientation.signs 18 0x87b5879375639762653276a1927172618541543143217290429092402130321075b96197))).map Grid.toRows)
private def box20822_4_gram3_run32 : Option (Grid 12) := box20822_4_gram3_run32Rows.map Grid.ofRows
private theorem box20822_4_gram3_run32_eq : (box20822_4_gram3_run0.bind (run row20822Orientation.signs 18 0x87b5879375639762653276a1927172618541543143217290429092402130321075b96197)) = box20822_4_gram3_run32 := by decide +kernel

private theorem box20822_4_gram3_run : box20822_4_gram2_left.bind (run row20822Orientation.signs 50 0x87b5879375639762653276a1927172618541543143217290429092402130321075b961972197429695769276a1849273726376a1a8719541b980a184a871421095b875b8a8b7b097a1844081ba71a87184908510a8b7b197a17497838073748187317031) = box20822_4_gram3_run32 :=
  run_from_eq row20822Orientation.signs 32 18 0x87b5879375639762653276a1927172618541543143217290429092402130321075b961972197429695769276a1849273726376a1a8719541b980a184a871421095b875b8a8b7b097a1844081ba71a87184908510a8b7b197a17497838073748187317031 box20822_4_gram3_run0_eq (box20822_4_gram3_run32_eq)

def box20822_4_gram3 : Tree 12 := .close 50 0x87b5879375639762653276a1927172618541543143217290429092402130321075b961972197429695769276a1849273726376a1a8719541b980a184a871421095b875b8a8b7b097a1844081ba71a87184908510a8b7b197a17497838073748187317031
private theorem box20822_4_gram3_checked : box20822_4_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_4_gram3_run (by decide +kernel)

private def box20822_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram2_right.bind (run row20822Orientation.signs 32 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194a1846481ba71a861a8b76194a184b1936481ba71a8618640b3986194a184b1936481a871b98086407230a8b7b09761946094a17474816481ba71725170318640))).map Grid.toRows)
private def box20822_4_gram4_run0 : Option (Grid 12) := box20822_4_gram4_run0Rows.map Grid.ofRows
private theorem box20822_4_gram4_run0_eq : (box20822_4_gram2_right.bind (run row20822Orientation.signs 32 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194a1846481ba71a861a8b76194a184b1936481ba71a8618640b3986194a184b1936481a871b98086407230a8b7b09761946094a17474816481ba71725170318640)) = box20822_4_gram4_run0 := by decide +kernel

private def box20822_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_4_gram4_run0.bind (run row20822Orientation.signs 32 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194))).map Grid.toRows)
private def box20822_4_gram4_run32 : Option (Grid 12) := box20822_4_gram4_run32Rows.map Grid.ofRows
private theorem box20822_4_gram4_run32_eq : (box20822_4_gram4_run0.bind (run row20822Orientation.signs 32 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194)) = box20822_4_gram4_run32 := by decide +kernel

private theorem box20822_4_gram4_run : box20822_4_gram2_right.bind (run row20822Orientation.signs 64 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194a1846481ba71a861a8b76194a184b1936481ba71a8618640b3986194a184b1936481a871b98086407230a8b7b09761946094a17474816481ba71725170318640) = box20822_4_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 32 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194a1846481ba71a861a8b76194a184b1936481ba71a8618640b3986194a184b1936481a871b98086407230a8b7b09761946094a17474816481ba71725170318640 box20822_4_gram4_run0_eq (box20822_4_gram4_run32_eq)

def box20822_4_gram4 : Tree 12 := .close 64 0x71627632713276a17261324172904290213061203210219742969276a1846173726376a1a871a86192a6a184a971a871a271a8616094a184a871a861a8b76194a1846481ba71a861a8b76194a184b1936481ba71a8618640b3986194a184b1936481a871b98086407230a8b7b09761946094a17474816481ba71725170318640
private theorem box20822_4_gram4_checked : box20822_4_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box20822_4_gram4_run (by decide +kernel)

def box20822_4_gram2 : Tree 12 := .split 50 0x619464816194648186406194b19361326481ba71923121303210b398b193b9832153502121303210b3986194b98321536032648143818490864021303210b398b9832153613240818031849021303210b3988193b9836453215360324391903121303210 1 7 (47127771882890) box20822_4_gram3 box20822_4_gram4
private theorem box20822_4_gram2_checked : box20822_4_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_4_gram2_run box20822_4_gram2_left_eq box20822_4_gram2_right_eq box20822_4_gram3_checked box20822_4_gram4_checked

def box20822_4_gram0 : Tree 12 := .split 26 0xb398b98361526532408121303210b398b983215321303210215321303210215321303210b397a263765361532153326072302130 1 9 (167609686226497) box20822_4_gram1 box20822_4_gram2
private theorem box20822_4_gram0_checked : box20822_4_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_4_start = true :=
  Tree.checkToFrom_split_eq box20822_4_gram0_run box20822_4_gram0_left_eq box20822_4_gram0_right_eq box20822_4_gram1_checked box20822_4_gram2_checked

def box20822_4 : CoherenceTree 12 := .box box20822_4_gram0

theorem box20822_4_checked : box20822_4.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box20822_4_gram0)
    box20822_4_start_eq box20822_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
