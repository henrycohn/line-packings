module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.Bounds

/-! # Gram checks for row 17549 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram0_left.bind (run row17549Orientation.signs 24 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_12_gram1_run0 : Option (Grid 12) := box17549_12_gram1_run0Rows.map Grid.ofRows
private theorem box17549_12_gram1_run0_eq : (box17549_12_gram0_left.bind (run row17549Orientation.signs 24 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2)) = box17549_12_gram1_run0 := by decide +kernel

private theorem box17549_12_gram1_run : box17549_12_gram0_left.bind (run row17549Orientation.signs 24 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2) = box17549_12_gram1_run0 :=
  box17549_12_gram1_run0_eq

private def box17549_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram1_run0 0 0 1 2 (81982066613649) false).map Grid.toRows)
private def box17549_12_gram1_left : Option (Grid 12) := box17549_12_gram1_leftRows.map Grid.ofRows
private theorem box17549_12_gram1_left_eq : splitChild? row17549Orientation.signs box17549_12_gram1_run0 0 0 1 2 (81982066613649) false = box17549_12_gram1_left := by decide +kernel

private def box17549_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram1_run0 0 0 1 2 (81982066613649) true).map Grid.toRows)
private def box17549_12_gram1_right : Option (Grid 12) := box17549_12_gram1_rightRows.map Grid.ofRows
private theorem box17549_12_gram1_right_eq : splitChild? row17549Orientation.signs box17549_12_gram1_run0 0 0 1 2 (81982066613649) true = box17549_12_gram1_right := by decide +kernel

private def box17549_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram1_left.bind (run row17549Orientation.signs 32 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031b521432150214021324021b54265b15464b261b251b2b562516264526152b142b2614031b52143214021324021b6426564b261b2645261524031432140213210))).map Grid.toRows)
private def box17549_12_gram2_run0 : Option (Grid 12) := box17549_12_gram2_run0Rows.map Grid.ofRows
private theorem box17549_12_gram2_run0_eq : (box17549_12_gram1_left.bind (run row17549Orientation.signs 32 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031b521432150214021324021b54265b15464b261b251b2b562516264526152b142b2614031b52143214021324021b6426564b261b2645261524031432140213210)) = box17549_12_gram2_run0 := by decide +kernel

private def box17549_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram2_run0.bind (run row17549Orientation.signs 32 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031))).map Grid.toRows)
private def box17549_12_gram2_run32 : Option (Grid 12) := box17549_12_gram2_run32Rows.map Grid.ofRows
private theorem box17549_12_gram2_run32_eq : (box17549_12_gram2_run0.bind (run row17549Orientation.signs 32 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031)) = box17549_12_gram2_run32 := by decide +kernel

private def box17549_12_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram2_run32.bind (run row17549Orientation.signs 1 0x61b4))).map Grid.toRows)
private def box17549_12_gram2_run64 : Option (Grid 12) := box17549_12_gram2_run64Rows.map Grid.ofRows
private theorem box17549_12_gram2_run64_eq : (box17549_12_gram2_run32.bind (run row17549Orientation.signs 1 0x61b4)) = box17549_12_gram2_run64 := by decide +kernel

private theorem box17549_12_gram2_run : box17549_12_gram1_left.bind (run row17549Orientation.signs 65 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031b521432150214021324021b54265b15464b261b251b2b562516264526152b142b2614031b52143214021324021b6426564b261b2645261524031432140213210) = box17549_12_gram2_run64 :=
  run_from_eq row17549Orientation.signs 32 33 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031b521432150214021324021b54265b15464b261b251b2b562516264526152b142b2614031b52143214021324021b6426564b261b2645261524031432140213210 box17549_12_gram2_run0_eq (run_from_eq row17549Orientation.signs 32 1 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031 box17549_12_gram2_run32_eq (box17549_12_gram2_run64_eq))

def box17549_12_gram2 : Tree 12 := .close 65 0x61b46193645353b26352b15263425342b261b25153413241b321432121b0915032404210321021b6b154425364b251b2b062b15261526052b261b061534150414031b521432150214021324021b54265b15464b261b251b2b562516264526152b142b2614031b52143214021324021b6426564b261b2645261524031432140213210
private theorem box17549_12_gram2_checked : box17549_12_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_12_gram2_run (by decide +kernel)

private def box17549_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram1_right.bind (run row17549Orientation.signs 4 0x21b6615221303210))).map Grid.toRows)
private def box17549_12_gram3_run0 : Option (Grid 12) := box17549_12_gram3_run0Rows.map Grid.ofRows
private theorem box17549_12_gram3_run0_eq : (box17549_12_gram1_right.bind (run row17549Orientation.signs 4 0x21b6615221303210)) = box17549_12_gram3_run0 := by decide +kernel

private theorem box17549_12_gram3_run : box17549_12_gram1_right.bind (run row17549Orientation.signs 4 0x21b6615221303210) = box17549_12_gram3_run0 :=
  box17549_12_gram3_run0_eq

def box17549_12_gram3 : Tree 12 := .close 4 0x21b6615221303210
private theorem box17549_12_gram3_checked : box17549_12_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_12_gram3_run (by decide +kernel)

def box17549_12_gram1 : Tree 12 := .split 24 0x4265215464b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2 1 2 (81982066613649) box17549_12_gram2 box17549_12_gram3
theorem box17549_12_gram1_checked : box17549_12_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_12_gram1_run box17549_12_gram1_left_eq box17549_12_gram1_right_eq box17549_12_gram2_checked box17549_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
