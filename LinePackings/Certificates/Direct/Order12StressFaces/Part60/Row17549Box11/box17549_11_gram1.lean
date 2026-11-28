module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.Bounds

/-! # Gram checks for row 17549 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram0_left.bind (run row17549Orientation.signs 13 0x2154426564b26452426564b26452426564b26452426564b24265))).map Grid.toRows)
private def box17549_11_gram1_run0 : Option (Grid 12) := box17549_11_gram1_run0Rows.map Grid.ofRows
private theorem box17549_11_gram1_run0_eq : (box17549_11_gram0_left.bind (run row17549Orientation.signs 13 0x2154426564b26452426564b26452426564b26452426564b24265)) = box17549_11_gram1_run0 := by decide +kernel

private theorem box17549_11_gram1_run : box17549_11_gram0_left.bind (run row17549Orientation.signs 13 0x2154426564b26452426564b26452426564b26452426564b24265) = box17549_11_gram1_run0 :=
  box17549_11_gram1_run0_eq

private def box17549_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram1_run0 0 0 1 2 (80672418351755) false).map Grid.toRows)
private def box17549_11_gram1_left : Option (Grid 12) := box17549_11_gram1_leftRows.map Grid.ofRows
private theorem box17549_11_gram1_left_eq : splitChild? row17549Orientation.signs box17549_11_gram1_run0 0 0 1 2 (80672418351755) false = box17549_11_gram1_left := by decide +kernel

private def box17549_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram1_run0 0 0 1 2 (80672418351755) true).map Grid.toRows)
private def box17549_11_gram1_right : Option (Grid 12) := box17549_11_gram1_rightRows.map Grid.ofRows
private theorem box17549_11_gram1_right_eq : splitChild? row17549Orientation.signs box17549_11_gram1_run0 0 0 1 2 (80672418351755) true = box17549_11_gram1_right := by decide +kernel

private def box17549_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram1_left.bind (run row17549Orientation.signs 32 0x216561b251b2b562b152b261b25121b021b651b2b062b15261526052b261b06150414031b52143215021324021b54265b15464b261b251b2b562516264526152b2614031b5214321402121b6426564b261b2645261523241))).map Grid.toRows)
private def box17549_11_gram2_run0 : Option (Grid 12) := box17549_11_gram2_run0Rows.map Grid.ofRows
private theorem box17549_11_gram2_run0_eq : (box17549_11_gram1_left.bind (run row17549Orientation.signs 32 0x216561b251b2b562b152b261b25121b021b651b2b062b15261526052b261b06150414031b52143215021324021b54265b15464b261b251b2b562516264526152b2614031b5214321402121b6426564b261b2645261523241)) = box17549_11_gram2_run0 := by decide +kernel

private def box17549_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram2_run0.bind (run row17549Orientation.signs 12 0x216561b251b2b562b152b261b25121b021b651b2b062b152))).map Grid.toRows)
private def box17549_11_gram2_run32 : Option (Grid 12) := box17549_11_gram2_run32Rows.map Grid.ofRows
private theorem box17549_11_gram2_run32_eq : (box17549_11_gram2_run0.bind (run row17549Orientation.signs 12 0x216561b251b2b562b152b261b25121b021b651b2b062b152)) = box17549_11_gram2_run32 := by decide +kernel

private theorem box17549_11_gram2_run : box17549_11_gram1_left.bind (run row17549Orientation.signs 44 0x216561b251b2b562b152b261b25121b021b651b2b062b15261526052b261b06150414031b52143215021324021b54265b15464b261b251b2b562516264526152b2614031b5214321402121b6426564b261b2645261523241) = box17549_11_gram2_run32 :=
  run_from_eq row17549Orientation.signs 32 12 0x216561b251b2b562b152b261b25121b021b651b2b062b15261526052b261b06150414031b52143215021324021b54265b15464b261b251b2b562516264526152b2614031b5214321402121b6426564b261b2645261523241 box17549_11_gram2_run0_eq (box17549_11_gram2_run32_eq)

def box17549_11_gram2 : Tree 12 := .close 44 0x216561b251b2b562b152b261b25121b021b651b2b062b15261526052b261b06150414031b52143215021324021b54265b15464b261b251b2b562516264526152b2614031b5214321402121b6426564b261b2645261523241
private theorem box17549_11_gram2_checked : box17549_11_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_11_gram2_run (by decide +kernel)

private def box17549_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram1_right.bind (run row17549Orientation.signs 4 0x21b6615221303210))).map Grid.toRows)
private def box17549_11_gram3_run0 : Option (Grid 12) := box17549_11_gram3_run0Rows.map Grid.ofRows
private theorem box17549_11_gram3_run0_eq : (box17549_11_gram1_right.bind (run row17549Orientation.signs 4 0x21b6615221303210)) = box17549_11_gram3_run0 := by decide +kernel

private theorem box17549_11_gram3_run : box17549_11_gram1_right.bind (run row17549Orientation.signs 4 0x21b6615221303210) = box17549_11_gram3_run0 :=
  box17549_11_gram3_run0_eq

def box17549_11_gram3 : Tree 12 := .close 4 0x21b6615221303210
private theorem box17549_11_gram3_checked : box17549_11_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_11_gram3_run (by decide +kernel)

def box17549_11_gram1 : Tree 12 := .split 13 0x2154426564b26452426564b26452426564b26452426564b24265 1 2 (80672418351755) box17549_11_gram2 box17549_11_gram3
theorem box17549_11_gram1_checked : box17549_11_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_11_gram1_run box17549_11_gram1_left_eq box17549_11_gram1_right_eq box17549_11_gram2_checked box17549_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
