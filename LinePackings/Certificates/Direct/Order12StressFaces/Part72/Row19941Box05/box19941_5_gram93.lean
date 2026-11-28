module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram67_right.bind (run row19941Orientation.signs 32 0x74ba75b4b174b4715471b74174ba75b4b174b4715471b74174ba75b4b174b4715471b74174bab174b471b74174ba75b4b4715471b74174ba75b4b471b74174bab74174bab74174bab74174bab74174bab74174ba54b1))).map Grid.toRows)
private def box19941_5_gram93_run0 : Option (Grid 12) := box19941_5_gram93_run0Rows.map Grid.ofRows
private theorem box19941_5_gram93_run0_eq : (box19941_5_gram67_right.bind (run row19941Orientation.signs 32 0x74ba75b4b174b4715471b74174ba75b4b174b4715471b74174ba75b4b174b4715471b74174bab174b471b74174ba75b4b4715471b74174ba75b4b471b74174bab74174bab74174bab74174bab74174bab74174ba54b1)) = box19941_5_gram93_run0 := by decide +kernel

private def box19941_5_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram93_run0.bind (run row19941Orientation.signs 11 0x74ba75b4b174b4715471b74174ba75b4b174b4715471))).map Grid.toRows)
private def box19941_5_gram93_run32 : Option (Grid 12) := box19941_5_gram93_run32Rows.map Grid.ofRows
private theorem box19941_5_gram93_run32_eq : (box19941_5_gram93_run0.bind (run row19941Orientation.signs 11 0x74ba75b4b174b4715471b74174ba75b4b174b4715471)) = box19941_5_gram93_run32 := by decide +kernel

private theorem box19941_5_gram93_run : box19941_5_gram67_right.bind (run row19941Orientation.signs 43 0x74ba75b4b174b4715471b74174ba75b4b174b4715471b74174ba75b4b174b4715471b74174bab174b471b74174ba75b4b4715471b74174ba75b4b471b74174bab74174bab74174bab74174bab74174bab74174ba54b1) = box19941_5_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x74ba75b4b174b4715471b74174ba75b4b174b4715471b74174ba75b4b174b4715471b74174bab174b471b74174ba75b4b4715471b74174ba75b4b471b74174bab74174bab74174bab74174bab74174bab74174ba54b1 box19941_5_gram93_run0_eq (box19941_5_gram93_run32_eq)

private def box19941_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram93_run32 0 0 3 11 (-140898190396797) false).map Grid.toRows)
private def box19941_5_gram93_left : Option (Grid 12) := box19941_5_gram93_leftRows.map Grid.ofRows
private theorem box19941_5_gram93_left_eq : splitChild? row19941Orientation.signs box19941_5_gram93_run32 0 0 3 11 (-140898190396797) false = box19941_5_gram93_left := by decide +kernel

private def box19941_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram93_run32 0 0 3 11 (-140898190396797) true).map Grid.toRows)
private def box19941_5_gram93_right : Option (Grid 12) := box19941_5_gram93_rightRows.map Grid.ofRows
private theorem box19941_5_gram93_right_eq : splitChild? row19941Orientation.signs box19941_5_gram93_run32 0 0 3 11 (-140898190396797) true = box19941_5_gram93_right := by decide +kernel

private def box19941_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram93_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram94_run0 : Option (Grid 12) := box19941_5_gram94_run0Rows.map Grid.ofRows
private theorem box19941_5_gram94_run0_eq : (box19941_5_gram93_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram94_run0 := by decide +kernel

private theorem box19941_5_gram94_run : box19941_5_gram93_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram94_run0 :=
  box19941_5_gram94_run0_eq

def box19941_5_gram94 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram94_checked : box19941_5_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram94_run (by decide +kernel)

private def box19941_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram93_right.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba637575b471b4b174653254b1b4715471b74174ba637575b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b741))).map Grid.toRows)
private def box19941_5_gram95_run0 : Option (Grid 12) := box19941_5_gram95_run0Rows.map Grid.ofRows
private theorem box19941_5_gram95_run0_eq : (box19941_5_gram93_right.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba637575b471b4b174653254b1b4715471b74174ba637575b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b741)) = box19941_5_gram95_run0 := by decide +kernel

private def box19941_5_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram95_run0.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba6375))).map Grid.toRows)
private def box19941_5_gram95_run32 : Option (Grid 12) := box19941_5_gram95_run32Rows.map Grid.ofRows
private theorem box19941_5_gram95_run32_eq : (box19941_5_gram95_run0.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba6375)) = box19941_5_gram95_run32 := by decide +kernel

private def box19941_5_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram95_run32.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471))).map Grid.toRows)
private def box19941_5_gram95_run64 : Option (Grid 12) := box19941_5_gram95_run64Rows.map Grid.ofRows
private theorem box19941_5_gram95_run64_eq : (box19941_5_gram95_run32.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471)) = box19941_5_gram95_run64 := by decide +kernel

private def box19941_5_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram95_run64.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a7))).map Grid.toRows)
private def box19941_5_gram95_run96 : Option (Grid 12) := box19941_5_gram95_run96Rows.map Grid.ofRows
private theorem box19941_5_gram95_run96_eq : (box19941_5_gram95_run64.bind (run row19941Orientation.signs 32 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a7)) = box19941_5_gram95_run96 := by decide +kernel

private def box19941_5_gram95_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram95_run96.bind (run row19941Orientation.signs 3 0x74ba54bab6a7))).map Grid.toRows)
private def box19941_5_gram95_run128 : Option (Grid 12) := box19941_5_gram95_run128Rows.map Grid.ofRows
private theorem box19941_5_gram95_run128_eq : (box19941_5_gram95_run96.bind (run row19941Orientation.signs 3 0x74ba54bab6a7)) = box19941_5_gram95_run128 := by decide +kernel

private theorem box19941_5_gram95_run : box19941_5_gram93_right.bind (run row19941Orientation.signs 131 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba637575b471b4b174653254b1b4715471b74174ba637575b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b741) = box19941_5_gram95_run128 :=
  run_from_eq row19941Orientation.signs 32 99 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba637575b471b4b174653254b1b4715471b74174ba637575b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b741 box19941_5_gram95_run0_eq (run_from_eq row19941Orientation.signs 32 67 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba6375 box19941_5_gram95_run32_eq (run_from_eq row19941Orientation.signs 32 35 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471 box19941_5_gram95_run64_eq (run_from_eq row19941Orientation.signs 32 3 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a7 box19941_5_gram95_run96_eq (box19941_5_gram95_run128_eq))))

private def box19941_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram95_run128 0 0 1 11 (88650309090182) false).map Grid.toRows)
private def box19941_5_gram95_left : Option (Grid 12) := box19941_5_gram95_leftRows.map Grid.ofRows
private theorem box19941_5_gram95_left_eq : splitChild? row19941Orientation.signs box19941_5_gram95_run128 0 0 1 11 (88650309090182) false = box19941_5_gram95_left := by decide +kernel

private def box19941_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram95_run128 0 0 1 11 (88650309090182) true).map Grid.toRows)
private def box19941_5_gram95_right : Option (Grid 12) := box19941_5_gram95_rightRows.map Grid.ofRows
private theorem box19941_5_gram95_right_eq : splitChild? row19941Orientation.signs box19941_5_gram95_run128 0 0 1 11 (88650309090182) true = box19941_5_gram95_right := by decide +kernel

private def box19941_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram95_left.bind (run row19941Orientation.signs 3 0xb7a474b1b471))).map Grid.toRows)
private def box19941_5_gram96_run0 : Option (Grid 12) := box19941_5_gram96_run0Rows.map Grid.ofRows
private theorem box19941_5_gram96_run0_eq : (box19941_5_gram95_left.bind (run row19941Orientation.signs 3 0xb7a474b1b471)) = box19941_5_gram96_run0 := by decide +kernel

private theorem box19941_5_gram96_run : box19941_5_gram95_left.bind (run row19941Orientation.signs 3 0xb7a474b1b471) = box19941_5_gram96_run0 :=
  box19941_5_gram96_run0_eq

def box19941_5_gram96 : Tree 12 := .close 3 0xb7a474b1b471
private theorem box19941_5_gram96_checked : box19941_5_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram95_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram96_run (by decide +kernel)

private def box19941_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram95_right.bind (run row19941Orientation.signs 26 0xa691a971a671a961974171ba97a691a6a19661b5a67575b4a1b461b491a4a9749174a964b6546532a5b164b154b1b471b6517541))).map Grid.toRows)
private def box19941_5_gram97_run0 : Option (Grid 12) := box19941_5_gram97_run0Rows.map Grid.ofRows
private theorem box19941_5_gram97_run0_eq : (box19941_5_gram95_right.bind (run row19941Orientation.signs 26 0xa691a971a671a961974171ba97a691a6a19661b5a67575b4a1b461b491a4a9749174a964b6546532a5b164b154b1b471b6517541)) = box19941_5_gram97_run0 := by decide +kernel

private theorem box19941_5_gram97_run : box19941_5_gram95_right.bind (run row19941Orientation.signs 26 0xa691a971a671a961974171ba97a691a6a19661b5a67575b4a1b461b491a4a9749174a964b6546532a5b164b154b1b471b6517541) = box19941_5_gram97_run0 :=
  box19941_5_gram97_run0_eq

def box19941_5_gram97 : Tree 12 := .close 26 0xa691a971a671a961974171ba97a691a6a19661b5a67575b4a1b461b491a4a9749174a964b6546532a5b164b154b1b471b6517541
private theorem box19941_5_gram97_checked : box19941_5_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram97_run (by decide +kernel)

def box19941_5_gram95 : Tree 12 := .split 131 0x74ba54bab6a797a6a576a176637575b461b4a974b674a674a96461526532b4715471b74174ba54baa57664b5637575b4a1b4b674b174a6536532b4715471b74174baa3b7b6a764b56375a5b475b471b4653254b1b4715471b74174bab6a7637575b4b174a653653254b1b4715471b74174baa3b7637575b471b491a4b174653254b1b4715471b74174ba6375a5b475b4b1746532b4715471b74174ba637575b4a974b174653254b1b4715471b74174ba637575b4a1b4b174653254b1b4715471b74174ba637575b471b4b174653254b1b4715471b74174ba637575b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b74174ba75b471b4b17454b1b4715471b741 1 11 (88650309090182) box19941_5_gram96 box19941_5_gram97
private theorem box19941_5_gram95_checked : box19941_5_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram93_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram95_run box19941_5_gram95_left_eq box19941_5_gram95_right_eq box19941_5_gram96_checked box19941_5_gram97_checked

def box19941_5_gram93 : Tree 12 := .split 43 0x74ba75b4b174b4715471b74174ba75b4b174b4715471b74174ba75b4b174b4715471b74174bab174b471b74174ba75b4b4715471b74174ba75b4b471b74174bab74174bab74174bab74174bab74174bab74174ba54b1 3 11 (-140898190396797) box19941_5_gram94 box19941_5_gram95
theorem box19941_5_gram93_checked : box19941_5_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram93_run box19941_5_gram93_left_eq box19941_5_gram93_right_eq box19941_5_gram94_checked box19941_5_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
