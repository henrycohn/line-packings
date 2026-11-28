module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds

/-! # Gram checks for row 21980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21980_12_gram34_run : box21980_12_gram33_left.bind (run row21980Orientation.signs 0 0x0) = box21980_12_gram33_left :=
  run_from_zero row21980Orientation.signs 0 box21980_12_gram33_left

private def box21980_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram33_left 0 0 1 2 (98152901341856) false).map Grid.toRows)
private def box21980_12_gram34_left : Option (Grid 12) := box21980_12_gram34_leftRows.map Grid.ofRows
private theorem box21980_12_gram34_left_eq : splitChild? row21980Orientation.signs box21980_12_gram33_left 0 0 1 2 (98152901341856) false = box21980_12_gram34_left := by decide +kernel

private def box21980_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram33_left 0 0 1 2 (98152901341856) true).map Grid.toRows)
private def box21980_12_gram34_right : Option (Grid 12) := box21980_12_gram34_rightRows.map Grid.ofRows
private theorem box21980_12_gram34_right_eq : splitChild? row21980Orientation.signs box21980_12_gram33_left 0 0 1 2 (98152901341856) true = box21980_12_gram34_right := by decide +kernel

private def box21980_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram34_left.bind (run row21980Orientation.signs 6 0x63727385a132542153213210))).map Grid.toRows)
private def box21980_12_gram35_run0 : Option (Grid 12) := box21980_12_gram35_run0Rows.map Grid.ofRows
private theorem box21980_12_gram35_run0_eq : (box21980_12_gram34_left.bind (run row21980Orientation.signs 6 0x63727385a132542153213210)) = box21980_12_gram35_run0 := by decide +kernel

private theorem box21980_12_gram35_run : box21980_12_gram34_left.bind (run row21980Orientation.signs 6 0x63727385a132542153213210) = box21980_12_gram35_run0 :=
  box21980_12_gram35_run0_eq

private def box21980_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram35_run0 0 0 1 6 (-114350881166656) false).map Grid.toRows)
private def box21980_12_gram35_left : Option (Grid 12) := box21980_12_gram35_leftRows.map Grid.ofRows
private theorem box21980_12_gram35_left_eq : splitChild? row21980Orientation.signs box21980_12_gram35_run0 0 0 1 6 (-114350881166656) false = box21980_12_gram35_left := by decide +kernel

private def box21980_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram35_run0 0 0 1 6 (-114350881166656) true).map Grid.toRows)
private def box21980_12_gram35_right : Option (Grid 12) := box21980_12_gram35_rightRows.map Grid.ofRows
private theorem box21980_12_gram35_right_eq : splitChild? row21980Orientation.signs box21980_12_gram35_run0 0 0 1 6 (-114350881166656) true = box21980_12_gram35_right := by decide +kernel

private def box21980_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram35_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_12_gram36_run0 : Option (Grid 12) := box21980_12_gram36_run0Rows.map Grid.ofRows
private theorem box21980_12_gram36_run0_eq : (box21980_12_gram35_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_12_gram36_run0 := by decide +kernel

private theorem box21980_12_gram36_run : box21980_12_gram35_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_12_gram36_run0 :=
  box21980_12_gram36_run0_eq

def box21980_12_gram36 : Tree 12 := .close 1 0x6021
private theorem box21980_12_gram36_checked : box21980_12_gram36.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram36_run (by decide +kernel)

private def box21980_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram35_right.bind (run row21980Orientation.signs 7 0xb641b4a5b1a5a165546160316521))).map Grid.toRows)
private def box21980_12_gram37_run0 : Option (Grid 12) := box21980_12_gram37_run0Rows.map Grid.ofRows
private theorem box21980_12_gram37_run0_eq : (box21980_12_gram35_right.bind (run row21980Orientation.signs 7 0xb641b4a5b1a5a165546160316521)) = box21980_12_gram37_run0 := by decide +kernel

private theorem box21980_12_gram37_run : box21980_12_gram35_right.bind (run row21980Orientation.signs 7 0xb641b4a5b1a5a165546160316521) = box21980_12_gram37_run0 :=
  box21980_12_gram37_run0_eq

private def box21980_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram37_run0 0 0 1 2 (93177805618394) false).map Grid.toRows)
private def box21980_12_gram37_left : Option (Grid 12) := box21980_12_gram37_leftRows.map Grid.ofRows
private theorem box21980_12_gram37_left_eq : splitChild? row21980Orientation.signs box21980_12_gram37_run0 0 0 1 2 (93177805618394) false = box21980_12_gram37_left := by decide +kernel

private def box21980_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram37_run0 0 0 1 2 (93177805618394) true).map Grid.toRows)
private def box21980_12_gram37_right : Option (Grid 12) := box21980_12_gram37_rightRows.map Grid.ofRows
private theorem box21980_12_gram37_right_eq : splitChild? row21980Orientation.signs box21980_12_gram37_run0 0 0 1 2 (93177805618394) true = box21980_12_gram37_right := by decide +kernel

private def box21980_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram37_left.bind (run row21980Orientation.signs 32 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b35265324361b251b64160319460923063b9b1a5a1659043b35265324361b251b64160314321946063b9b4a5b1a5b352a152a1324261b251405154216321532150213210))).map Grid.toRows)
private def box21980_12_gram38_run0 : Option (Grid 12) := box21980_12_gram38_run0Rows.map Grid.ofRows
private theorem box21980_12_gram38_run0_eq : (box21980_12_gram37_left.bind (run row21980Orientation.signs 32 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b35265324361b251b64160319460923063b9b1a5a1659043b35265324361b251b64160314321946063b9b4a5b1a5b352a152a1324261b251405154216321532150213210)) = box21980_12_gram38_run0 := by decide +kernel

private def box21980_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram38_run0.bind (run row21980Orientation.signs 32 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b3526532))).map Grid.toRows)
private def box21980_12_gram38_run32 : Option (Grid 12) := box21980_12_gram38_run32Rows.map Grid.ofRows
private theorem box21980_12_gram38_run32_eq : (box21980_12_gram38_run0.bind (run row21980Orientation.signs 32 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b3526532)) = box21980_12_gram38_run32 := by decide +kernel

private def box21980_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram38_run32.bind (run row21980Orientation.signs 21 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b35265324361))).map Grid.toRows)
private def box21980_12_gram38_run64 : Option (Grid 12) := box21980_12_gram38_run64Rows.map Grid.ofRows
private theorem box21980_12_gram38_run64_eq : (box21980_12_gram38_run32.bind (run row21980Orientation.signs 21 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b35265324361)) = box21980_12_gram38_run64 := by decide +kernel

private theorem box21980_12_gram38_run : box21980_12_gram37_left.bind (run row21980Orientation.signs 85 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b35265324361b251b64160319460923063b9b1a5a1659043b35265324361b251b64160314321946063b9b4a5b1a5b352a152a1324261b251405154216321532150213210) = box21980_12_gram38_run64 :=
  run_from_eq row21980Orientation.signs 32 53 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b35265324361b251b64160319460923063b9b1a5a1659043b35265324361b251b64160314321946063b9b4a5b1a5b352a152a1324261b251405154216321532150213210 box21980_12_gram38_run0_eq (run_from_eq row21980Orientation.signs 32 21 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b3526532 box21980_12_gram38_run32_eq (box21980_12_gram38_run64_eq))

def box21980_12_gram38 : Tree 12 := .close 85 0x61b9b1a5a165a1b4b164a16491636532b690b4909460b64063b9a6b5b4a5b065b0949043b352653243614051b6415431603194b0b690b490946063b9b296b4a5b065b09492439043b35243614051b6415431b690946063b9b296b1a5a165b065b69392639043b35265324361b251b64160319460923063b9b1a5a1659043b35265324361b251b64160314321946063b9b4a5b1a5b352a152a1324261b251405154216321532150213210
private theorem box21980_12_gram38_checked : box21980_12_gram38.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram38_run (by decide +kernel)

private def box21980_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram37_right.bind (run row21980Orientation.signs 12 0x61b9b1a5a165b69391636372b352b2516521632153213210))).map Grid.toRows)
private def box21980_12_gram39_run0 : Option (Grid 12) := box21980_12_gram39_run0Rows.map Grid.ofRows
private theorem box21980_12_gram39_run0_eq : (box21980_12_gram37_right.bind (run row21980Orientation.signs 12 0x61b9b1a5a165b69391636372b352b2516521632153213210)) = box21980_12_gram39_run0 := by decide +kernel

private theorem box21980_12_gram39_run : box21980_12_gram37_right.bind (run row21980Orientation.signs 12 0x61b9b1a5a165b69391636372b352b2516521632153213210) = box21980_12_gram39_run0 :=
  box21980_12_gram39_run0_eq

def box21980_12_gram39 : Tree 12 := .close 12 0x61b9b1a5a165b69391636372b352b2516521632153213210
private theorem box21980_12_gram39_checked : box21980_12_gram39.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram39_run (by decide +kernel)

def box21980_12_gram37 : Tree 12 := .split 7 0xb641b4a5b1a5a165546160316521 1 2 (93177805618394) box21980_12_gram38 box21980_12_gram39
private theorem box21980_12_gram37_checked : box21980_12_gram37.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram37_run box21980_12_gram37_left_eq box21980_12_gram37_right_eq box21980_12_gram38_checked box21980_12_gram39_checked

def box21980_12_gram35 : Tree 12 := .split 6 0x63727385a132542153213210 1 6 (-114350881166656) box21980_12_gram36 box21980_12_gram37
private theorem box21980_12_gram35_checked : box21980_12_gram35.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram35_run box21980_12_gram35_left_eq box21980_12_gram35_right_eq box21980_12_gram36_checked box21980_12_gram37_checked

private def box21980_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram34_right.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_12_gram40_run0 : Option (Grid 12) := box21980_12_gram40_run0Rows.map Grid.ofRows
private theorem box21980_12_gram40_run0_eq : (box21980_12_gram34_right.bind (run row21980Orientation.signs 1 0x6021)) = box21980_12_gram40_run0 := by decide +kernel

private theorem box21980_12_gram40_run : box21980_12_gram34_right.bind (run row21980Orientation.signs 1 0x6021) = box21980_12_gram40_run0 :=
  box21980_12_gram40_run0_eq

def box21980_12_gram40 : Tree 12 := .close 1 0x6021
private theorem box21980_12_gram40_checked : box21980_12_gram40.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram40_run (by decide +kernel)

def box21980_12_gram34 : Tree 12 := .split 0 0x0 1 2 (98152901341856) box21980_12_gram35 box21980_12_gram40
theorem box21980_12_gram34_checked : box21980_12_gram34.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram34_run box21980_12_gram34_left_eq box21980_12_gram34_right_eq box21980_12_gram35_checked box21980_12_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
