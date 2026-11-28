module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.Bounds

/-! # Gram checks for row 27029 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram0_right.bind (run row27029Orientation.signs 4 0x867161b5b781b351))).map Grid.toRows)
private def box27029_6_gram34_run0 : Option (Grid 12) := box27029_6_gram34_run0Rows.map Grid.ofRows
private theorem box27029_6_gram34_run0_eq : (box27029_6_gram0_right.bind (run row27029Orientation.signs 4 0x867161b5b781b351)) = box27029_6_gram34_run0 := by decide +kernel

private theorem box27029_6_gram34_run : box27029_6_gram0_right.bind (run row27029Orientation.signs 4 0x867161b5b781b351) = box27029_6_gram34_run0 :=
  box27029_6_gram34_run0_eq

private def box27029_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram34_run0 0 0 3 11 (-78381535070096) false).map Grid.toRows)
private def box27029_6_gram34_left : Option (Grid 12) := box27029_6_gram34_leftRows.map Grid.ofRows
private theorem box27029_6_gram34_left_eq : splitChild? row27029Orientation.signs box27029_6_gram34_run0 0 0 3 11 (-78381535070096) false = box27029_6_gram34_left := by decide +kernel

private def box27029_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram34_run0 0 0 3 11 (-78381535070096) true).map Grid.toRows)
private def box27029_6_gram34_right : Option (Grid 12) := box27029_6_gram34_rightRows.map Grid.ofRows
private theorem box27029_6_gram34_right_eq : splitChild? row27029Orientation.signs box27029_6_gram34_run0 0 0 3 11 (-78381535070096) true = box27029_6_gram34_right := by decide +kernel

private def box27029_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram34_left.bind (run row27029Orientation.signs 27 0xa043a341a431a143a341a4b0b043b431a153b143a341a4b0b4a0a0b4b043a051b431a4b0a153a053b143b043b051b431a3b8b483b153))).map Grid.toRows)
private def box27029_6_gram35_run0 : Option (Grid 12) := box27029_6_gram35_run0Rows.map Grid.ofRows
private theorem box27029_6_gram35_run0_eq : (box27029_6_gram34_left.bind (run row27029Orientation.signs 27 0xa043a341a431a143a341a4b0b043b431a153b143a341a4b0b4a0a0b4b043a051b431a4b0a153a053b143b043b051b431a3b8b483b153)) = box27029_6_gram35_run0 := by decide +kernel

private theorem box27029_6_gram35_run : box27029_6_gram34_left.bind (run row27029Orientation.signs 27 0xa043a341a431a143a341a4b0b043b431a153b143a341a4b0b4a0a0b4b043a051b431a4b0a153a053b143b043b051b431a3b8b483b153) = box27029_6_gram35_run0 :=
  box27029_6_gram35_run0_eq

def box27029_6_gram35 : Tree 12 := .close 27 0xa043a341a431a143a341a4b0b043b431a153b143a341a4b0b4a0a0b4b043a051b431a4b0a153a053b143b043b051b431a3b8b483b153
private theorem box27029_6_gram35_checked : box27029_6_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram35_run (by decide +kernel)

private theorem box27029_6_gram36_run : box27029_6_gram34_right.bind (run row27029Orientation.signs 0 0x0) = box27029_6_gram34_right :=
  run_from_zero row27029Orientation.signs 0 box27029_6_gram34_right

private def box27029_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram34_right 0 0 1 11 (161952312037491) false).map Grid.toRows)
private def box27029_6_gram36_left : Option (Grid 12) := box27029_6_gram36_leftRows.map Grid.ofRows
private theorem box27029_6_gram36_left_eq : splitChild? row27029Orientation.signs box27029_6_gram34_right 0 0 1 11 (161952312037491) false = box27029_6_gram36_left := by decide +kernel

private def box27029_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram34_right 0 0 1 11 (161952312037491) true).map Grid.toRows)
private def box27029_6_gram36_right : Option (Grid 12) := box27029_6_gram36_rightRows.map Grid.ofRows
private theorem box27029_6_gram36_right_eq : splitChild? row27029Orientation.signs box27029_6_gram34_right 0 0 1 11 (161952312037491) true = box27029_6_gram36_right := by decide +kernel

private def box27029_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram36_left.bind (run row27029Orientation.signs 2 0xa1b5b051))).map Grid.toRows)
private def box27029_6_gram37_run0 : Option (Grid 12) := box27029_6_gram37_run0Rows.map Grid.ofRows
private theorem box27029_6_gram37_run0_eq : (box27029_6_gram36_left.bind (run row27029Orientation.signs 2 0xa1b5b051)) = box27029_6_gram37_run0 := by decide +kernel

private theorem box27029_6_gram37_run : box27029_6_gram36_left.bind (run row27029Orientation.signs 2 0xa1b5b051) = box27029_6_gram37_run0 :=
  box27029_6_gram37_run0_eq

private def box27029_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram37_run0 0 0 3 11 (-49222821578037) false).map Grid.toRows)
private def box27029_6_gram37_left : Option (Grid 12) := box27029_6_gram37_leftRows.map Grid.ofRows
private theorem box27029_6_gram37_left_eq : splitChild? row27029Orientation.signs box27029_6_gram37_run0 0 0 3 11 (-49222821578037) false = box27029_6_gram37_left := by decide +kernel

private def box27029_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram37_run0 0 0 3 11 (-49222821578037) true).map Grid.toRows)
private def box27029_6_gram37_right : Option (Grid 12) := box27029_6_gram37_rightRows.map Grid.ofRows
private theorem box27029_6_gram37_right_eq : splitChild? row27029Orientation.signs box27029_6_gram37_run0 0 0 3 11 (-49222821578037) true = box27029_6_gram37_right := by decide +kernel

private def box27029_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram37_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_6_gram38_run0 : Option (Grid 12) := box27029_6_gram38_run0Rows.map Grid.ofRows
private theorem box27029_6_gram38_run0_eq : (box27029_6_gram37_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_6_gram38_run0 := by decide +kernel

private theorem box27029_6_gram38_run : box27029_6_gram37_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_6_gram38_run0 :=
  box27029_6_gram38_run0_eq

private def box27029_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram38_run0 0 0 1 11 (139741500812715) false).map Grid.toRows)
private def box27029_6_gram38_left : Option (Grid 12) := box27029_6_gram38_leftRows.map Grid.ofRows
private theorem box27029_6_gram38_left_eq : splitChild? row27029Orientation.signs box27029_6_gram38_run0 0 0 1 11 (139741500812715) false = box27029_6_gram38_left := by decide +kernel

private def box27029_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram38_run0 0 0 1 11 (139741500812715) true).map Grid.toRows)
private def box27029_6_gram38_right : Option (Grid 12) := box27029_6_gram38_rightRows.map Grid.ofRows
private theorem box27029_6_gram38_right_eq : splitChild? row27029Orientation.signs box27029_6_gram38_run0 0 0 1 11 (139741500812715) true = box27029_6_gram38_right := by decide +kernel

private theorem box27029_6_gram39_run : box27029_6_gram38_left.bind (run row27029Orientation.signs 0 0x0) = box27029_6_gram38_left :=
  run_from_zero row27029Orientation.signs 0 box27029_6_gram38_left

private def box27029_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram38_left 0 0 3 11 (-63802178324067) false).map Grid.toRows)
private def box27029_6_gram39_left : Option (Grid 12) := box27029_6_gram39_leftRows.map Grid.ofRows
private theorem box27029_6_gram39_left_eq : splitChild? row27029Orientation.signs box27029_6_gram38_left 0 0 3 11 (-63802178324067) false = box27029_6_gram39_left := by decide +kernel

private def box27029_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram38_left 0 0 3 11 (-63802178324067) true).map Grid.toRows)
private def box27029_6_gram39_right : Option (Grid 12) := box27029_6_gram39_rightRows.map Grid.ofRows
private theorem box27029_6_gram39_right_eq : splitChild? row27029Orientation.signs box27029_6_gram38_left 0 0 3 11 (-63802178324067) true = box27029_6_gram39_right := by decide +kernel

private def box27029_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram39_left.bind (run row27029Orientation.signs 20 0xa4b3a153b451a3415410a4b3a153a341a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_6_gram40_run0 : Option (Grid 12) := box27029_6_gram40_run0Rows.map Grid.ofRows
private theorem box27029_6_gram40_run0_eq : (box27029_6_gram39_left.bind (run row27029Orientation.signs 20 0xa4b3a153b451a3415410a4b3a153a341a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431)) = box27029_6_gram40_run0 := by decide +kernel

private theorem box27029_6_gram40_run : box27029_6_gram39_left.bind (run row27029Orientation.signs 20 0xa4b3a153b451a3415410a4b3a153a341a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431) = box27029_6_gram40_run0 :=
  box27029_6_gram40_run0_eq

private def box27029_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram40_run0 0 0 1 11 (128636095200327) false).map Grid.toRows)
private def box27029_6_gram40_left : Option (Grid 12) := box27029_6_gram40_leftRows.map Grid.ofRows
private theorem box27029_6_gram40_left_eq : splitChild? row27029Orientation.signs box27029_6_gram40_run0 0 0 1 11 (128636095200327) false = box27029_6_gram40_left := by decide +kernel

private def box27029_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram40_run0 0 0 1 11 (128636095200327) true).map Grid.toRows)
private def box27029_6_gram40_right : Option (Grid 12) := box27029_6_gram40_rightRows.map Grid.ofRows
private theorem box27029_6_gram40_right_eq : splitChild? row27029Orientation.signs box27029_6_gram40_run0 0 0 1 11 (128636095200327) true = box27029_6_gram40_right := by decide +kernel

private def box27029_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram40_left.bind (run row27029Orientation.signs 5 0x73b873b5b7a5ba43b451))).map Grid.toRows)
private def box27029_6_gram41_run0 : Option (Grid 12) := box27029_6_gram41_run0Rows.map Grid.ofRows
private theorem box27029_6_gram41_run0_eq : (box27029_6_gram40_left.bind (run row27029Orientation.signs 5 0x73b873b5b7a5ba43b451)) = box27029_6_gram41_run0 := by decide +kernel

private theorem box27029_6_gram41_run : box27029_6_gram40_left.bind (run row27029Orientation.signs 5 0x73b873b5b7a5ba43b451) = box27029_6_gram41_run0 :=
  box27029_6_gram41_run0_eq

def box27029_6_gram41 : Tree 12 := .close 5 0x73b873b5b7a5ba43b451
private theorem box27029_6_gram41_checked : box27029_6_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram41_run (by decide +kernel)

private def box27029_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram40_right.bind (run row27029Orientation.signs 4 0xba43b451a341b431))).map Grid.toRows)
private def box27029_6_gram42_run0 : Option (Grid 12) := box27029_6_gram42_run0Rows.map Grid.ofRows
private theorem box27029_6_gram42_run0_eq : (box27029_6_gram40_right.bind (run row27029Orientation.signs 4 0xba43b451a341b431)) = box27029_6_gram42_run0 := by decide +kernel

private theorem box27029_6_gram42_run : box27029_6_gram40_right.bind (run row27029Orientation.signs 4 0xba43b451a341b431) = box27029_6_gram42_run0 :=
  box27029_6_gram42_run0_eq

def box27029_6_gram42 : Tree 12 := .close 4 0xba43b451a341b431
private theorem box27029_6_gram42_checked : box27029_6_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram42_run (by decide +kernel)

def box27029_6_gram40 : Tree 12 := .split 20 0xa4b3a153b451a3415410a4b3a153a341a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431 1 11 (128636095200327) box27029_6_gram41 box27029_6_gram42
private theorem box27029_6_gram40_checked : box27029_6_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram40_run box27029_6_gram40_left_eq box27029_6_gram40_right_eq box27029_6_gram41_checked box27029_6_gram42_checked

private def box27029_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram39_right.bind (run row27029Orientation.signs 4 0xb053b451b043b431))).map Grid.toRows)
private def box27029_6_gram43_run0 : Option (Grid 12) := box27029_6_gram43_run0Rows.map Grid.ofRows
private theorem box27029_6_gram43_run0_eq : (box27029_6_gram39_right.bind (run row27029Orientation.signs 4 0xb053b451b043b431)) = box27029_6_gram43_run0 := by decide +kernel

private theorem box27029_6_gram43_run : box27029_6_gram39_right.bind (run row27029Orientation.signs 4 0xb053b451b043b431) = box27029_6_gram43_run0 :=
  box27029_6_gram43_run0_eq

private def box27029_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram43_run0 0 0 1 11 (128636095200327) false).map Grid.toRows)
private def box27029_6_gram43_left : Option (Grid 12) := box27029_6_gram43_leftRows.map Grid.ofRows
private theorem box27029_6_gram43_left_eq : splitChild? row27029Orientation.signs box27029_6_gram43_run0 0 0 1 11 (128636095200327) false = box27029_6_gram43_left := by decide +kernel

private def box27029_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram43_run0 0 0 1 11 (128636095200327) true).map Grid.toRows)
private def box27029_6_gram43_right : Option (Grid 12) := box27029_6_gram43_rightRows.map Grid.ofRows
private theorem box27029_6_gram43_right_eq : splitChild? row27029Orientation.signs box27029_6_gram43_run0 0 0 1 11 (128636095200327) true = box27029_6_gram43_right := by decide +kernel

private def box27029_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram43_left.bind (run row27029Orientation.signs 21 0x3194935292b6b9a495a4a4b354b3b4a3ba53a3b8a3b4b253a3413250a4b884b353b150b1b431b031b410))).map Grid.toRows)
private def box27029_6_gram44_run0 : Option (Grid 12) := box27029_6_gram44_run0Rows.map Grid.ofRows
private theorem box27029_6_gram44_run0_eq : (box27029_6_gram43_left.bind (run row27029Orientation.signs 21 0x3194935292b6b9a495a4a4b354b3b4a3ba53a3b8a3b4b253a3413250a4b884b353b150b1b431b031b410)) = box27029_6_gram44_run0 := by decide +kernel

private theorem box27029_6_gram44_run : box27029_6_gram43_left.bind (run row27029Orientation.signs 21 0x3194935292b6b9a495a4a4b354b3b4a3ba53a3b8a3b4b253a3413250a4b884b353b150b1b431b031b410) = box27029_6_gram44_run0 :=
  box27029_6_gram44_run0_eq

def box27029_6_gram44 : Tree 12 := .close 21 0x3194935292b6b9a495a4a4b354b3b4a3ba53a3b8a3b4b253a3413250a4b884b353b150b1b431b031b410
private theorem box27029_6_gram44_checked : box27029_6_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram44_run (by decide +kernel)

private def box27029_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram43_right.bind (run row27029Orientation.signs 3 0xb451541050b1))).map Grid.toRows)
private def box27029_6_gram45_run0 : Option (Grid 12) := box27029_6_gram45_run0Rows.map Grid.ofRows
private theorem box27029_6_gram45_run0_eq : (box27029_6_gram43_right.bind (run row27029Orientation.signs 3 0xb451541050b1)) = box27029_6_gram45_run0 := by decide +kernel

private theorem box27029_6_gram45_run : box27029_6_gram43_right.bind (run row27029Orientation.signs 3 0xb451541050b1) = box27029_6_gram45_run0 :=
  box27029_6_gram45_run0_eq

private def box27029_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram45_run0 0 0 3 11 (-56512499951052) false).map Grid.toRows)
private def box27029_6_gram45_left : Option (Grid 12) := box27029_6_gram45_leftRows.map Grid.ofRows
private theorem box27029_6_gram45_left_eq : splitChild? row27029Orientation.signs box27029_6_gram45_run0 0 0 3 11 (-56512499951052) false = box27029_6_gram45_left := by decide +kernel

private def box27029_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram45_run0 0 0 3 11 (-56512499951052) true).map Grid.toRows)
private def box27029_6_gram45_right : Option (Grid 12) := box27029_6_gram45_rightRows.map Grid.ofRows
private theorem box27029_6_gram45_right_eq : splitChild? row27029Orientation.signs box27029_6_gram45_run0 0 0 3 11 (-56512499951052) true = box27029_6_gram45_right := by decide +kernel

private def box27029_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram45_left.bind (run row27029Orientation.signs 10 0xb3a5a3b4a4b3ba43b451a4b8a3b884b354b3b431))).map Grid.toRows)
private def box27029_6_gram46_run0 : Option (Grid 12) := box27029_6_gram46_run0Rows.map Grid.ofRows
private theorem box27029_6_gram46_run0_eq : (box27029_6_gram45_left.bind (run row27029Orientation.signs 10 0xb3a5a3b4a4b3ba43b451a4b8a3b884b354b3b431)) = box27029_6_gram46_run0 := by decide +kernel

private theorem box27029_6_gram46_run : box27029_6_gram45_left.bind (run row27029Orientation.signs 10 0xb3a5a3b4a4b3ba43b451a4b8a3b884b354b3b431) = box27029_6_gram46_run0 :=
  box27029_6_gram46_run0_eq

def box27029_6_gram46 : Tree 12 := .close 10 0xb3a5a3b4a4b3ba43b451a4b8a3b884b354b3b431
private theorem box27029_6_gram46_checked : box27029_6_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram46_run (by decide +kernel)

private def box27029_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram45_right.bind (run row27029Orientation.signs 8 0xba83ba43a3b8a3b4a341a4b884b3b431))).map Grid.toRows)
private def box27029_6_gram47_run0 : Option (Grid 12) := box27029_6_gram47_run0Rows.map Grid.ofRows
private theorem box27029_6_gram47_run0_eq : (box27029_6_gram45_right.bind (run row27029Orientation.signs 8 0xba83ba43a3b8a3b4a341a4b884b3b431)) = box27029_6_gram47_run0 := by decide +kernel

private theorem box27029_6_gram47_run : box27029_6_gram45_right.bind (run row27029Orientation.signs 8 0xba83ba43a3b8a3b4a341a4b884b3b431) = box27029_6_gram47_run0 :=
  box27029_6_gram47_run0_eq

def box27029_6_gram47 : Tree 12 := .close 8 0xba83ba43a3b8a3b4a341a4b884b3b431
private theorem box27029_6_gram47_checked : box27029_6_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram47_run (by decide +kernel)

def box27029_6_gram45 : Tree 12 := .split 3 0xb451541050b1 3 11 (-56512499951052) box27029_6_gram46 box27029_6_gram47
private theorem box27029_6_gram45_checked : box27029_6_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram45_run box27029_6_gram45_left_eq box27029_6_gram45_right_eq box27029_6_gram46_checked box27029_6_gram47_checked

def box27029_6_gram43 : Tree 12 := .split 4 0xb053b451b043b431 1 11 (128636095200327) box27029_6_gram44 box27029_6_gram45
private theorem box27029_6_gram43_checked : box27029_6_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram43_run box27029_6_gram43_left_eq box27029_6_gram43_right_eq box27029_6_gram44_checked box27029_6_gram45_checked

def box27029_6_gram39 : Tree 12 := .split 0 0x0 3 11 (-63802178324067) box27029_6_gram40 box27029_6_gram43
private theorem box27029_6_gram39_checked : box27029_6_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram39_run box27029_6_gram39_left_eq box27029_6_gram39_right_eq box27029_6_gram40_checked box27029_6_gram43_checked

private def box27029_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram38_right.bind (run row27029Orientation.signs 32 0xa043a0727041703174baa3b874a5ba75a3b4a0b4a4b3b783a253b3a873a5a3b4a4b3a3b8a372a253a3413250a4b8a17584b3b451541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_6_gram48_run0 : Option (Grid 12) := box27029_6_gram48_run0Rows.map Grid.ofRows
private theorem box27029_6_gram48_run0_eq : (box27029_6_gram38_right.bind (run row27029Orientation.signs 32 0xa043a0727041703174baa3b874a5ba75a3b4a0b4a4b3b783a253b3a873a5a3b4a4b3a3b8a372a253a3413250a4b8a17584b3b451541073b871b550b1b781b051b431b031)) = box27029_6_gram48_run0 := by decide +kernel

private def box27029_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram48_run0.bind (run row27029Orientation.signs 2 0xa043a072))).map Grid.toRows)
private def box27029_6_gram48_run32 : Option (Grid 12) := box27029_6_gram48_run32Rows.map Grid.ofRows
private theorem box27029_6_gram48_run32_eq : (box27029_6_gram48_run0.bind (run row27029Orientation.signs 2 0xa043a072)) = box27029_6_gram48_run32 := by decide +kernel

private theorem box27029_6_gram48_run : box27029_6_gram38_right.bind (run row27029Orientation.signs 34 0xa043a0727041703174baa3b874a5ba75a3b4a0b4a4b3b783a253b3a873a5a3b4a4b3a3b8a372a253a3413250a4b8a17584b3b451541073b871b550b1b781b051b431b031) = box27029_6_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xa043a0727041703174baa3b874a5ba75a3b4a0b4a4b3b783a253b3a873a5a3b4a4b3a3b8a372a253a3413250a4b8a17584b3b451541073b871b550b1b781b051b431b031 box27029_6_gram48_run0_eq (box27029_6_gram48_run32_eq)

def box27029_6_gram48 : Tree 12 := .close 34 0xa043a0727041703174baa3b874a5ba75a3b4a0b4a4b3b783a253b3a873a5a3b4a4b3a3b8a372a253a3413250a4b8a17584b3b451541073b871b550b1b781b051b431b031
private theorem box27029_6_gram48_checked : box27029_6_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram48_run (by decide +kernel)

def box27029_6_gram38 : Tree 12 := .split 1 0xa3b5 1 11 (139741500812715) box27029_6_gram39 box27029_6_gram48
private theorem box27029_6_gram38_checked : box27029_6_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram38_run box27029_6_gram38_left_eq box27029_6_gram38_right_eq box27029_6_gram39_checked box27029_6_gram48_checked

private theorem box27029_6_gram49_run : box27029_6_gram37_right.bind (run row27029Orientation.signs 0 0x0) = box27029_6_gram37_right :=
  run_from_zero row27029Orientation.signs 0 box27029_6_gram37_right

private def box27029_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram37_right 0 0 1 11 (139741500812715) false).map Grid.toRows)
private def box27029_6_gram49_left : Option (Grid 12) := box27029_6_gram49_leftRows.map Grid.ofRows
private theorem box27029_6_gram49_left_eq : splitChild? row27029Orientation.signs box27029_6_gram37_right 0 0 1 11 (139741500812715) false = box27029_6_gram49_left := by decide +kernel

private def box27029_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram37_right 0 0 1 11 (139741500812715) true).map Grid.toRows)
private def box27029_6_gram49_right : Option (Grid 12) := box27029_6_gram49_rightRows.map Grid.ofRows
private theorem box27029_6_gram49_right_eq : splitChild? row27029Orientation.signs box27029_6_gram37_right 0 0 1 11 (139741500812715) true = box27029_6_gram49_right := by decide +kernel

private def box27029_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram49_left.bind (run row27029Orientation.signs 2 0xb430b031))).map Grid.toRows)
private def box27029_6_gram50_run0 : Option (Grid 12) := box27029_6_gram50_run0Rows.map Grid.ofRows
private theorem box27029_6_gram50_run0_eq : (box27029_6_gram49_left.bind (run row27029Orientation.signs 2 0xb430b031)) = box27029_6_gram50_run0 := by decide +kernel

private theorem box27029_6_gram50_run : box27029_6_gram49_left.bind (run row27029Orientation.signs 2 0xb430b031) = box27029_6_gram50_run0 :=
  box27029_6_gram50_run0_eq

private def box27029_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram50_run0 0 0 3 11 (-34643464832008) false).map Grid.toRows)
private def box27029_6_gram50_left : Option (Grid 12) := box27029_6_gram50_leftRows.map Grid.ofRows
private theorem box27029_6_gram50_left_eq : splitChild? row27029Orientation.signs box27029_6_gram50_run0 0 0 3 11 (-34643464832008) false = box27029_6_gram50_left := by decide +kernel

private def box27029_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram50_run0 0 0 3 11 (-34643464832008) true).map Grid.toRows)
private def box27029_6_gram50_right : Option (Grid 12) := box27029_6_gram50_rightRows.map Grid.ofRows
private theorem box27029_6_gram50_right_eq : splitChild? row27029Orientation.signs box27029_6_gram50_run0 0 0 3 11 (-34643464832008) true = box27029_6_gram50_right := by decide +kernel

private def box27029_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram50_left.bind (run row27029Orientation.signs 26 0x218082712180827121808271218082712180827121808271218082b3b25332102180428381438043a3b8a3b584b382b353b1b431))).map Grid.toRows)
private def box27029_6_gram51_run0 : Option (Grid 12) := box27029_6_gram51_run0Rows.map Grid.ofRows
private theorem box27029_6_gram51_run0_eq : (box27029_6_gram50_left.bind (run row27029Orientation.signs 26 0x218082712180827121808271218082712180827121808271218082b3b25332102180428381438043a3b8a3b584b382b353b1b431)) = box27029_6_gram51_run0 := by decide +kernel

private theorem box27029_6_gram51_run : box27029_6_gram50_left.bind (run row27029Orientation.signs 26 0x218082712180827121808271218082712180827121808271218082b3b25332102180428381438043a3b8a3b584b382b353b1b431) = box27029_6_gram51_run0 :=
  box27029_6_gram51_run0_eq

private def box27029_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram51_run0 0 0 1 11 (128636095200327) false).map Grid.toRows)
private def box27029_6_gram51_left : Option (Grid 12) := box27029_6_gram51_leftRows.map Grid.ofRows
private theorem box27029_6_gram51_left_eq : splitChild? row27029Orientation.signs box27029_6_gram51_run0 0 0 1 11 (128636095200327) false = box27029_6_gram51_left := by decide +kernel

private def box27029_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram51_run0 0 0 1 11 (128636095200327) true).map Grid.toRows)
private def box27029_6_gram51_right : Option (Grid 12) := box27029_6_gram51_rightRows.map Grid.ofRows
private theorem box27029_6_gram51_right_eq : splitChild? row27029Orientation.signs box27029_6_gram51_run0 0 0 1 11 (128636095200327) true = box27029_6_gram51_right := by decide +kernel

private def box27029_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram51_left.bind (run row27029Orientation.signs 32 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b460b465b363b1b781a381827164b061b02180a1b8a3b481b38143804365b160b1827161b0218064a9a4b863b484b354b382b380b3b25353b150b1b431b0313210))).map Grid.toRows)
private def box27029_6_gram52_run0 : Option (Grid 12) := box27029_6_gram52_run0Rows.map Grid.ofRows
private theorem box27029_6_gram52_run0_eq : (box27029_6_gram51_left.bind (run row27029Orientation.signs 32 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b460b465b363b1b781a381827164b061b02180a1b8a3b481b38143804365b160b1827161b0218064a9a4b863b484b354b382b380b3b25353b150b1b431b0313210)) = box27029_6_gram52_run0 := by decide +kernel

private def box27029_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram52_run0.bind (run row27029Orientation.signs 19 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b4))).map Grid.toRows)
private def box27029_6_gram52_run32 : Option (Grid 12) := box27029_6_gram52_run32Rows.map Grid.ofRows
private theorem box27029_6_gram52_run32_eq : (box27029_6_gram52_run0.bind (run row27029Orientation.signs 19 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b4)) = box27029_6_gram52_run32 := by decide +kernel

private theorem box27029_6_gram52_run : box27029_6_gram51_left.bind (run row27029Orientation.signs 51 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b460b465b363b1b781a381827164b061b02180a1b8a3b481b38143804365b160b1827161b0218064a9a4b863b484b354b382b380b3b25353b150b1b431b0313210) = box27029_6_gram52_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b460b465b363b1b781a381827164b061b02180a1b8a3b481b38143804365b160b1827161b0218064a9a4b863b484b354b382b380b3b25353b150b1b431b0313210 box27029_6_gram52_run0_eq (box27029_6_gram52_run32_eq)

def box27029_6_gram52 : Tree 12 := .close 51 0xb4626452423154212140321064a942b6a694a6b365b3b2534231218063503210a4b8ba7563b460b465b363b1b781a381827164b061b02180a1b8a3b481b38143804365b160b1827161b0218064a9a4b863b484b354b382b380b3b25353b150b1b431b0313210
private theorem box27029_6_gram52_checked : box27029_6_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram52_run (by decide +kernel)

private def box27029_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram51_right.bind (run row27029Orientation.signs 32 0x642064a942b660b4a6b364b36352605264a9a6b365b3637276b165b1734161b074a5a3b463b4b2534250325064a9a4b874b873b871b561b584b354b354b153b150b1b781b4314231b031))).map Grid.toRows)
private def box27029_6_gram53_run0 : Option (Grid 12) := box27029_6_gram53_run0Rows.map Grid.ofRows
private theorem box27029_6_gram53_run0_eq : (box27029_6_gram51_right.bind (run row27029Orientation.signs 32 0x642064a942b660b4a6b364b36352605264a9a6b365b3637276b165b1734161b074a5a3b463b4b2534250325064a9a4b874b873b871b561b584b354b354b153b150b1b781b4314231b031)) = box27029_6_gram53_run0 := by decide +kernel

private def box27029_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram53_run0.bind (run row27029Orientation.signs 5 0x642064a942b660b4a6b3))).map Grid.toRows)
private def box27029_6_gram53_run32 : Option (Grid 12) := box27029_6_gram53_run32Rows.map Grid.ofRows
private theorem box27029_6_gram53_run32_eq : (box27029_6_gram53_run0.bind (run row27029Orientation.signs 5 0x642064a942b660b4a6b3)) = box27029_6_gram53_run32 := by decide +kernel

private theorem box27029_6_gram53_run : box27029_6_gram51_right.bind (run row27029Orientation.signs 37 0x642064a942b660b4a6b364b36352605264a9a6b365b3637276b165b1734161b074a5a3b463b4b2534250325064a9a4b874b873b871b561b584b354b354b153b150b1b781b4314231b031) = box27029_6_gram53_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0x642064a942b660b4a6b364b36352605264a9a6b365b3637276b165b1734161b074a5a3b463b4b2534250325064a9a4b874b873b871b561b584b354b354b153b150b1b781b4314231b031 box27029_6_gram53_run0_eq (box27029_6_gram53_run32_eq)

def box27029_6_gram53 : Tree 12 := .close 37 0x642064a942b660b4a6b364b36352605264a9a6b365b3637276b165b1734161b074a5a3b463b4b2534250325064a9a4b874b873b871b561b584b354b354b153b150b1b781b4314231b031
private theorem box27029_6_gram53_checked : box27029_6_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram53_run (by decide +kernel)

def box27029_6_gram51 : Tree 12 := .split 26 0x218082712180827121808271218082712180827121808271218082b3b25332102180428381438043a3b8a3b584b382b353b1b431 1 11 (128636095200327) box27029_6_gram52 box27029_6_gram53
private theorem box27029_6_gram51_checked : box27029_6_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram51_run box27029_6_gram51_left_eq box27029_6_gram51_right_eq box27029_6_gram52_checked box27029_6_gram53_checked

private def box27029_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram50_right.bind (run row27029Orientation.signs 32 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b25361b03280218032108043215063b884b382b380b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_6_gram54_run0 : Option (Grid 12) := box27029_6_gram54_run0Rows.map Grid.ofRows
private theorem box27029_6_gram54_run0_eq : (box27029_6_gram50_right.bind (run row27029Orientation.signs 32 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b25361b03280218032108043215063b884b382b380b3b25353b150b1b431b031)) = box27029_6_gram54_run0 := by decide +kernel

private def box27029_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram54_run0.bind (run row27029Orientation.signs 19 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3))).map Grid.toRows)
private def box27029_6_gram54_run32 : Option (Grid 12) := box27029_6_gram54_run32Rows.map Grid.ofRows
private theorem box27029_6_gram54_run32_eq : (box27029_6_gram54_run0.bind (run row27029Orientation.signs 19 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3)) = box27029_6_gram54_run32 := by decide +kernel

private theorem box27029_6_gram54_run : box27029_6_gram50_right.bind (run row27029Orientation.signs 51 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b25361b03280218032108043215063b884b382b380b3b25353b150b1b431b031) = box27029_6_gram54_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b25361b03280218032108043215063b884b382b380b3b25353b150b1b431b031 box27029_6_gram54_run0_eq (box27029_6_gram54_run32_eq)

private def box27029_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram54_run32 0 0 1 11 (128636095200327) false).map Grid.toRows)
private def box27029_6_gram54_left : Option (Grid 12) := box27029_6_gram54_leftRows.map Grid.ofRows
private theorem box27029_6_gram54_left_eq : splitChild? row27029Orientation.signs box27029_6_gram54_run32 0 0 1 11 (128636095200327) false = box27029_6_gram54_left := by decide +kernel

private def box27029_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram54_run32 0 0 1 11 (128636095200327) true).map Grid.toRows)
private def box27029_6_gram54_right : Option (Grid 12) := box27029_6_gram54_rightRows.map Grid.ofRows
private theorem box27029_6_gram54_right_eq : splitChild? row27029Orientation.signs box27029_6_gram54_run32 0 0 1 11 (128636095200327) true = box27029_6_gram54_right := by decide +kernel

private def box27029_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram54_left.bind (run row27029Orientation.signs 29 0x64a9a67565b364b36352a48065b38043a0826372a0b1a251a051762161b0218073b563b484b382b380b3b253a17276b153b1a251b431b0312180))).map Grid.toRows)
private def box27029_6_gram55_run0 : Option (Grid 12) := box27029_6_gram55_run0Rows.map Grid.ofRows
private theorem box27029_6_gram55_run0_eq : (box27029_6_gram54_left.bind (run row27029Orientation.signs 29 0x64a9a67565b364b36352a48065b38043a0826372a0b1a251a051762161b0218073b563b484b382b380b3b253a17276b153b1a251b431b0312180)) = box27029_6_gram55_run0 := by decide +kernel

private theorem box27029_6_gram55_run : box27029_6_gram54_left.bind (run row27029Orientation.signs 29 0x64a9a67565b364b36352a48065b38043a0826372a0b1a251a051762161b0218073b563b484b382b380b3b253a17276b153b1a251b431b0312180) = box27029_6_gram55_run0 :=
  box27029_6_gram55_run0_eq

def box27029_6_gram55 : Tree 12 := .close 29 0x64a9a67565b364b36352a48065b38043a0826372a0b1a251a051762161b0218073b563b484b382b380b3b253a17276b153b1a251b431b0312180
private theorem box27029_6_gram55_checked : box27029_6_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram55_run (by decide +kernel)

private def box27029_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram54_right.bind (run row27029Orientation.signs 32 0xb6436352634064a9a67565b364b3635260b1a451321063b865b36372a1728671762161b02180a28773b571b561b554b382b3b25376b165b153b1b781b431b031))).map Grid.toRows)
private def box27029_6_gram56_run0 : Option (Grid 12) := box27029_6_gram56_run0Rows.map Grid.ofRows
private theorem box27029_6_gram56_run0_eq : (box27029_6_gram54_right.bind (run row27029Orientation.signs 32 0xb6436352634064a9a67565b364b3635260b1a451321063b865b36372a1728671762161b02180a28773b571b561b554b382b3b25376b165b153b1b781b431b031)) = box27029_6_gram56_run0 := by decide +kernel

private theorem box27029_6_gram56_run : box27029_6_gram54_right.bind (run row27029Orientation.signs 32 0xb6436352634064a9a67565b364b3635260b1a451321063b865b36372a1728671762161b02180a28773b571b561b554b382b3b25376b165b153b1b781b431b031) = box27029_6_gram56_run0 :=
  box27029_6_gram56_run0_eq

def box27029_6_gram56 : Tree 12 := .close 32 0xb6436352634064a9a67565b364b3635260b1a451321063b865b36372a1728671762161b02180a28773b571b561b554b382b3b25376b165b153b1b781b431b031
private theorem box27029_6_gram56_checked : box27029_6_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram56_run (by decide +kernel)

def box27029_6_gram54 : Tree 12 := .split 51 0x82b3b253a172a2513210218082b3b253a172a2512180321082b3b253a17221803210a28782b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b25361b03280218032108043215063b884b382b380b3b25353b150b1b431b031 1 11 (128636095200327) box27029_6_gram55 box27029_6_gram56
private theorem box27029_6_gram54_checked : box27029_6_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram54_run box27029_6_gram54_left_eq box27029_6_gram54_right_eq box27029_6_gram55_checked box27029_6_gram56_checked

def box27029_6_gram50 : Tree 12 := .split 2 0xb430b031 3 11 (-34643464832008) box27029_6_gram51 box27029_6_gram54
private theorem box27029_6_gram50_checked : box27029_6_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram50_run box27029_6_gram50_left_eq box27029_6_gram50_right_eq box27029_6_gram51_checked box27029_6_gram54_checked

private def box27029_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram49_right.bind (run row27029Orientation.signs 18 0x8271b4514210321063b8a175217576b186712150541073b571b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_6_gram57_run0 : Option (Grid 12) := box27029_6_gram57_run0Rows.map Grid.ofRows
private theorem box27029_6_gram57_run0_eq : (box27029_6_gram49_right.bind (run row27029Orientation.signs 18 0x8271b4514210321063b8a175217576b186712150541073b571b561b550b1b781b051b031)) = box27029_6_gram57_run0 := by decide +kernel

private theorem box27029_6_gram57_run : box27029_6_gram49_right.bind (run row27029Orientation.signs 18 0x8271b4514210321063b8a175217576b186712150541073b571b561b550b1b781b051b031) = box27029_6_gram57_run0 :=
  box27029_6_gram57_run0_eq

private def box27029_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram57_run0 0 0 3 11 (-34643464832008) false).map Grid.toRows)
private def box27029_6_gram57_left : Option (Grid 12) := box27029_6_gram57_leftRows.map Grid.ofRows
private theorem box27029_6_gram57_left_eq : splitChild? row27029Orientation.signs box27029_6_gram57_run0 0 0 3 11 (-34643464832008) false = box27029_6_gram57_left := by decide +kernel

private def box27029_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram57_run0 0 0 3 11 (-34643464832008) true).map Grid.toRows)
private def box27029_6_gram57_right : Option (Grid 12) := box27029_6_gram57_rightRows.map Grid.ofRows
private theorem box27029_6_gram57_right_eq : splitChild? row27029Orientation.signs box27029_6_gram57_run0 0 0 3 11 (-34643464832008) true = box27029_6_gram57_right := by decide +kernel

private def box27029_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram57_left.bind (run row27029Orientation.signs 10 0xb45154b3b053a4b3b451a3b873b8a3b554b3b431))).map Grid.toRows)
private def box27029_6_gram58_run0 : Option (Grid 12) := box27029_6_gram58_run0Rows.map Grid.ofRows
private theorem box27029_6_gram58_run0_eq : (box27029_6_gram57_left.bind (run row27029Orientation.signs 10 0xb45154b3b053a4b3b451a3b873b8a3b554b3b431)) = box27029_6_gram58_run0 := by decide +kernel

private theorem box27029_6_gram58_run : box27029_6_gram57_left.bind (run row27029Orientation.signs 10 0xb45154b3b053a4b3b451a3b873b8a3b554b3b431) = box27029_6_gram58_run0 :=
  box27029_6_gram58_run0_eq

private def box27029_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram58_run0 0 0 1 11 (150846906425103) false).map Grid.toRows)
private def box27029_6_gram58_left : Option (Grid 12) := box27029_6_gram58_leftRows.map Grid.ofRows
private theorem box27029_6_gram58_left_eq : splitChild? row27029Orientation.signs box27029_6_gram58_run0 0 0 1 11 (150846906425103) false = box27029_6_gram58_left := by decide +kernel

private def box27029_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram58_run0 0 0 1 11 (150846906425103) true).map Grid.toRows)
private def box27029_6_gram58_right : Option (Grid 12) := box27029_6_gram58_rightRows.map Grid.ofRows
private theorem box27029_6_gram58_right_eq : splitChild? row27029Orientation.signs box27029_6_gram58_run0 0 0 1 11 (150846906425103) true = box27029_6_gram58_right := by decide +kernel

private def box27029_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram58_left.bind (run row27029Orientation.signs 22 0x42b64231213064a932a8a6b3a4b3a382a372a283a3b4a34182b3b2536372a4813250a1b584b350b1b431b031))).map Grid.toRows)
private def box27029_6_gram59_run0 : Option (Grid 12) := box27029_6_gram59_run0Rows.map Grid.ofRows
private theorem box27029_6_gram59_run0_eq : (box27029_6_gram58_left.bind (run row27029Orientation.signs 22 0x42b64231213064a932a8a6b3a4b3a382a372a283a3b4a34182b3b2536372a4813250a1b584b350b1b431b031)) = box27029_6_gram59_run0 := by decide +kernel

private theorem box27029_6_gram59_run : box27029_6_gram58_left.bind (run row27029Orientation.signs 22 0x42b64231213064a932a8a6b3a4b3a382a372a283a3b4a34182b3b2536372a4813250a1b584b350b1b431b031) = box27029_6_gram59_run0 :=
  box27029_6_gram59_run0_eq

def box27029_6_gram59 : Tree 12 := .close 22 0x42b64231213064a932a8a6b3a4b3a382a372a283a3b4a34182b3b2536372a4813250a1b584b350b1b431b031
private theorem box27029_6_gram59_checked : box27029_6_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram59_run (by decide +kernel)

private def box27029_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram58_right.bind (run row27029Orientation.signs 32 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a37263526052b732827163b8a2872175a3b465b382b3b253637276b165b1a4818671b451a350325073b873b571b561b5b275a0b484b354b350b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_6_gram60_run0 : Option (Grid 12) := box27029_6_gram60_run0Rows.map Grid.ofRows
private theorem box27029_6_gram60_run0_eq : (box27029_6_gram58_right.bind (run row27029Orientation.signs 32 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a37263526052b732827163b8a2872175a3b465b382b3b253637276b165b1a4818671b451a350325073b873b571b561b5b275a0b484b354b350b1b781b451b051b431b031)) = box27029_6_gram60_run0 := by decide +kernel

private def box27029_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram60_run0.bind (run row27029Orientation.signs 27 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a3726352))).map Grid.toRows)
private def box27029_6_gram60_run32 : Option (Grid 12) := box27029_6_gram60_run32Rows.map Grid.ofRows
private theorem box27029_6_gram60_run32_eq : (box27029_6_gram60_run0.bind (run row27029Orientation.signs 27 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a3726352)) = box27029_6_gram60_run32 := by decide +kernel

private theorem box27029_6_gram60_run : box27029_6_gram58_right.bind (run row27029Orientation.signs 59 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a37263526052b732827163b8a2872175a3b465b382b3b253637276b165b1a4818671b451a350325073b873b571b561b5b275a0b484b354b350b1b781b451b051b431b031) = box27029_6_gram60_run32 :=
  run_from_eq row27029Orientation.signs 32 27 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a37263526052b732827163b8a2872175a3b465b382b3b253637276b165b1a4818671b451a350325073b873b571b561b5b275a0b484b354b350b1b781b451b051b431b031 box27029_6_gram60_run0_eq (box27029_6_gram60_run32_eq)

def box27029_6_gram60 : Tree 12 := .close 59 0xb642b271b451b25154314231532164b054b0b46032502130532064a932a852a771b5a3b4a8b3a6b3a4b382a3a283ba53a382a37263526052b732827163b8a2872175a3b465b382b3b253637276b165b1a4818671b451a350325073b873b571b561b5b275a0b484b354b350b1b781b451b051b431b031
private theorem box27029_6_gram60_checked : box27029_6_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram60_run (by decide +kernel)

def box27029_6_gram58 : Tree 12 := .split 10 0xb45154b3b053a4b3b451a3b873b8a3b554b3b431 1 11 (150846906425103) box27029_6_gram59 box27029_6_gram60
private theorem box27029_6_gram58_checked : box27029_6_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram58_run box27029_6_gram58_left_eq box27029_6_gram58_right_eq box27029_6_gram59_checked box27029_6_gram60_checked

private def box27029_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram57_right.bind (run row27029Orientation.signs 32 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210a3b832b865b382b3b25363522180321065b382b380b3b253b04363727352a281b4312180321080b365b2b451b031218063b854b382b380b3b283b253b053b431))).map Grid.toRows)
private def box27029_6_gram61_run0 : Option (Grid 12) := box27029_6_gram61_run0Rows.map Grid.ofRows
private theorem box27029_6_gram61_run0_eq : (box27029_6_gram57_right.bind (run row27029Orientation.signs 32 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210a3b832b865b382b3b25363522180321065b382b380b3b253b04363727352a281b4312180321080b365b2b451b031218063b854b382b380b3b283b253b053b431)) = box27029_6_gram61_run0 := by decide +kernel

private def box27029_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram61_run0.bind (run row27029Orientation.signs 32 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210))).map Grid.toRows)
private def box27029_6_gram61_run32 : Option (Grid 12) := box27029_6_gram61_run32Rows.map Grid.ofRows
private theorem box27029_6_gram61_run32_eq : (box27029_6_gram61_run0.bind (run row27029Orientation.signs 32 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210)) = box27029_6_gram61_run32 := by decide +kernel

private theorem box27029_6_gram61_run : box27029_6_gram57_right.bind (run row27029Orientation.signs 64 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210a3b832b865b382b3b25363522180321065b382b380b3b253b04363727352a281b4312180321080b365b2b451b031218063b854b382b380b3b283b253b053b431) = box27029_6_gram61_run32 :=
  run_from_eq row27029Orientation.signs 32 32 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210a3b832b865b382b3b25363522180321065b382b380b3b253b04363727352a281b4312180321080b365b2b451b031218063b854b382b380b3b283b253b053b431 box27029_6_gram61_run0_eq (box27029_6_gram61_run32_eq)

def box27029_6_gram61 : Tree 12 := .close 64 0xa27676a5a675a69465b3a4b364b3b463a382a372735263527621321064a9a6b8a3b852a7ba7586b365b3a4b382b3b253a372735263526152a271b72121803210a3b832b865b382b3b25363522180321065b382b380b3b253b04363727352a281b4312180321080b365b2b451b031218063b854b382b380b3b283b253b053b431
private theorem box27029_6_gram61_checked : box27029_6_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram61_run (by decide +kernel)

def box27029_6_gram57 : Tree 12 := .split 18 0x8271b4514210321063b8a175217576b186712150541073b571b561b550b1b781b051b031 3 11 (-34643464832008) box27029_6_gram58 box27029_6_gram61
private theorem box27029_6_gram57_checked : box27029_6_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram57_run box27029_6_gram57_left_eq box27029_6_gram57_right_eq box27029_6_gram58_checked box27029_6_gram61_checked

def box27029_6_gram49 : Tree 12 := .split 0 0x0 1 11 (139741500812715) box27029_6_gram50 box27029_6_gram57
private theorem box27029_6_gram49_checked : box27029_6_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram49_run box27029_6_gram49_left_eq box27029_6_gram49_right_eq box27029_6_gram50_checked box27029_6_gram57_checked

def box27029_6_gram37 : Tree 12 := .split 2 0xa1b5b051 3 11 (-49222821578037) box27029_6_gram38 box27029_6_gram49
private theorem box27029_6_gram37_checked : box27029_6_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram37_run box27029_6_gram37_left_eq box27029_6_gram37_right_eq box27029_6_gram38_checked box27029_6_gram49_checked

private def box27029_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram36_right.bind (run row27029Orientation.signs 4 0x76b5b275b781b051))).map Grid.toRows)
private def box27029_6_gram62_run0 : Option (Grid 12) := box27029_6_gram62_run0Rows.map Grid.ofRows
private theorem box27029_6_gram62_run0_eq : (box27029_6_gram36_right.bind (run row27029Orientation.signs 4 0x76b5b275b781b051)) = box27029_6_gram62_run0 := by decide +kernel

private theorem box27029_6_gram62_run : box27029_6_gram36_right.bind (run row27029Orientation.signs 4 0x76b5b275b781b051) = box27029_6_gram62_run0 :=
  box27029_6_gram62_run0_eq

private def box27029_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram62_run0 0 0 3 11 (-45567026273317) false).map Grid.toRows)
private def box27029_6_gram62_left : Option (Grid 12) := box27029_6_gram62_leftRows.map Grid.ofRows
private theorem box27029_6_gram62_left_eq : splitChild? row27029Orientation.signs box27029_6_gram62_run0 0 0 3 11 (-45567026273317) false = box27029_6_gram62_left := by decide +kernel

private def box27029_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram62_run0 0 0 3 11 (-45567026273317) true).map Grid.toRows)
private def box27029_6_gram62_right : Option (Grid 12) := box27029_6_gram62_rightRows.map Grid.ofRows
private theorem box27029_6_gram62_right_eq : splitChild? row27029Orientation.signs box27029_6_gram62_run0 0 0 3 11 (-45567026273317) true = box27029_6_gram62_right := by decide +kernel

private def box27029_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram62_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_6_gram63_run0 : Option (Grid 12) := box27029_6_gram63_run0Rows.map Grid.ofRows
private theorem box27029_6_gram63_run0_eq : (box27029_6_gram62_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_6_gram63_run0 := by decide +kernel

private theorem box27029_6_gram63_run : box27029_6_gram62_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_6_gram63_run0 :=
  box27029_6_gram63_run0_eq

def box27029_6_gram63 : Tree 12 := .close 1 0xb031
private theorem box27029_6_gram63_checked : box27029_6_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram63_run (by decide +kernel)

private def box27029_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram62_right.bind (run row27029Orientation.signs 5 0x54b0b43073b5b043b431))).map Grid.toRows)
private def box27029_6_gram64_run0 : Option (Grid 12) := box27029_6_gram64_run0Rows.map Grid.ofRows
private theorem box27029_6_gram64_run0_eq : (box27029_6_gram62_right.bind (run row27029Orientation.signs 5 0x54b0b43073b5b043b431)) = box27029_6_gram64_run0 := by decide +kernel

private theorem box27029_6_gram64_run : box27029_6_gram62_right.bind (run row27029Orientation.signs 5 0x54b0b43073b5b043b431) = box27029_6_gram64_run0 :=
  box27029_6_gram64_run0_eq

private def box27029_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram64_run0 0 0 1 11 (184163123262267) false).map Grid.toRows)
private def box27029_6_gram64_left : Option (Grid 12) := box27029_6_gram64_leftRows.map Grid.ofRows
private theorem box27029_6_gram64_left_eq : splitChild? row27029Orientation.signs box27029_6_gram64_run0 0 0 1 11 (184163123262267) false = box27029_6_gram64_left := by decide +kernel

private def box27029_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram64_run0 0 0 1 11 (184163123262267) true).map Grid.toRows)
private def box27029_6_gram64_right : Option (Grid 12) := box27029_6_gram64_rightRows.map Grid.ofRows
private theorem box27029_6_gram64_right_eq : splitChild? row27029Orientation.signs box27029_6_gram64_run0 0 0 1 11 (184163123262267) true = box27029_6_gram64_right := by decide +kernel

private def box27029_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram64_left.bind (run row27029Orientation.signs 32 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671a28061b5a0b465b365b26372a07273527032b451325063b8a28754b382b3b253804350b18671b451a051325071b570b584b354b380b3b04350b1b451b051b431))).map Grid.toRows)
private def box27029_6_gram65_run0 : Option (Grid 12) := box27029_6_gram65_run0Rows.map Grid.ofRows
private theorem box27029_6_gram65_run0_eq : (box27029_6_gram64_left.bind (run row27029Orientation.signs 32 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671a28061b5a0b465b365b26372a07273527032b451325063b8a28754b382b3b253804350b18671b451a051325071b570b584b354b380b3b04350b1b451b051b431)) = box27029_6_gram65_run0 := by decide +kernel

private def box27029_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram65_run0.bind (run row27029Orientation.signs 23 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671))).map Grid.toRows)
private def box27029_6_gram65_run32 : Option (Grid 12) := box27029_6_gram65_run32Rows.map Grid.ofRows
private theorem box27029_6_gram65_run32_eq : (box27029_6_gram65_run0.bind (run row27029Orientation.signs 23 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671)) = box27029_6_gram65_run32 := by decide +kernel

private theorem box27029_6_gram65_run : box27029_6_gram64_left.bind (run row27029Orientation.signs 55 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671a28061b5a0b465b365b26372a07273527032b451325063b8a28754b382b3b253804350b18671b451a051325071b570b584b354b380b3b04350b1b451b051b431) = box27029_6_gram65_run32 :=
  run_from_eq row27029Orientation.signs 32 23 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671a28061b5a0b465b365b26372a07273527032b451325063b8a28754b382b3b253804350b18671b451a051325071b570b584b354b380b3b04350b1b451b051b431 box27029_6_gram65_run0_eq (box27029_6_gram65_run32_eq)

private def box27029_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram65_run32 0 0 3 11 (-32815567179648) false).map Grid.toRows)
private def box27029_6_gram65_left : Option (Grid 12) := box27029_6_gram65_leftRows.map Grid.ofRows
private theorem box27029_6_gram65_left_eq : splitChild? row27029Orientation.signs box27029_6_gram65_run32 0 0 3 11 (-32815567179648) false = box27029_6_gram65_left := by decide +kernel

private def box27029_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram65_run32 0 0 3 11 (-32815567179648) true).map Grid.toRows)
private def box27029_6_gram65_right : Option (Grid 12) := box27029_6_gram65_rightRows.map Grid.ofRows
private theorem box27029_6_gram65_right_eq : splitChild? row27029Orientation.signs box27029_6_gram65_run32 0 0 3 11 (-32815567179648) true = box27029_6_gram65_right := by decide +kernel

private def box27029_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram65_left.bind (run row27029Orientation.signs 11 0xa0727031a28073b871b570b5a0b480b3b783b431b031))).map Grid.toRows)
private def box27029_6_gram66_run0 : Option (Grid 12) := box27029_6_gram66_run0Rows.map Grid.ofRows
private theorem box27029_6_gram66_run0_eq : (box27029_6_gram65_left.bind (run row27029Orientation.signs 11 0xa0727031a28073b871b570b5a0b480b3b783b431b031)) = box27029_6_gram66_run0 := by decide +kernel

private theorem box27029_6_gram66_run : box27029_6_gram65_left.bind (run row27029Orientation.signs 11 0xa0727031a28073b871b570b5a0b480b3b783b431b031) = box27029_6_gram66_run0 :=
  box27029_6_gram66_run0_eq

def box27029_6_gram66 : Tree 12 := .close 11 0xa0727031a28073b871b570b5a0b480b3b783b431b031
private theorem box27029_6_gram66_checked : box27029_6_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram65_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram66_run (by decide +kernel)

private def box27029_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram65_right.bind (run row27029Orientation.signs 32 0x64a9a496a675a69476b365b3a4b364b3a382b752735263528271a3b0a28064a9a3b863b832b821b873b5a675a0b476b365b382b380b3b253b04363528671b431))).map Grid.toRows)
private def box27029_6_gram67_run0 : Option (Grid 12) := box27029_6_gram67_run0Rows.map Grid.ofRows
private theorem box27029_6_gram67_run0_eq : (box27029_6_gram65_right.bind (run row27029Orientation.signs 32 0x64a9a496a675a69476b365b3a4b364b3a382b752735263528271a3b0a28064a9a3b863b832b821b873b5a675a0b476b365b382b380b3b253b04363528671b431)) = box27029_6_gram67_run0 := by decide +kernel

private theorem box27029_6_gram67_run : box27029_6_gram65_right.bind (run row27029Orientation.signs 32 0x64a9a496a675a69476b365b3a4b364b3a382b752735263528271a3b0a28064a9a3b863b832b821b873b5a675a0b476b365b382b380b3b253b04363528671b431) = box27029_6_gram67_run0 :=
  box27029_6_gram67_run0_eq

def box27029_6_gram67 : Tree 12 := .close 32 0x64a9a496a675a69476b365b3a4b364b3a382b752735263528271a3b0a28064a9a3b863b832b821b873b5a675a0b476b365b382b380b3b253b04363528671b431
private theorem box27029_6_gram67_checked : box27029_6_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram67_run (by decide +kernel)

def box27029_6_gram65 : Tree 12 := .split 55 0x63b861b565b36352867163b861b565b36352867163b861b565b363528671a4b061b565b3a072a28063b8a0728671a28061b5a0b465b365b26372a07273527032b451325063b8a28754b382b3b253804350b18671b451a051325071b570b584b354b380b3b04350b1b451b051b431 3 11 (-32815567179648) box27029_6_gram66 box27029_6_gram67
private theorem box27029_6_gram65_checked : box27029_6_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram64_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram65_run box27029_6_gram65_left_eq box27029_6_gram65_right_eq box27029_6_gram66_checked box27029_6_gram67_checked

private def box27029_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram64_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_6_gram68_run0 : Option (Grid 12) := box27029_6_gram68_run0Rows.map Grid.ofRows
private theorem box27029_6_gram68_run0_eq : (box27029_6_gram64_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_6_gram68_run0 := by decide +kernel

private theorem box27029_6_gram68_run : box27029_6_gram64_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_6_gram68_run0 :=
  box27029_6_gram68_run0_eq

def box27029_6_gram68 : Tree 12 := .close 1 0xb031
private theorem box27029_6_gram68_checked : box27029_6_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram68_run (by decide +kernel)

def box27029_6_gram64 : Tree 12 := .split 5 0x54b0b43073b5b043b431 1 11 (184163123262267) box27029_6_gram65 box27029_6_gram68
private theorem box27029_6_gram64_checked : box27029_6_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram62_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram64_run box27029_6_gram64_left_eq box27029_6_gram64_right_eq box27029_6_gram65_checked box27029_6_gram68_checked

def box27029_6_gram62 : Tree 12 := .split 4 0x76b5b275b781b051 3 11 (-45567026273317) box27029_6_gram63 box27029_6_gram64
private theorem box27029_6_gram62_checked : box27029_6_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram62_run box27029_6_gram62_left_eq box27029_6_gram62_right_eq box27029_6_gram63_checked box27029_6_gram64_checked

def box27029_6_gram36 : Tree 12 := .split 0 0x0 1 11 (161952312037491) box27029_6_gram37 box27029_6_gram62
private theorem box27029_6_gram36_checked : box27029_6_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram36_run box27029_6_gram36_left_eq box27029_6_gram36_right_eq box27029_6_gram37_checked box27029_6_gram62_checked

def box27029_6_gram34 : Tree 12 := .split 4 0x867161b5b781b351 3 11 (-78381535070096) box27029_6_gram35 box27029_6_gram36
theorem box27029_6_gram34_checked : box27029_6_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram34_run box27029_6_gram34_left_eq box27029_6_gram34_right_eq box27029_6_gram35_checked box27029_6_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
