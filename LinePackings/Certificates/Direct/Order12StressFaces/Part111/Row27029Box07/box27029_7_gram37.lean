module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

/-! # Gram checks for row 27029 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram36_left.bind (run row27029Orientation.signs 4 0x8671a1b571b5b051))).map Grid.toRows)
private def box27029_7_gram37_run0 : Option (Grid 12) := box27029_7_gram37_run0Rows.map Grid.ofRows
private theorem box27029_7_gram37_run0_eq : (box27029_7_gram36_left.bind (run row27029Orientation.signs 4 0x8671a1b571b5b051)) = box27029_7_gram37_run0 := by decide +kernel

private theorem box27029_7_gram37_run : box27029_7_gram36_left.bind (run row27029Orientation.signs 4 0x8671a1b571b5b051) = box27029_7_gram37_run0 :=
  box27029_7_gram37_run0_eq

private def box27029_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram37_run0 0 0 3 11 (-49521605887822) false).map Grid.toRows)
private def box27029_7_gram37_left : Option (Grid 12) := box27029_7_gram37_leftRows.map Grid.ofRows
private theorem box27029_7_gram37_left_eq : splitChild? row27029Orientation.signs box27029_7_gram37_run0 0 0 3 11 (-49521605887822) false = box27029_7_gram37_left := by decide +kernel

private def box27029_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram37_run0 0 0 3 11 (-49521605887822) true).map Grid.toRows)
private def box27029_7_gram37_right : Option (Grid 12) := box27029_7_gram37_rightRows.map Grid.ofRows
private theorem box27029_7_gram37_right_eq : splitChild? row27029Orientation.signs box27029_7_gram37_run0 0 0 3 11 (-49521605887822) true = box27029_7_gram37_right := by decide +kernel

private def box27029_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram37_left.bind (run row27029Orientation.signs 2 0x73b8a3b5))).map Grid.toRows)
private def box27029_7_gram38_run0 : Option (Grid 12) := box27029_7_gram38_run0Rows.map Grid.ofRows
private theorem box27029_7_gram38_run0_eq : (box27029_7_gram37_left.bind (run row27029Orientation.signs 2 0x73b8a3b5)) = box27029_7_gram38_run0 := by decide +kernel

private theorem box27029_7_gram38_run : box27029_7_gram37_left.bind (run row27029Orientation.signs 2 0x73b8a3b5) = box27029_7_gram38_run0 :=
  box27029_7_gram38_run0_eq

private def box27029_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram38_run0 0 0 1 11 (140744162738133) false).map Grid.toRows)
private def box27029_7_gram38_left : Option (Grid 12) := box27029_7_gram38_leftRows.map Grid.ofRows
private theorem box27029_7_gram38_left_eq : splitChild? row27029Orientation.signs box27029_7_gram38_run0 0 0 1 11 (140744162738133) false = box27029_7_gram38_left := by decide +kernel

private def box27029_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram38_run0 0 0 1 11 (140744162738133) true).map Grid.toRows)
private def box27029_7_gram38_right : Option (Grid 12) := box27029_7_gram38_rightRows.map Grid.ofRows
private theorem box27029_7_gram38_right_eq : splitChild? row27029Orientation.signs box27029_7_gram38_run0 0 0 1 11 (140744162738133) true = box27029_7_gram38_right := by decide +kernel

private theorem box27029_7_gram39_run : box27029_7_gram38_left.bind (run row27029Orientation.signs 0 0x0) = box27029_7_gram38_left :=
  run_from_zero row27029Orientation.signs 0 box27029_7_gram38_left

private def box27029_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram38_left 0 0 3 11 (-63709108095343) false).map Grid.toRows)
private def box27029_7_gram39_left : Option (Grid 12) := box27029_7_gram39_leftRows.map Grid.ofRows
private theorem box27029_7_gram39_left_eq : splitChild? row27029Orientation.signs box27029_7_gram38_left 0 0 3 11 (-63709108095343) false = box27029_7_gram39_left := by decide +kernel

private def box27029_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram38_left 0 0 3 11 (-63709108095343) true).map Grid.toRows)
private def box27029_7_gram39_right : Option (Grid 12) := box27029_7_gram39_rightRows.map Grid.ofRows
private theorem box27029_7_gram39_right_eq : splitChild? row27029Orientation.signs box27029_7_gram38_left 0 0 3 11 (-63709108095343) true = box27029_7_gram39_right := by decide +kernel

private def box27029_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram39_left.bind (run row27029Orientation.signs 15 0xa4b3a3415410a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_7_gram40_run0 : Option (Grid 12) := box27029_7_gram40_run0Rows.map Grid.ofRows
private theorem box27029_7_gram40_run0_eq : (box27029_7_gram39_left.bind (run row27029Orientation.signs 15 0xa4b3a3415410a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431)) = box27029_7_gram40_run0 := by decide +kernel

private theorem box27029_7_gram40_run : box27029_7_gram39_left.bind (run row27029Orientation.signs 15 0xa4b3a3415410a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431) = box27029_7_gram40_run0 :=
  box27029_7_gram40_run0_eq

private def box27029_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram40_run0 0 0 1 11 (129744294795492) false).map Grid.toRows)
private def box27029_7_gram40_left : Option (Grid 12) := box27029_7_gram40_leftRows.map Grid.ofRows
private theorem box27029_7_gram40_left_eq : splitChild? row27029Orientation.signs box27029_7_gram40_run0 0 0 1 11 (129744294795492) false = box27029_7_gram40_left := by decide +kernel

private def box27029_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram40_run0 0 0 1 11 (129744294795492) true).map Grid.toRows)
private def box27029_7_gram40_right : Option (Grid 12) := box27029_7_gram40_rightRows.map Grid.ofRows
private theorem box27029_7_gram40_right_eq : splitChild? row27029Orientation.signs box27029_7_gram40_run0 0 0 1 11 (129744294795492) true = box27029_7_gram40_right := by decide +kernel

private def box27029_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram40_left.bind (run row27029Orientation.signs 6 0x73b873b5b7a5ba43b451b431))).map Grid.toRows)
private def box27029_7_gram41_run0 : Option (Grid 12) := box27029_7_gram41_run0Rows.map Grid.ofRows
private theorem box27029_7_gram41_run0_eq : (box27029_7_gram40_left.bind (run row27029Orientation.signs 6 0x73b873b5b7a5ba43b451b431)) = box27029_7_gram41_run0 := by decide +kernel

private theorem box27029_7_gram41_run : box27029_7_gram40_left.bind (run row27029Orientation.signs 6 0x73b873b5b7a5ba43b451b431) = box27029_7_gram41_run0 :=
  box27029_7_gram41_run0_eq

def box27029_7_gram41 : Tree 12 := .close 6 0x73b873b5b7a5ba43b451b431
private theorem box27029_7_gram41_checked : box27029_7_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram41_run (by decide +kernel)

private def box27029_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram40_right.bind (run row27029Orientation.signs 7 0xb3a5a3b4a4b3ba43b451a341b431))).map Grid.toRows)
private def box27029_7_gram42_run0 : Option (Grid 12) := box27029_7_gram42_run0Rows.map Grid.ofRows
private theorem box27029_7_gram42_run0_eq : (box27029_7_gram40_right.bind (run row27029Orientation.signs 7 0xb3a5a3b4a4b3ba43b451a341b431)) = box27029_7_gram42_run0 := by decide +kernel

private theorem box27029_7_gram42_run : box27029_7_gram40_right.bind (run row27029Orientation.signs 7 0xb3a5a3b4a4b3ba43b451a341b431) = box27029_7_gram42_run0 :=
  box27029_7_gram42_run0_eq

def box27029_7_gram42 : Tree 12 := .close 7 0xb3a5a3b4a4b3ba43b451a341b431
private theorem box27029_7_gram42_checked : box27029_7_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram42_run (by decide +kernel)

def box27029_7_gram40 : Tree 12 := .split 15 0xa4b3a3415410a4b350b1b451a4b05410a153b053a05350b1a3b8b043b431 1 11 (129744294795492) box27029_7_gram41 box27029_7_gram42
private theorem box27029_7_gram40_checked : box27029_7_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram40_run box27029_7_gram40_left_eq box27029_7_gram40_right_eq box27029_7_gram41_checked box27029_7_gram42_checked

private def box27029_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram39_right.bind (run row27029Orientation.signs 5 0xb05350b1b451b043b431))).map Grid.toRows)
private def box27029_7_gram43_run0 : Option (Grid 12) := box27029_7_gram43_run0Rows.map Grid.ofRows
private theorem box27029_7_gram43_run0_eq : (box27029_7_gram39_right.bind (run row27029Orientation.signs 5 0xb05350b1b451b043b431)) = box27029_7_gram43_run0 := by decide +kernel

private theorem box27029_7_gram43_run : box27029_7_gram39_right.bind (run row27029Orientation.signs 5 0xb05350b1b451b043b431) = box27029_7_gram43_run0 :=
  box27029_7_gram43_run0_eq

private def box27029_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram43_run0 0 0 1 11 (129744294795492) false).map Grid.toRows)
private def box27029_7_gram43_left : Option (Grid 12) := box27029_7_gram43_leftRows.map Grid.ofRows
private theorem box27029_7_gram43_left_eq : splitChild? row27029Orientation.signs box27029_7_gram43_run0 0 0 1 11 (129744294795492) false = box27029_7_gram43_left := by decide +kernel

private def box27029_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram43_run0 0 0 1 11 (129744294795492) true).map Grid.toRows)
private def box27029_7_gram43_right : Option (Grid 12) := box27029_7_gram43_rightRows.map Grid.ofRows
private theorem box27029_7_gram43_right_eq : splitChild? row27029Orientation.signs box27029_7_gram43_run0 0 0 1 11 (129744294795492) true = box27029_7_gram43_right := by decide +kernel

private def box27029_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram43_left.bind (run row27029Orientation.signs 32 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b493b4b9a495a491a4a8b3a6b3a4b3b4a3ba53a253a3b8a372a253637273a5a3b463b4b25376b1a34161b0325064a9a4b884b354b354b153b150b1b431b031b410))).map Grid.toRows)
private def box27029_7_gram44_run0 : Option (Grid 12) := box27029_7_gram44_run0Rows.map Grid.ofRows
private theorem box27029_7_gram44_run0_eq : (box27029_7_gram43_left.bind (run row27029Orientation.signs 32 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b493b4b9a495a491a4a8b3a6b3a4b3b4a3ba53a253a3b8a372a253637273a5a3b463b4b25376b1a34161b0325064a9a4b884b354b354b153b150b1b431b031b410)) = box27029_7_gram44_run0 := by decide +kernel

private def box27029_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram44_run0.bind (run row27029Orientation.signs 23 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b4))).map Grid.toRows)
private def box27029_7_gram44_run32 : Option (Grid 12) := box27029_7_gram44_run32Rows.map Grid.ofRows
private theorem box27029_7_gram44_run32_eq : (box27029_7_gram44_run0.bind (run row27029Orientation.signs 23 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b4)) = box27029_7_gram44_run32 := by decide +kernel

private theorem box27029_7_gram44_run : box27029_7_gram43_left.bind (run row27029Orientation.signs 55 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b493b4b9a495a491a4a8b3a6b3a4b3b4a3ba53a253a3b8a372a253637273a5a3b463b4b25376b1a34161b0325064a9a4b884b354b354b153b150b1b431b031b410) = box27029_7_gram44_run32 :=
  run_from_eq row27029Orientation.signs 32 23 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b493b4b9a495a491a4a8b3a6b3a4b3b4a3ba53a253a3b8a372a253637273a5a3b463b4b25376b1a34161b0325064a9a4b884b354b354b153b150b1b431b031b410 box27029_7_gram44_run0_eq (box27029_7_gram44_run32_eq)

def box27029_7_gram44 : Tree 12 := .close 55 0x40a990b660b490a49054a4b3b4a3ba53a0539053b943b043a072935270329041704164a9a3b892b674a573a5a3b493b4b9a495a491a4a8b3a6b3a4b3b4a3ba53a253a3b8a372a253637273a5a3b463b4b25376b1a34161b0325064a9a4b884b354b354b153b150b1b431b031b410
private theorem box27029_7_gram44_checked : box27029_7_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram44_run (by decide +kernel)

private def box27029_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram43_right.bind (run row27029Orientation.signs 7 0xa4b884b3b451541050b1b05350b1))).map Grid.toRows)
private def box27029_7_gram45_run0 : Option (Grid 12) := box27029_7_gram45_run0Rows.map Grid.ofRows
private theorem box27029_7_gram45_run0_eq : (box27029_7_gram43_right.bind (run row27029Orientation.signs 7 0xa4b884b3b451541050b1b05350b1)) = box27029_7_gram45_run0 := by decide +kernel

private theorem box27029_7_gram45_run : box27029_7_gram43_right.bind (run row27029Orientation.signs 7 0xa4b884b3b451541050b1b05350b1) = box27029_7_gram45_run0 :=
  box27029_7_gram45_run0_eq

private def box27029_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram45_run0 0 0 3 11 (-56615356991583) false).map Grid.toRows)
private def box27029_7_gram45_left : Option (Grid 12) := box27029_7_gram45_leftRows.map Grid.ofRows
private theorem box27029_7_gram45_left_eq : splitChild? row27029Orientation.signs box27029_7_gram45_run0 0 0 3 11 (-56615356991583) false = box27029_7_gram45_left := by decide +kernel

private def box27029_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram45_run0 0 0 3 11 (-56615356991583) true).map Grid.toRows)
private def box27029_7_gram45_right : Option (Grid 12) := box27029_7_gram45_rightRows.map Grid.ofRows
private theorem box27029_7_gram45_right_eq : splitChild? row27029Orientation.signs box27029_7_gram45_run0 0 0 3 11 (-56615356991583) true = box27029_7_gram45_right := by decide +kernel

private def box27029_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram45_left.bind (run row27029Orientation.signs 11 0xb3a5a3b4a4b3ba43a350a4b8a3b8a0b484b3b431b031))).map Grid.toRows)
private def box27029_7_gram46_run0 : Option (Grid 12) := box27029_7_gram46_run0Rows.map Grid.ofRows
private theorem box27029_7_gram46_run0_eq : (box27029_7_gram45_left.bind (run row27029Orientation.signs 11 0xb3a5a3b4a4b3ba43a350a4b8a3b8a0b484b3b431b031)) = box27029_7_gram46_run0 := by decide +kernel

private theorem box27029_7_gram46_run : box27029_7_gram45_left.bind (run row27029Orientation.signs 11 0xb3a5a3b4a4b3ba43a350a4b8a3b8a0b484b3b431b031) = box27029_7_gram46_run0 :=
  box27029_7_gram46_run0_eq

def box27029_7_gram46 : Tree 12 := .close 11 0xb3a5a3b4a4b3ba43a350a4b8a3b8a0b484b3b431b031
private theorem box27029_7_gram46_checked : box27029_7_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram46_run (by decide +kernel)

private def box27029_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram45_right.bind (run row27029Orientation.signs 12 0xba53ba43a3b8b4a8a3b484b3a341a4b8b4a884b353b1b431))).map Grid.toRows)
private def box27029_7_gram47_run0 : Option (Grid 12) := box27029_7_gram47_run0Rows.map Grid.ofRows
private theorem box27029_7_gram47_run0_eq : (box27029_7_gram45_right.bind (run row27029Orientation.signs 12 0xba53ba43a3b8b4a8a3b484b3a341a4b8b4a884b353b1b431)) = box27029_7_gram47_run0 := by decide +kernel

private theorem box27029_7_gram47_run : box27029_7_gram45_right.bind (run row27029Orientation.signs 12 0xba53ba43a3b8b4a8a3b484b3a341a4b8b4a884b353b1b431) = box27029_7_gram47_run0 :=
  box27029_7_gram47_run0_eq

def box27029_7_gram47 : Tree 12 := .close 12 0xba53ba43a3b8b4a8a3b484b3a341a4b8b4a884b353b1b431
private theorem box27029_7_gram47_checked : box27029_7_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram47_run (by decide +kernel)

def box27029_7_gram45 : Tree 12 := .split 7 0xa4b884b3b451541050b1b05350b1 3 11 (-56615356991583) box27029_7_gram46 box27029_7_gram47
private theorem box27029_7_gram45_checked : box27029_7_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram45_run box27029_7_gram45_left_eq box27029_7_gram45_right_eq box27029_7_gram46_checked box27029_7_gram47_checked

def box27029_7_gram43 : Tree 12 := .split 5 0xb05350b1b451b043b431 1 11 (129744294795492) box27029_7_gram44 box27029_7_gram45
private theorem box27029_7_gram43_checked : box27029_7_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram43_run box27029_7_gram43_left_eq box27029_7_gram43_right_eq box27029_7_gram44_checked box27029_7_gram45_checked

def box27029_7_gram39 : Tree 12 := .split 0 0x0 3 11 (-63709108095343) box27029_7_gram40 box27029_7_gram43
private theorem box27029_7_gram39_checked : box27029_7_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram39_run box27029_7_gram39_left_eq box27029_7_gram39_right_eq box27029_7_gram40_checked box27029_7_gram43_checked

private def box27029_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram38_right.bind (run row27029Orientation.signs 32 0xa043a072704174baa3b8ba75a0b4a4b3b783a25374a573a5a3b4a4b3a3b8a372a253a3417431a4b874b8a17584b3b45154b03250b43073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_7_gram48_run0 : Option (Grid 12) := box27029_7_gram48_run0Rows.map Grid.ofRows
private theorem box27029_7_gram48_run0_eq : (box27029_7_gram38_right.bind (run row27029Orientation.signs 32 0xa043a072704174baa3b8ba75a0b4a4b3b783a25374a573a5a3b4a4b3a3b8a372a253a3417431a4b874b8a17584b3b45154b03250b43073b871b550b1b781b051b431b031)) = box27029_7_gram48_run0 := by decide +kernel

private def box27029_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram48_run0.bind (run row27029Orientation.signs 2 0xa043a072))).map Grid.toRows)
private def box27029_7_gram48_run32 : Option (Grid 12) := box27029_7_gram48_run32Rows.map Grid.ofRows
private theorem box27029_7_gram48_run32_eq : (box27029_7_gram48_run0.bind (run row27029Orientation.signs 2 0xa043a072)) = box27029_7_gram48_run32 := by decide +kernel

private theorem box27029_7_gram48_run : box27029_7_gram38_right.bind (run row27029Orientation.signs 34 0xa043a072704174baa3b8ba75a0b4a4b3b783a25374a573a5a3b4a4b3a3b8a372a253a3417431a4b874b8a17584b3b45154b03250b43073b871b550b1b781b051b431b031) = box27029_7_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xa043a072704174baa3b8ba75a0b4a4b3b783a25374a573a5a3b4a4b3a3b8a372a253a3417431a4b874b8a17584b3b45154b03250b43073b871b550b1b781b051b431b031 box27029_7_gram48_run0_eq (box27029_7_gram48_run32_eq)

def box27029_7_gram48 : Tree 12 := .close 34 0xa043a072704174baa3b8ba75a0b4a4b3b783a25374a573a5a3b4a4b3a3b8a372a253a3417431a4b874b8a17584b3b45154b03250b43073b871b550b1b781b051b431b031
private theorem box27029_7_gram48_checked : box27029_7_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram48_run (by decide +kernel)

def box27029_7_gram38 : Tree 12 := .split 2 0x73b8a3b5 1 11 (140744162738133) box27029_7_gram39 box27029_7_gram48
private theorem box27029_7_gram38_checked : box27029_7_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram38_run box27029_7_gram38_left_eq box27029_7_gram38_right_eq box27029_7_gram39_checked box27029_7_gram48_checked

private theorem box27029_7_gram49_run : box27029_7_gram37_right.bind (run row27029Orientation.signs 0 0x0) = box27029_7_gram37_right :=
  run_from_zero row27029Orientation.signs 0 box27029_7_gram37_right

private def box27029_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram37_right 0 0 1 11 (140744162738133) false).map Grid.toRows)
private def box27029_7_gram49_left : Option (Grid 12) := box27029_7_gram49_leftRows.map Grid.ofRows
private theorem box27029_7_gram49_left_eq : splitChild? row27029Orientation.signs box27029_7_gram37_right 0 0 1 11 (140744162738133) false = box27029_7_gram49_left := by decide +kernel

private def box27029_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram37_right 0 0 1 11 (140744162738133) true).map Grid.toRows)
private def box27029_7_gram49_right : Option (Grid 12) := box27029_7_gram49_rightRows.map Grid.ofRows
private theorem box27029_7_gram49_right_eq : splitChild? row27029Orientation.signs box27029_7_gram37_right 0 0 1 11 (140744162738133) true = box27029_7_gram49_right := by decide +kernel

private def box27029_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram49_left.bind (run row27029Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27029_7_gram50_run0 : Option (Grid 12) := box27029_7_gram50_run0Rows.map Grid.ofRows
private theorem box27029_7_gram50_run0_eq : (box27029_7_gram49_left.bind (run row27029Orientation.signs 1 0xb451)) = box27029_7_gram50_run0 := by decide +kernel

private theorem box27029_7_gram50_run : box27029_7_gram49_left.bind (run row27029Orientation.signs 1 0xb451) = box27029_7_gram50_run0 :=
  box27029_7_gram50_run0_eq

private def box27029_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram50_run0 0 0 3 11 (-35334103680301) false).map Grid.toRows)
private def box27029_7_gram50_left : Option (Grid 12) := box27029_7_gram50_leftRows.map Grid.ofRows
private theorem box27029_7_gram50_left_eq : splitChild? row27029Orientation.signs box27029_7_gram50_run0 0 0 3 11 (-35334103680301) false = box27029_7_gram50_left := by decide +kernel

private def box27029_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram50_run0 0 0 3 11 (-35334103680301) true).map Grid.toRows)
private def box27029_7_gram50_right : Option (Grid 12) := box27029_7_gram50_rightRows.map Grid.ofRows
private theorem box27029_7_gram50_right_eq : splitChild? row27029Orientation.signs box27029_7_gram50_run0 0 0 3 11 (-35334103680301) true = box27029_7_gram50_right := by decide +kernel

private def box27029_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram50_left.bind (run row27029Orientation.signs 8 0x42838430b410a3b8a3b582b380b3b031))).map Grid.toRows)
private def box27029_7_gram51_run0 : Option (Grid 12) := box27029_7_gram51_run0Rows.map Grid.ofRows
private theorem box27029_7_gram51_run0_eq : (box27029_7_gram50_left.bind (run row27029Orientation.signs 8 0x42838430b410a3b8a3b582b380b3b031)) = box27029_7_gram51_run0 := by decide +kernel

private theorem box27029_7_gram51_run : box27029_7_gram50_left.bind (run row27029Orientation.signs 8 0x42838430b410a3b8a3b582b380b3b031) = box27029_7_gram51_run0 :=
  box27029_7_gram51_run0_eq

private def box27029_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram51_run0 0 0 1 11 (129744294795492) false).map Grid.toRows)
private def box27029_7_gram51_left : Option (Grid 12) := box27029_7_gram51_leftRows.map Grid.ofRows
private theorem box27029_7_gram51_left_eq : splitChild? row27029Orientation.signs box27029_7_gram51_run0 0 0 1 11 (129744294795492) false = box27029_7_gram51_left := by decide +kernel

private def box27029_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram51_run0 0 0 1 11 (129744294795492) true).map Grid.toRows)
private def box27029_7_gram51_right : Option (Grid 12) := box27029_7_gram51_rightRows.map Grid.ofRows
private theorem box27029_7_gram51_right_eq : splitChild? row27029Orientation.signs box27029_7_gram51_run0 0 0 1 11 (129744294795492) true = box27029_7_gram51_right := by decide +kernel

private def box27029_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram51_left.bind (run row27029Orientation.signs 32 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8ba75a6b365b376b1b781827121806350a3b463b460b465b382b381b3b2538143804365b163b160b164b061b0325064a9a4b863b484b353b160b150b1b431b031))).map Grid.toRows)
private def box27029_7_gram52_run0 : Option (Grid 12) := box27029_7_gram52_run0Rows.map Grid.ofRows
private theorem box27029_7_gram52_run0_eq : (box27029_7_gram51_left.bind (run row27029Orientation.signs 32 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8ba75a6b365b376b1b781827121806350a3b463b460b465b382b381b3b2538143804365b163b160b164b061b0325064a9a4b863b484b353b160b150b1b431b031)) = box27029_7_gram52_run0 := by decide +kernel

private def box27029_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram52_run0.bind (run row27029Orientation.signs 15 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8))).map Grid.toRows)
private def box27029_7_gram52_run32 : Option (Grid 12) := box27029_7_gram52_run32Rows.map Grid.ofRows
private theorem box27029_7_gram52_run32_eq : (box27029_7_gram52_run0.bind (run row27029Orientation.signs 15 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8)) = box27029_7_gram52_run32 := by decide +kernel

private theorem box27029_7_gram52_run : box27029_7_gram51_left.bind (run row27029Orientation.signs 47 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8ba75a6b365b376b1b781827121806350a3b463b460b465b382b381b3b2538143804365b163b160b164b061b0325064a9a4b863b484b353b160b150b1b431b031) = box27029_7_gram52_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8ba75a6b365b376b1b781827121806350a3b463b460b465b382b381b3b2538143804365b163b160b164b061b0325064a9a4b863b484b353b160b150b1b431b031 box27029_7_gram52_run0_eq (box27029_7_gram52_run32_eq)

def box27029_7_gram52 : Tree 12 := .close 47 0xa37676a5a365a3b463b4a69465b364b3635276212180321064a9a4b873b8ba75a6b365b376b1b781827121806350a3b463b460b465b382b381b3b2538143804365b163b160b164b061b0325064a9a4b863b484b353b160b150b1b431b031
private theorem box27029_7_gram52_checked : box27029_7_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram52_run (by decide +kernel)

private def box27029_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram51_right.bind (run row27029Orientation.signs 32 0x432042b632b6b26563b465b34231218064a9a6b36352a3b1827165b36372a17276b165b1a28161b02180a175a3b463b482b3b25381438043325064a9a4b873b571b561b584b353b150b1b781b431b031))).map Grid.toRows)
private def box27029_7_gram53_run0 : Option (Grid 12) := box27029_7_gram53_run0Rows.map Grid.ofRows
private theorem box27029_7_gram53_run0_eq : (box27029_7_gram51_right.bind (run row27029Orientation.signs 32 0x432042b632b6b26563b465b34231218064a9a6b36352a3b1827165b36372a17276b165b1a28161b02180a175a3b463b482b3b25381438043325064a9a4b873b571b561b584b353b150b1b781b431b031)) = box27029_7_gram53_run0 := by decide +kernel

private def box27029_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram53_run0.bind (run row27029Orientation.signs 8 0x432042b632b6b26563b465b342312180))).map Grid.toRows)
private def box27029_7_gram53_run32 : Option (Grid 12) := box27029_7_gram53_run32Rows.map Grid.ofRows
private theorem box27029_7_gram53_run32_eq : (box27029_7_gram53_run0.bind (run row27029Orientation.signs 8 0x432042b632b6b26563b465b342312180)) = box27029_7_gram53_run32 := by decide +kernel

private theorem box27029_7_gram53_run : box27029_7_gram51_right.bind (run row27029Orientation.signs 40 0x432042b632b6b26563b465b34231218064a9a6b36352a3b1827165b36372a17276b165b1a28161b02180a175a3b463b482b3b25381438043325064a9a4b873b571b561b584b353b150b1b781b431b031) = box27029_7_gram53_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0x432042b632b6b26563b465b34231218064a9a6b36352a3b1827165b36372a17276b165b1a28161b02180a175a3b463b482b3b25381438043325064a9a4b873b571b561b584b353b150b1b781b431b031 box27029_7_gram53_run0_eq (box27029_7_gram53_run32_eq)

def box27029_7_gram53 : Tree 12 := .close 40 0x432042b632b6b26563b465b34231218064a9a6b36352a3b1827165b36372a17276b165b1a28161b02180a175a3b463b482b3b25381438043325064a9a4b873b571b561b584b353b150b1b781b431b031
private theorem box27029_7_gram53_checked : box27029_7_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram53_run (by decide +kernel)

def box27029_7_gram51 : Tree 12 := .split 8 0x42838430b410a3b8a3b582b380b3b031 1 11 (129744294795492) box27029_7_gram52 box27029_7_gram53
private theorem box27029_7_gram51_checked : box27029_7_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram51_run box27029_7_gram51_left_eq box27029_7_gram51_right_eq box27029_7_gram52_checked box27029_7_gram53_checked

private def box27029_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram50_right.bind (run row27029Orientation.signs 32 0x82b3b253a1723210a287218082b3b2533210218082b3b2533210218082b3b2533210a051218082b3b25332803210804361b0218063b884b382b380b353b150b1b431b031))).map Grid.toRows)
private def box27029_7_gram54_run0 : Option (Grid 12) := box27029_7_gram54_run0Rows.map Grid.ofRows
private theorem box27029_7_gram54_run0_eq : (box27029_7_gram50_right.bind (run row27029Orientation.signs 32 0x82b3b253a1723210a287218082b3b2533210218082b3b2533210218082b3b2533210a051218082b3b25332803210804361b0218063b884b382b380b353b150b1b431b031)) = box27029_7_gram54_run0 := by decide +kernel

private def box27029_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram54_run0.bind (run row27029Orientation.signs 2 0x82b3b253))).map Grid.toRows)
private def box27029_7_gram54_run32 : Option (Grid 12) := box27029_7_gram54_run32Rows.map Grid.ofRows
private theorem box27029_7_gram54_run32_eq : (box27029_7_gram54_run0.bind (run row27029Orientation.signs 2 0x82b3b253)) = box27029_7_gram54_run32 := by decide +kernel

private theorem box27029_7_gram54_run : box27029_7_gram50_right.bind (run row27029Orientation.signs 34 0x82b3b253a1723210a287218082b3b2533210218082b3b2533210218082b3b2533210a051218082b3b25332803210804361b0218063b884b382b380b353b150b1b431b031) = box27029_7_gram54_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x82b3b253a1723210a287218082b3b2533210218082b3b2533210218082b3b2533210a051218082b3b25332803210804361b0218063b884b382b380b353b150b1b431b031 box27029_7_gram54_run0_eq (box27029_7_gram54_run32_eq)

private def box27029_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram54_run32 0 0 1 11 (129744294795492) false).map Grid.toRows)
private def box27029_7_gram54_left : Option (Grid 12) := box27029_7_gram54_leftRows.map Grid.ofRows
private theorem box27029_7_gram54_left_eq : splitChild? row27029Orientation.signs box27029_7_gram54_run32 0 0 1 11 (129744294795492) false = box27029_7_gram54_left := by decide +kernel

private def box27029_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram54_run32 0 0 1 11 (129744294795492) true).map Grid.toRows)
private def box27029_7_gram54_right : Option (Grid 12) := box27029_7_gram54_rightRows.map Grid.ofRows
private theorem box27029_7_gram54_right_eq : splitChild? row27029Orientation.signs box27029_7_gram54_run32 0 0 1 11 (129744294795492) true = box27029_7_gram54_right := by decide +kernel

private def box27029_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram54_left.bind (run row27029Orientation.signs 32 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451762161b02180321093b465b382b3b953814380436372a17260b1762161b0328021803210a28773b593b463b484b354b382b380b3b25376b153b1b431b0312180))).map Grid.toRows)
private def box27029_7_gram55_run0 : Option (Grid 12) := box27029_7_gram55_run0Rows.map Grid.ofRows
private theorem box27029_7_gram55_run0_eq : (box27029_7_gram54_left.bind (run row27029Orientation.signs 32 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451762161b02180321093b465b382b3b953814380436372a17260b1762161b0328021803210a28773b593b463b484b354b382b380b3b25376b153b1b431b0312180)) = box27029_7_gram55_run0 := by decide +kernel

private def box27029_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram55_run0.bind (run row27029Orientation.signs 15 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451))).map Grid.toRows)
private def box27029_7_gram55_run32 : Option (Grid 12) := box27029_7_gram55_run32Rows.map Grid.ofRows
private theorem box27029_7_gram55_run32_eq : (box27029_7_gram55_run0.bind (run row27029Orientation.signs 15 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451)) = box27029_7_gram55_run32 := by decide +kernel

private theorem box27029_7_gram55_run : box27029_7_gram54_left.bind (run row27029Orientation.signs 47 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451762161b02180321093b465b382b3b953814380436372a17260b1762161b0328021803210a28773b593b463b484b354b382b380b3b25376b153b1b431b0312180) = box27029_7_gram55_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451762161b02180321093b465b382b3b953814380436372a17260b1762161b0328021803210a28773b593b463b484b354b382b380b3b25376b153b1b431b0312180 box27029_7_gram55_run0_eq (box27029_7_gram55_run32_eq)

def box27029_7_gram55 : Tree 12 := .close 47 0xb4624231321064a94296a675b26565b364b392b3b963b2536352b281a451762161b02180321093b465b382b3b953814380436372a17260b1762161b0328021803210a28773b593b463b484b354b382b380b3b25376b153b1b431b0312180
private theorem box27029_7_gram55_checked : box27029_7_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram55_run (by decide +kernel)

private def box27029_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram54_right.bind (run row27029Orientation.signs 32 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b865b382b3b25381438043a0826372a07260b170818671762161b021803210a28773b571b561b5a0b484b382b3b25376b165b153b1a0b160b1b781b431b0312180))).map Grid.toRows)
private def box27029_7_gram56_run0 : Option (Grid 12) := box27029_7_gram56_run0Rows.map Grid.ofRows
private theorem box27029_7_gram56_run0_eq : (box27029_7_gram54_right.bind (run row27029Orientation.signs 32 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b865b382b3b25381438043a0826372a07260b170818671762161b021803210a28773b571b561b5a0b484b382b3b25376b165b153b1a0b160b1b781b431b0312180)) = box27029_7_gram56_run0 := by decide +kernel

private def box27029_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram56_run0.bind (run row27029Orientation.signs 16 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b8))).map Grid.toRows)
private def box27029_7_gram56_run32 : Option (Grid 12) := box27029_7_gram56_run32Rows.map Grid.ofRows
private theorem box27029_7_gram56_run32_eq : (box27029_7_gram56_run0.bind (run row27029Orientation.signs 16 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b8)) = box27029_7_gram56_run32 := by decide +kernel

private theorem box27029_7_gram56_run : box27029_7_gram54_right.bind (run row27029Orientation.signs 48 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b865b382b3b25381438043a0826372a07260b170818671762161b021803210a28773b571b561b5a0b484b382b3b25376b165b153b1a0b160b1b781b431b0312180) = box27029_7_gram56_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b865b382b3b25381438043a0826372a07260b170818671762161b021803210a28773b571b561b5a0b484b382b3b25376b165b153b1a0b160b1b781b431b0312180 box27029_7_gram56_run0_eq (box27029_7_gram56_run32_eq)

def box27029_7_gram56 : Tree 12 := .close 48 0xb6436352321064a963b8a67565b364b363528671762161b0a4802180321063b865b382b3b25381438043a0826372a07260b170818671762161b021803210a28773b571b561b5a0b484b382b3b25376b165b153b1a0b160b1b781b431b0312180
private theorem box27029_7_gram56_checked : box27029_7_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram56_run (by decide +kernel)

def box27029_7_gram54 : Tree 12 := .split 34 0x82b3b253a1723210a287218082b3b2533210218082b3b2533210218082b3b2533210a051218082b3b25332803210804361b0218063b884b382b380b353b150b1b431b031 1 11 (129744294795492) box27029_7_gram55 box27029_7_gram56
private theorem box27029_7_gram54_checked : box27029_7_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram54_run box27029_7_gram54_left_eq box27029_7_gram54_right_eq box27029_7_gram55_checked box27029_7_gram56_checked

def box27029_7_gram50 : Tree 12 := .split 1 0xb451 3 11 (-35334103680301) box27029_7_gram51 box27029_7_gram54
private theorem box27029_7_gram50_checked : box27029_7_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram50_run box27029_7_gram50_left_eq box27029_7_gram50_right_eq box27029_7_gram51_checked box27029_7_gram54_checked

private def box27029_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram49_right.bind (run row27029Orientation.signs 23 0x3210735250b18271b451423021305410321063b8a1752175b05376b18671215073b571b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_7_gram57_run0 : Option (Grid 12) := box27029_7_gram57_run0Rows.map Grid.ofRows
private theorem box27029_7_gram57_run0_eq : (box27029_7_gram49_right.bind (run row27029Orientation.signs 23 0x3210735250b18271b451423021305410321063b8a1752175b05376b18671215073b571b561b550b1b781b051b031)) = box27029_7_gram57_run0 := by decide +kernel

private theorem box27029_7_gram57_run : box27029_7_gram49_right.bind (run row27029Orientation.signs 23 0x3210735250b18271b451423021305410321063b8a1752175b05376b18671215073b571b561b550b1b781b051b031) = box27029_7_gram57_run0 :=
  box27029_7_gram57_run0_eq

private def box27029_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram57_run0 0 0 3 11 (-35334103680301) false).map Grid.toRows)
private def box27029_7_gram57_left : Option (Grid 12) := box27029_7_gram57_leftRows.map Grid.ofRows
private theorem box27029_7_gram57_left_eq : splitChild? row27029Orientation.signs box27029_7_gram57_run0 0 0 3 11 (-35334103680301) false = box27029_7_gram57_left := by decide +kernel

private def box27029_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram57_run0 0 0 3 11 (-35334103680301) true).map Grid.toRows)
private def box27029_7_gram57_right : Option (Grid 12) := box27029_7_gram57_rightRows.map Grid.ofRows
private theorem box27029_7_gram57_right_eq : splitChild? row27029Orientation.signs box27029_7_gram57_run0 0 0 3 11 (-35334103680301) true = box27029_7_gram57_right := by decide +kernel

private def box27029_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram57_left.bind (run row27029Orientation.signs 16 0x8043a0724231a28784b354b382b3b253a4b3b4517031a3b873b8a3b554b3b431))).map Grid.toRows)
private def box27029_7_gram58_run0 : Option (Grid 12) := box27029_7_gram58_run0Rows.map Grid.ofRows
private theorem box27029_7_gram58_run0_eq : (box27029_7_gram57_left.bind (run row27029Orientation.signs 16 0x8043a0724231a28784b354b382b3b253a4b3b4517031a3b873b8a3b554b3b431)) = box27029_7_gram58_run0 := by decide +kernel

private theorem box27029_7_gram58_run : box27029_7_gram57_left.bind (run row27029Orientation.signs 16 0x8043a0724231a28784b354b382b3b253a4b3b4517031a3b873b8a3b554b3b431) = box27029_7_gram58_run0 :=
  box27029_7_gram58_run0_eq

private def box27029_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram58_run0 0 0 1 11 (151744030680773) false).map Grid.toRows)
private def box27029_7_gram58_left : Option (Grid 12) := box27029_7_gram58_leftRows.map Grid.ofRows
private theorem box27029_7_gram58_left_eq : splitChild? row27029Orientation.signs box27029_7_gram58_run0 0 0 1 11 (151744030680773) false = box27029_7_gram58_left := by decide +kernel

private def box27029_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram58_run0 0 0 1 11 (151744030680773) true).map Grid.toRows)
private def box27029_7_gram58_right : Option (Grid 12) := box27029_7_gram58_rightRows.map Grid.ofRows
private theorem box27029_7_gram58_right_eq : splitChild? row27029Orientation.signs box27029_7_gram58_run0 0 0 1 11 (151744030680773) true = box27029_7_gram58_right := by decide +kernel

private def box27029_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram58_left.bind (run row27029Orientation.signs 32 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a3726372325082b3a283b25350b1a3b482b38271b451a3413250217554b3b253b043745276b150b1a481b45142503250a1b571b584b354b3b04350b1b451b431b031))).map Grid.toRows)
private def box27029_7_gram59_run0 : Option (Grid 12) := box27029_7_gram59_run0Rows.map Grid.ofRows
private theorem box27029_7_gram59_run0_eq : (box27029_7_gram58_left.bind (run row27029Orientation.signs 32 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a3726372325082b3a283b25350b1a3b482b38271b451a3413250217554b3b253b043745276b150b1a481b45142503250a1b571b584b354b3b04350b1b451b431b031)) = box27029_7_gram59_run0 := by decide +kernel

private def box27029_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram59_run0.bind (run row27029Orientation.signs 32 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a372))).map Grid.toRows)
private def box27029_7_gram59_run32 : Option (Grid 12) := box27029_7_gram59_run32Rows.map Grid.ofRows
private theorem box27029_7_gram59_run32_eq : (box27029_7_gram59_run0.bind (run row27029Orientation.signs 32 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a372)) = box27029_7_gram59_run32 := by decide +kernel

private def box27029_7_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram59_run32.bind (run row27029Orientation.signs 8 0x312032b663b4b253637276427481b271))).map Grid.toRows)
private def box27029_7_gram59_run64 : Option (Grid 12) := box27029_7_gram59_run64Rows.map Grid.ofRows
private theorem box27029_7_gram59_run64_eq : (box27029_7_gram59_run32.bind (run row27029Orientation.signs 8 0x312032b663b4b253637276427481b271)) = box27029_7_gram59_run64 := by decide +kernel

private theorem box27029_7_gram59_run : box27029_7_gram58_left.bind (run row27029Orientation.signs 72 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a3726372325082b3a283b25350b1a3b482b38271b451a3413250217554b3b253b043745276b150b1a481b45142503250a1b571b584b354b3b04350b1b451b431b031) = box27029_7_gram59_run64 :=
  run_from_eq row27029Orientation.signs 32 40 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a3726372325082b3a283b25350b1a3b482b38271b451a3413250217554b3b253b043745276b150b1a481b45142503250a1b571b584b354b3b04350b1b451b431b031 box27029_7_gram59_run0_eq (run_from_eq row27029Orientation.signs 32 8 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a372 box27029_7_gram59_run32_eq (box27029_7_gram59_run64_eq))

def box27029_7_gram59 : Tree 12 := .close 72 0x312032b663b4b253637276427481b271b4517431423132502130541064a932a842b673a5a3b4a6b3a4b384b382b3b253a253a382a372637250b1b451541064a952a773a5a6b3a4b382b3a283b043a3726372325082b3a283b25350b1a3b482b38271b451a3413250217554b3b253b043745276b150b1a481b45142503250a1b571b584b354b3b04350b1b451b431b031
private theorem box27029_7_gram59_checked : box27029_7_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram59_run (by decide +kernel)

private def box27029_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram58_right.bind (run row27029Orientation.signs 32 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a873a5a3b4a0b465b382b3b253a2538043a3726372a07265b1b4517031a280a350325064b9a4b873b861b5a0b484b381b380b354b150b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_7_gram60_run0 : Option (Grid 12) := box27029_7_gram60_run0Rows.map Grid.ofRows
private theorem box27029_7_gram60_run0_eq : (box27029_7_gram58_right.bind (run row27029Orientation.signs 32 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a873a5a3b4a0b465b382b3b253a2538043a3726372a07265b1b4517031a280a350325064b9a4b873b861b5a0b484b381b380b354b150b1b781b451b051b431b031)) = box27029_7_gram60_run0 := by decide +kernel

private def box27029_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram60_run0.bind (run row27029Orientation.signs 26 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a8))).map Grid.toRows)
private def box27029_7_gram60_run32 : Option (Grid 12) := box27029_7_gram60_run32Rows.map Grid.ofRows
private theorem box27029_7_gram60_run32_eq : (box27029_7_gram60_run0.bind (run row27029Orientation.signs 26 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a8)) = box27029_7_gram60_run32 := by decide +kernel

private theorem box27029_7_gram60_run : box27029_7_gram58_right.bind (run row27029Orientation.signs 58 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a873a5a3b4a0b465b382b3b253a2538043a3726372a07265b1b4517031a280a350325064b9a4b873b861b5a0b484b381b380b354b150b1b781b451b051b431b031) = box27029_7_gram60_run32 :=
  run_from_eq row27029Orientation.signs 32 26 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a873a5a3b4a0b465b382b3b253a2538043a3726372a07265b1b4517031a280a350325064b9a4b873b861b5a0b484b381b380b354b150b1b781b451b051b431b031 box27029_7_gram60_run0_eq (box27029_7_gram60_run32_eq)

def box27029_7_gram60 : Tree 12 := .close 58 0x40a8a496a694a6b3a4b364b380a3ba5363b280a2a382a07263527052a832b271a27182715271b25170316321532184a0213032a873a5a3b4a0b465b382b3b253a2538043a3726372a07265b1b4517031a280a350325064b9a4b873b861b5a0b484b381b380b354b150b1b781b451b051b431b031
private theorem box27029_7_gram60_checked : box27029_7_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram60_run (by decide +kernel)

def box27029_7_gram58 : Tree 12 := .split 16 0x8043a0724231a28784b354b382b3b253a4b3b4517031a3b873b8a3b554b3b431 1 11 (151744030680773) box27029_7_gram59 box27029_7_gram60
private theorem box27029_7_gram58_checked : box27029_7_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram58_run box27029_7_gram58_left_eq box27029_7_gram58_right_eq box27029_7_gram59_checked box27029_7_gram60_checked

private def box27029_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram57_right.bind (run row27029Orientation.signs 32 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352703250b1b45121803210a28765b354b382b3b283b25363522180321065b380b3b053804365b2637250b1218063b873b584b382b380b3b283b253b053b043b431))).map Grid.toRows)
private def box27029_7_gram61_run0 : Option (Grid 12) := box27029_7_gram61_run0Rows.map Grid.ofRows
private theorem box27029_7_gram61_run0_eq : (box27029_7_gram57_right.bind (run row27029Orientation.signs 32 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352703250b1b45121803210a28765b354b382b3b283b25363522180321065b380b3b053804365b2637250b1218063b873b584b382b380b3b283b253b053b043b431)) = box27029_7_gram61_run0 := by decide +kernel

private def box27029_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram61_run0.bind (run row27029Orientation.signs 32 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352))).map Grid.toRows)
private def box27029_7_gram61_run32 : Option (Grid 12) := box27029_7_gram61_run32Rows.map Grid.ofRows
private theorem box27029_7_gram61_run32_eq : (box27029_7_gram61_run0.bind (run row27029Orientation.signs 32 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352)) = box27029_7_gram61_run32 := by decide +kernel

private def box27029_7_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram61_run32.bind (run row27029Orientation.signs 32 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b765))).map Grid.toRows)
private def box27029_7_gram61_run64 : Option (Grid 12) := box27029_7_gram61_run64Rows.map Grid.ofRows
private theorem box27029_7_gram61_run64_eq : (box27029_7_gram61_run32.bind (run row27029Orientation.signs 32 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b765)) = box27029_7_gram61_run64 := by decide +kernel

private def box27029_7_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram61_run64.bind (run row27029Orientation.signs 21 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130))).map Grid.toRows)
private def box27029_7_gram61_run96 : Option (Grid 12) := box27029_7_gram61_run96Rows.map Grid.ofRows
private theorem box27029_7_gram61_run96_eq : (box27029_7_gram61_run64.bind (run row27029Orientation.signs 21 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130)) = box27029_7_gram61_run96 := by decide +kernel

private theorem box27029_7_gram61_run : box27029_7_gram57_right.bind (run row27029Orientation.signs 117 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352703250b1b45121803210a28765b354b382b3b283b25363522180321065b380b3b053804365b2637250b1218063b873b584b382b380b3b283b253b053b043b431) = box27029_7_gram61_run96 :=
  run_from_eq row27029Orientation.signs 32 85 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352703250b1b45121803210a28765b354b382b3b283b25363522180321065b380b3b053804365b2637250b1218063b873b584b382b380b3b283b253b053b043b431 box27029_7_gram61_run0_eq (run_from_eq row27029Orientation.signs 32 53 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352 box27029_7_gram61_run32_eq (run_from_eq row27029Orientation.signs 32 21 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b765 box27029_7_gram61_run64_eq (box27029_7_gram61_run96_eq)))

def box27029_7_gram61 : Tree 12 := .close 117 0x64a0a64064a9a496a0b4a694a6b3a4b364b3b4636053a382a082a3726352605250b1a2718271b4512130321064a9a6b8a3b832b852a7ba752175b76586b365b3a4b354b382b3b253a37273526352a2718271b45121803210a3b863b832b8a28771b5ba75a1752175b76565b354b382b380b3b253b053a172a072635250b186718271b451321063b871b52175b76565b354b363528671b4512180321071b565b354b380b3b053b7526352703250b1b45121803210a28765b354b382b3b283b25363522180321065b380b3b053804365b2637250b1218063b873b584b382b380b3b283b253b053b043b431
private theorem box27029_7_gram61_checked : box27029_7_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram61_run (by decide +kernel)

def box27029_7_gram57 : Tree 12 := .split 23 0x3210735250b18271b451423021305410321063b8a1752175b05376b18671215073b571b561b550b1b781b051b031 3 11 (-35334103680301) box27029_7_gram58 box27029_7_gram61
private theorem box27029_7_gram57_checked : box27029_7_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram57_run box27029_7_gram57_left_eq box27029_7_gram57_right_eq box27029_7_gram58_checked box27029_7_gram61_checked

def box27029_7_gram49 : Tree 12 := .split 0 0x0 1 11 (140744162738133) box27029_7_gram50 box27029_7_gram57
private theorem box27029_7_gram49_checked : box27029_7_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram49_run box27029_7_gram49_left_eq box27029_7_gram49_right_eq box27029_7_gram50_checked box27029_7_gram57_checked

def box27029_7_gram37 : Tree 12 := .split 4 0x8671a1b571b5b051 3 11 (-49521605887822) box27029_7_gram38 box27029_7_gram49
theorem box27029_7_gram37_checked : box27029_7_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram37_run box27029_7_gram37_left_eq box27029_7_gram37_right_eq box27029_7_gram38_checked box27029_7_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
