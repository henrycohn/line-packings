module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.Bounds

/-! # Gram checks for row 27654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram0_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_3_gram42_run0 : Option (Grid 12) := box27654_3_gram42_run0Rows.map Grid.ofRows
private theorem box27654_3_gram42_run0_eq : (box27654_3_gram0_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_3_gram42_run0 := by decide +kernel

private theorem box27654_3_gram42_run : box27654_3_gram0_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_3_gram42_run0 :=
  box27654_3_gram42_run0_eq

private def box27654_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram42_run0 0 0 1 7 (-90017604829066) false).map Grid.toRows)
private def box27654_3_gram42_left : Option (Grid 12) := box27654_3_gram42_leftRows.map Grid.ofRows
private theorem box27654_3_gram42_left_eq : splitChild? row27654Orientation.signs box27654_3_gram42_run0 0 0 1 7 (-90017604829066) false = box27654_3_gram42_left := by decide +kernel

private def box27654_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram42_run0 0 0 1 7 (-90017604829066) true).map Grid.toRows)
private def box27654_3_gram42_right : Option (Grid 12) := box27654_3_gram42_rightRows.map Grid.ofRows
private theorem box27654_3_gram42_right_eq : splitChild? row27654Orientation.signs box27654_3_gram42_run0 0 0 1 7 (-90017604829066) true = box27654_3_gram42_right := by decide +kernel

private theorem box27654_3_gram43_run : box27654_3_gram42_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram42_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram42_left

private def box27654_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram42_left 0 0 0 7 (144501104628045) false).map Grid.toRows)
private def box27654_3_gram43_left : Option (Grid 12) := box27654_3_gram43_leftRows.map Grid.ofRows
private theorem box27654_3_gram43_left_eq : splitChild? row27654Orientation.signs box27654_3_gram42_left 0 0 0 7 (144501104628045) false = box27654_3_gram43_left := by decide +kernel

private def box27654_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram42_left 0 0 0 7 (144501104628045) true).map Grid.toRows)
private def box27654_3_gram43_right : Option (Grid 12) := box27654_3_gram43_rightRows.map Grid.ofRows
private theorem box27654_3_gram43_right_eq : splitChild? row27654Orientation.signs box27654_3_gram42_left 0 0 0 7 (144501104628045) true = box27654_3_gram43_right := by decide +kernel

private theorem box27654_3_gram44_run : box27654_3_gram43_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram43_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram43_left

private def box27654_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram43_left 0 0 1 7 (-117204987918585) false).map Grid.toRows)
private def box27654_3_gram44_left : Option (Grid 12) := box27654_3_gram44_leftRows.map Grid.ofRows
private theorem box27654_3_gram44_left_eq : splitChild? row27654Orientation.signs box27654_3_gram43_left 0 0 1 7 (-117204987918585) false = box27654_3_gram44_left := by decide +kernel

private def box27654_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram43_left 0 0 1 7 (-117204987918585) true).map Grid.toRows)
private def box27654_3_gram44_right : Option (Grid 12) := box27654_3_gram44_rightRows.map Grid.ofRows
private theorem box27654_3_gram44_right_eq : splitChild? row27654Orientation.signs box27654_3_gram43_left 0 0 1 7 (-117204987918585) true = box27654_3_gram44_right := by decide +kernel

private def box27654_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram44_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram45_run0 : Option (Grid 12) := box27654_3_gram45_run0Rows.map Grid.ofRows
private theorem box27654_3_gram45_run0_eq : (box27654_3_gram44_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram45_run0 := by decide +kernel

private theorem box27654_3_gram45_run : box27654_3_gram44_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram45_run0 :=
  box27654_3_gram45_run0_eq

def box27654_3_gram45 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram45_checked : box27654_3_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram45_run (by decide +kernel)

private def box27654_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram44_right.bind (run row27654Orientation.signs 5 0x73415341435054715071))).map Grid.toRows)
private def box27654_3_gram46_run0 : Option (Grid 12) := box27654_3_gram46_run0Rows.map Grid.ofRows
private theorem box27654_3_gram46_run0_eq : (box27654_3_gram44_right.bind (run row27654Orientation.signs 5 0x73415341435054715071)) = box27654_3_gram46_run0 := by decide +kernel

private theorem box27654_3_gram46_run : box27654_3_gram44_right.bind (run row27654Orientation.signs 5 0x73415341435054715071) = box27654_3_gram46_run0 :=
  box27654_3_gram46_run0_eq

private def box27654_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram46_run0 0 0 0 7 (127899503572980) false).map Grid.toRows)
private def box27654_3_gram46_left : Option (Grid 12) := box27654_3_gram46_leftRows.map Grid.ofRows
private theorem box27654_3_gram46_left_eq : splitChild? row27654Orientation.signs box27654_3_gram46_run0 0 0 0 7 (127899503572980) false = box27654_3_gram46_left := by decide +kernel

private def box27654_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram46_run0 0 0 0 7 (127899503572980) true).map Grid.toRows)
private def box27654_3_gram46_right : Option (Grid 12) := box27654_3_gram46_rightRows.map Grid.ofRows
private theorem box27654_3_gram46_right_eq : splitChild? row27654Orientation.signs box27654_3_gram46_run0 0 0 0 7 (127899503572980) true = box27654_3_gram46_right := by decide +kernel

private def box27654_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram46_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310))).map Grid.toRows)
private def box27654_3_gram47_run0 : Option (Grid 12) := box27654_3_gram47_run0Rows.map Grid.ofRows
private theorem box27654_3_gram47_run0_eq : (box27654_3_gram46_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310)) = box27654_3_gram47_run0 := by decide +kernel

private theorem box27654_3_gram47_run : box27654_3_gram46_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310) = box27654_3_gram47_run0 :=
  box27654_3_gram47_run0_eq

private def box27654_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram47_run0 0 0 1 7 (-103611296373826) false).map Grid.toRows)
private def box27654_3_gram47_left : Option (Grid 12) := box27654_3_gram47_leftRows.map Grid.ofRows
private theorem box27654_3_gram47_left_eq : splitChild? row27654Orientation.signs box27654_3_gram47_run0 0 0 1 7 (-103611296373826) false = box27654_3_gram47_left := by decide +kernel

private def box27654_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram47_run0 0 0 1 7 (-103611296373826) true).map Grid.toRows)
private def box27654_3_gram47_right : Option (Grid 12) := box27654_3_gram47_rightRows.map Grid.ofRows
private theorem box27654_3_gram47_right_eq : splitChild? row27654Orientation.signs box27654_3_gram47_run0 0 0 1 7 (-103611296373826) true = box27654_3_gram47_right := by decide +kernel

private def box27654_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram47_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram48_run0 : Option (Grid 12) := box27654_3_gram48_run0Rows.map Grid.ofRows
private theorem box27654_3_gram48_run0_eq : (box27654_3_gram47_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram48_run0 := by decide +kernel

private theorem box27654_3_gram48_run : box27654_3_gram47_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram48_run0 :=
  box27654_3_gram48_run0_eq

def box27654_3_gram48 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram48_checked : box27654_3_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram48_run (by decide +kernel)

private def box27654_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram47_right.bind (run row27654Orientation.signs 31 0xa0949053a071a741a490954050a9a0b790a5a475a175a7b4a0b4b072b281a4909540a495b175a0b49053b072b532b281a451534132509540b17554715071))).map Grid.toRows)
private def box27654_3_gram49_run0 : Option (Grid 12) := box27654_3_gram49_run0Rows.map Grid.ofRows
private theorem box27654_3_gram49_run0_eq : (box27654_3_gram47_right.bind (run row27654Orientation.signs 31 0xa0949053a071a741a490954050a9a0b790a5a475a175a7b4a0b4b072b281a4909540a495b175a0b49053b072b532b281a451534132509540b17554715071)) = box27654_3_gram49_run0 := by decide +kernel

private theorem box27654_3_gram49_run : box27654_3_gram47_right.bind (run row27654Orientation.signs 31 0xa0949053a071a741a490954050a9a0b790a5a475a175a7b4a0b4b072b281a4909540a495b175a0b49053b072b532b281a451534132509540b17554715071) = box27654_3_gram49_run0 :=
  box27654_3_gram49_run0_eq

def box27654_3_gram49 : Tree 12 := .close 31 0xa0949053a071a741a490954050a9a0b790a5a475a175a7b4a0b4b072b281a4909540a495b175a0b49053b072b532b281a451534132509540b17554715071
private theorem box27654_3_gram49_checked : box27654_3_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram49_run (by decide +kernel)

def box27654_3_gram47 : Tree 12 := .split 11 0xb532b281b175b352b532b28787213270b17021707310 1 7 (-103611296373826) box27654_3_gram48 box27654_3_gram49
private theorem box27654_3_gram47_checked : box27654_3_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram47_run box27654_3_gram47_left_eq box27654_3_gram47_right_eq box27654_3_gram48_checked box27654_3_gram49_checked

private def box27654_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram46_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram50_run0 : Option (Grid 12) := box27654_3_gram50_run0Rows.map Grid.ofRows
private theorem box27654_3_gram50_run0_eq : (box27654_3_gram46_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram50_run0 := by decide +kernel

private theorem box27654_3_gram50_run : box27654_3_gram46_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram50_run0 :=
  box27654_3_gram50_run0_eq

def box27654_3_gram50 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram50_checked : box27654_3_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram50_run (by decide +kernel)

def box27654_3_gram46 : Tree 12 := .split 5 0x73415341435054715071 0 7 (127899503572980) box27654_3_gram47 box27654_3_gram50
private theorem box27654_3_gram46_checked : box27654_3_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram46_run box27654_3_gram46_left_eq box27654_3_gram46_right_eq box27654_3_gram47_checked box27654_3_gram50_checked

def box27654_3_gram44 : Tree 12 := .split 0 0x0 1 7 (-117204987918585) box27654_3_gram45 box27654_3_gram46
private theorem box27654_3_gram44_checked : box27654_3_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram44_run box27654_3_gram44_left_eq box27654_3_gram44_right_eq box27654_3_gram45_checked box27654_3_gram46_checked

private def box27654_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram43_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram51_run0 : Option (Grid 12) := box27654_3_gram51_run0Rows.map Grid.ofRows
private theorem box27654_3_gram51_run0_eq : (box27654_3_gram43_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram51_run0 := by decide +kernel

private theorem box27654_3_gram51_run : box27654_3_gram43_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram51_run0 :=
  box27654_3_gram51_run0_eq

def box27654_3_gram51 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram51_checked : box27654_3_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram51_run (by decide +kernel)

def box27654_3_gram43 : Tree 12 := .split 0 0x0 0 7 (144501104628045) box27654_3_gram44 box27654_3_gram51
private theorem box27654_3_gram43_checked : box27654_3_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram43_run box27654_3_gram43_left_eq box27654_3_gram43_right_eq box27654_3_gram44_checked box27654_3_gram51_checked

private theorem box27654_3_gram52_run : box27654_3_gram42_right.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram42_right :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram42_right

private def box27654_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram42_right 0 0 0 7 (158281764642080) false).map Grid.toRows)
private def box27654_3_gram52_left : Option (Grid 12) := box27654_3_gram52_leftRows.map Grid.ofRows
private theorem box27654_3_gram52_left_eq : splitChild? row27654Orientation.signs box27654_3_gram42_right 0 0 0 7 (158281764642080) false = box27654_3_gram52_left := by decide +kernel

private def box27654_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram42_right 0 0 0 7 (158281764642080) true).map Grid.toRows)
private def box27654_3_gram52_right : Option (Grid 12) := box27654_3_gram52_rightRows.map Grid.ofRows
private theorem box27654_3_gram52_right_eq : splitChild? row27654Orientation.signs box27654_3_gram42_right 0 0 0 7 (158281764642080) true = box27654_3_gram52_right := by decide +kernel

private theorem box27654_3_gram53_run : box27654_3_gram52_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram52_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram52_left

private def box27654_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram52_left 0 0 1 7 (-53422934992854) false).map Grid.toRows)
private def box27654_3_gram53_left : Option (Grid 12) := box27654_3_gram53_leftRows.map Grid.ofRows
private theorem box27654_3_gram53_left_eq : splitChild? row27654Orientation.signs box27654_3_gram52_left 0 0 1 7 (-53422934992854) false = box27654_3_gram53_left := by decide +kernel

private def box27654_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram52_left 0 0 1 7 (-53422934992854) true).map Grid.toRows)
private def box27654_3_gram53_right : Option (Grid 12) := box27654_3_gram53_rightRows.map Grid.ofRows
private theorem box27654_3_gram53_right_eq : splitChild? row27654Orientation.signs box27654_3_gram52_left 0 0 1 7 (-53422934992854) true = box27654_3_gram53_right := by decide +kernel

private theorem box27654_3_gram54_run : box27654_3_gram53_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram53_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram53_left

private def box27654_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram53_left 0 0 0 7 (134789833579998) false).map Grid.toRows)
private def box27654_3_gram54_left : Option (Grid 12) := box27654_3_gram54_leftRows.map Grid.ofRows
private theorem box27654_3_gram54_left_eq : splitChild? row27654Orientation.signs box27654_3_gram53_left 0 0 0 7 (134789833579998) false = box27654_3_gram54_left := by decide +kernel

private def box27654_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram53_left 0 0 0 7 (134789833579998) true).map Grid.toRows)
private def box27654_3_gram54_right : Option (Grid 12) := box27654_3_gram54_rightRows.map Grid.ofRows
private theorem box27654_3_gram54_right_eq : splitChild? row27654Orientation.signs box27654_3_gram53_left 0 0 0 7 (134789833579998) true = box27654_3_gram54_right := by decide +kernel

private theorem box27654_3_gram55_run : box27654_3_gram54_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram54_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram54_left

private def box27654_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram54_left 0 0 1 7 (-71720269910960) false).map Grid.toRows)
private def box27654_3_gram55_left : Option (Grid 12) := box27654_3_gram55_leftRows.map Grid.ofRows
private theorem box27654_3_gram55_left_eq : splitChild? row27654Orientation.signs box27654_3_gram54_left 0 0 1 7 (-71720269910960) false = box27654_3_gram55_left := by decide +kernel

private def box27654_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram54_left 0 0 1 7 (-71720269910960) true).map Grid.toRows)
private def box27654_3_gram55_right : Option (Grid 12) := box27654_3_gram55_rightRows.map Grid.ofRows
private theorem box27654_3_gram55_right_eq : splitChild? row27654Orientation.signs box27654_3_gram54_left 0 0 1 7 (-71720269910960) true = box27654_3_gram55_right := by decide +kernel

private theorem box27654_3_gram56_run : box27654_3_gram55_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram55_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram55_left

private def box27654_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram55_left 0 0 0 7 (123043868048957) false).map Grid.toRows)
private def box27654_3_gram56_left : Option (Grid 12) := box27654_3_gram56_leftRows.map Grid.ofRows
private theorem box27654_3_gram56_left_eq : splitChild? row27654Orientation.signs box27654_3_gram55_left 0 0 0 7 (123043868048957) false = box27654_3_gram56_left := by decide +kernel

private def box27654_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram55_left 0 0 0 7 (123043868048957) true).map Grid.toRows)
private def box27654_3_gram56_right : Option (Grid 12) := box27654_3_gram56_rightRows.map Grid.ofRows
private theorem box27654_3_gram56_right_eq : splitChild? row27654Orientation.signs box27654_3_gram55_left 0 0 0 7 (123043868048957) true = box27654_3_gram56_right := by decide +kernel

private theorem box27654_3_gram57_run : box27654_3_gram56_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram56_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram56_left

private def box27654_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram56_left 0 0 1 7 (-80868937370013) false).map Grid.toRows)
private def box27654_3_gram57_left : Option (Grid 12) := box27654_3_gram57_leftRows.map Grid.ofRows
private theorem box27654_3_gram57_left_eq : splitChild? row27654Orientation.signs box27654_3_gram56_left 0 0 1 7 (-80868937370013) false = box27654_3_gram57_left := by decide +kernel

private def box27654_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram56_left 0 0 1 7 (-80868937370013) true).map Grid.toRows)
private def box27654_3_gram57_right : Option (Grid 12) := box27654_3_gram57_rightRows.map Grid.ofRows
private theorem box27654_3_gram57_right_eq : splitChild? row27654Orientation.signs box27654_3_gram56_left 0 0 1 7 (-80868937370013) true = box27654_3_gram57_right := by decide +kernel

private def box27654_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram57_left.bind (run row27654Orientation.signs 32 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a4909540a495a295b17592539053b352a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310))).map Grid.toRows)
private def box27654_3_gram58_run0 : Option (Grid 12) := box27654_3_gram58_run0Rows.map Grid.ofRows
private theorem box27654_3_gram58_run0_eq : (box27654_3_gram57_left.bind (run row27654Orientation.signs 32 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a4909540a495a295b17592539053b352a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310)) = box27654_3_gram58_run0 := by decide +kernel

private def box27654_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram58_run0.bind (run row27654Orientation.signs 32 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a490))).map Grid.toRows)
private def box27654_3_gram58_run32 : Option (Grid 12) := box27654_3_gram58_run32Rows.map Grid.ofRows
private theorem box27654_3_gram58_run32_eq : (box27654_3_gram58_run0.bind (run row27654Orientation.signs 32 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a490)) = box27654_3_gram58_run32 := by decide +kernel

private def box27654_3_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram58_run32.bind (run row27654Orientation.signs 17 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540))).map Grid.toRows)
private def box27654_3_gram58_run64 : Option (Grid 12) := box27654_3_gram58_run64Rows.map Grid.ofRows
private theorem box27654_3_gram58_run64_eq : (box27654_3_gram58_run32.bind (run row27654Orientation.signs 17 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540)) = box27654_3_gram58_run64 := by decide +kernel

private theorem box27654_3_gram58_run : box27654_3_gram57_left.bind (run row27654Orientation.signs 81 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a4909540a495a295b17592539053b352a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310) = box27654_3_gram58_run64 :=
  run_from_eq row27654Orientation.signs 32 49 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a4909540a495a295b17592539053b352a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310 box27654_3_gram58_run0_eq (run_from_eq row27654Orientation.signs 32 17 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a490 box27654_3_gram58_run32_eq (box27654_3_gram58_run64_eq))

private def box27654_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram58_run64 0 0 0 7 (117170885283436) false).map Grid.toRows)
private def box27654_3_gram58_left : Option (Grid 12) := box27654_3_gram58_leftRows.map Grid.ofRows
private theorem box27654_3_gram58_left_eq : splitChild? row27654Orientation.signs box27654_3_gram58_run64 0 0 0 7 (117170885283436) false = box27654_3_gram58_left := by decide +kernel

private def box27654_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram58_run64 0 0 0 7 (117170885283436) true).map Grid.toRows)
private def box27654_3_gram58_right : Option (Grid 12) := box27654_3_gram58_rightRows.map Grid.ofRows
private theorem box27654_3_gram58_right_eq : splitChild? row27654Orientation.signs box27654_3_gram58_run64 0 0 0 7 (117170885283436) true = box27654_3_gram58_right := by decide +kernel

private def box27654_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram58_left.bind (run row27654Orientation.signs 23 0xa51050a9a095a175a7b4a0b4b072b281a490a097a475b175a7b4a0b4b072b532b281a4903270b170217097407310))).map Grid.toRows)
private def box27654_3_gram59_run0 : Option (Grid 12) := box27654_3_gram59_run0Rows.map Grid.ofRows
private theorem box27654_3_gram59_run0_eq : (box27654_3_gram58_left.bind (run row27654Orientation.signs 23 0xa51050a9a095a175a7b4a0b4b072b281a490a097a475b175a7b4a0b4b072b532b281a4903270b170217097407310)) = box27654_3_gram59_run0 := by decide +kernel

private theorem box27654_3_gram59_run : box27654_3_gram58_left.bind (run row27654Orientation.signs 23 0xa51050a9a095a175a7b4a0b4b072b281a490a097a475b175a7b4a0b4b072b532b281a4903270b170217097407310) = box27654_3_gram59_run0 :=
  box27654_3_gram59_run0_eq

def box27654_3_gram59 : Tree 12 := .close 23 0xa51050a9a095a175a7b4a0b4b072b281a490a097a475b175a7b4a0b4b072b532b281a4903270b170217097407310
private theorem box27654_3_gram59_checked : box27654_3_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram59_run (by decide +kernel)

private def box27654_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram58_right.bind (run row27654Orientation.signs 8 0x50a9a095a0b4b072b2815071b1702170))).map Grid.toRows)
private def box27654_3_gram60_run0 : Option (Grid 12) := box27654_3_gram60_run0Rows.map Grid.ofRows
private theorem box27654_3_gram60_run0_eq : (box27654_3_gram58_right.bind (run row27654Orientation.signs 8 0x50a9a095a0b4b072b2815071b1702170)) = box27654_3_gram60_run0 := by decide +kernel

private theorem box27654_3_gram60_run : box27654_3_gram58_right.bind (run row27654Orientation.signs 8 0x50a9a095a0b4b072b2815071b1702170) = box27654_3_gram60_run0 :=
  box27654_3_gram60_run0_eq

def box27654_3_gram60 : Tree 12 := .close 8 0x50a9a095a0b4b072b2815071b1702170
private theorem box27654_3_gram60_checked : box27654_3_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram60_run (by decide +kernel)

def box27654_3_gram58 : Tree 12 := .split 81 0xa475a7b4a051a490a475a175a7b49753a052a490a295a475a7b4a0b49253a4909540a475a7b4a0b49053b072a052b281a490a475b175a7b4a0b4a490a295a475a7b4a0b492539540a475a7b4a490a475a7b49053b352a052b532b281b071a451a4909540a495a295b17592539053b352a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310 0 7 (117170885283436) box27654_3_gram59 box27654_3_gram60
private theorem box27654_3_gram58_checked : box27654_3_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram58_run box27654_3_gram58_left_eq box27654_3_gram58_right_eq box27654_3_gram59_checked box27654_3_gram60_checked

private def box27654_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram57_right.bind (run row27654Orientation.signs 4 0xb174547150719741))).map Grid.toRows)
private def box27654_3_gram61_run0 : Option (Grid 12) := box27654_3_gram61_run0Rows.map Grid.ofRows
private theorem box27654_3_gram61_run0_eq : (box27654_3_gram57_right.bind (run row27654Orientation.signs 4 0xb174547150719741)) = box27654_3_gram61_run0 := by decide +kernel

private theorem box27654_3_gram61_run : box27654_3_gram57_right.bind (run row27654Orientation.signs 4 0xb174547150719741) = box27654_3_gram61_run0 :=
  box27654_3_gram61_run0_eq

private def box27654_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram61_run0 0 0 0 7 (117170885283436) false).map Grid.toRows)
private def box27654_3_gram61_left : Option (Grid 12) := box27654_3_gram61_leftRows.map Grid.ofRows
private theorem box27654_3_gram61_left_eq : splitChild? row27654Orientation.signs box27654_3_gram61_run0 0 0 0 7 (117170885283436) false = box27654_3_gram61_left := by decide +kernel

private def box27654_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram61_run0 0 0 0 7 (117170885283436) true).map Grid.toRows)
private def box27654_3_gram61_right : Option (Grid 12) := box27654_3_gram61_rightRows.map Grid.ofRows
private theorem box27654_3_gram61_right_eq : splitChild? row27654Orientation.signs box27654_3_gram61_run0 0 0 0 7 (117170885283436) true = box27654_3_gram61_right := by decide +kernel

private def box27654_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram61_left.bind (run row27654Orientation.signs 8 0x40a9a4b7a795a4759740954050744071))).map Grid.toRows)
private def box27654_3_gram62_run0 : Option (Grid 12) := box27654_3_gram62_run0Rows.map Grid.ofRows
private theorem box27654_3_gram62_run0_eq : (box27654_3_gram61_left.bind (run row27654Orientation.signs 8 0x40a9a4b7a795a4759740954050744071)) = box27654_3_gram62_run0 := by decide +kernel

private theorem box27654_3_gram62_run : box27654_3_gram61_left.bind (run row27654Orientation.signs 8 0x40a9a4b7a795a4759740954050744071) = box27654_3_gram62_run0 :=
  box27654_3_gram62_run0_eq

def box27654_3_gram62 : Tree 12 := .close 8 0x40a9a4b7a795a4759740954050744071
private theorem box27654_3_gram62_checked : box27654_3_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram61_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram62_run (by decide +kernel)

private def box27654_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram61_right.bind (run row27654Orientation.signs 23 0x954085ba9053a8b2a052b532a2959253b3523270954090537341534143509540b287b28150718721b17021707310))).map Grid.toRows)
private def box27654_3_gram63_run0 : Option (Grid 12) := box27654_3_gram63_run0Rows.map Grid.ofRows
private theorem box27654_3_gram63_run0_eq : (box27654_3_gram61_right.bind (run row27654Orientation.signs 23 0x954085ba9053a8b2a052b532a2959253b3523270954090537341534143509540b287b28150718721b17021707310)) = box27654_3_gram63_run0 := by decide +kernel

private theorem box27654_3_gram63_run : box27654_3_gram61_right.bind (run row27654Orientation.signs 23 0x954085ba9053a8b2a052b532a2959253b3523270954090537341534143509540b287b28150718721b17021707310) = box27654_3_gram63_run0 :=
  box27654_3_gram63_run0_eq

private def box27654_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram63_run0 0 0 1 7 (-76294603640487) false).map Grid.toRows)
private def box27654_3_gram63_left : Option (Grid 12) := box27654_3_gram63_leftRows.map Grid.ofRows
private theorem box27654_3_gram63_left_eq : splitChild? row27654Orientation.signs box27654_3_gram63_run0 0 0 1 7 (-76294603640487) false = box27654_3_gram63_left := by decide +kernel

private def box27654_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram63_run0 0 0 1 7 (-76294603640487) true).map Grid.toRows)
private def box27654_3_gram63_right : Option (Grid 12) := box27654_3_gram63_rightRows.map Grid.ofRows
private theorem box27654_3_gram63_right_eq : splitChild? row27654Orientation.signs box27654_3_gram63_run0 0 0 1 7 (-76294603640487) true = box27654_3_gram63_right := by decide +kernel

private def box27654_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram63_left.bind (run row27654Orientation.signs 19 0xb094b983b3829852b352b9a0b2703270b540b0a5a0959053b072b28150717341b17021707310))).map Grid.toRows)
private def box27654_3_gram64_run0 : Option (Grid 12) := box27654_3_gram64_run0Rows.map Grid.ofRows
private theorem box27654_3_gram64_run0_eq : (box27654_3_gram63_left.bind (run row27654Orientation.signs 19 0xb094b983b3829852b352b9a0b2703270b540b0a5a0959053b072b28150717341b17021707310)) = box27654_3_gram64_run0 := by decide +kernel

private theorem box27654_3_gram64_run : box27654_3_gram63_left.bind (run row27654Orientation.signs 19 0xb094b983b3829852b352b9a0b2703270b540b0a5a0959053b072b28150717341b17021707310) = box27654_3_gram64_run0 :=
  box27654_3_gram64_run0_eq

def box27654_3_gram64 : Tree 12 := .close 19 0xb094b983b3829852b352b9a0b2703270b540b0a5a0959053b072b28150717341b17021707310
private theorem box27654_3_gram64_checked : box27654_3_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram64_run (by decide +kernel)

private def box27654_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram63_right.bind (run row27654Orientation.signs 30 0x1083807381b27382807287b1b28121b0b2703270b170b0a9a095b98390539852b352b532b281b07173415341327043509540b1749053547150717341))).map Grid.toRows)
private def box27654_3_gram65_run0 : Option (Grid 12) := box27654_3_gram65_run0Rows.map Grid.ofRows
private theorem box27654_3_gram65_run0_eq : (box27654_3_gram63_right.bind (run row27654Orientation.signs 30 0x1083807381b27382807287b1b28121b0b2703270b170b0a9a095b98390539852b352b532b281b07173415341327043509540b1749053547150717341)) = box27654_3_gram65_run0 := by decide +kernel

private theorem box27654_3_gram65_run : box27654_3_gram63_right.bind (run row27654Orientation.signs 30 0x1083807381b27382807287b1b28121b0b2703270b170b0a9a095b98390539852b352b532b281b07173415341327043509540b1749053547150717341) = box27654_3_gram65_run0 :=
  box27654_3_gram65_run0_eq

def box27654_3_gram65 : Tree 12 := .close 30 0x1083807381b27382807287b1b28121b0b2703270b170b0a9a095b98390539852b352b532b281b07173415341327043509540b1749053547150717341
private theorem box27654_3_gram65_checked : box27654_3_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram65_run (by decide +kernel)

def box27654_3_gram63 : Tree 12 := .split 23 0x954085ba9053a8b2a052b532a2959253b3523270954090537341534143509540b287b28150718721b17021707310 1 7 (-76294603640487) box27654_3_gram64 box27654_3_gram65
private theorem box27654_3_gram63_checked : box27654_3_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram63_run box27654_3_gram63_left_eq box27654_3_gram63_right_eq box27654_3_gram64_checked box27654_3_gram65_checked

def box27654_3_gram61 : Tree 12 := .split 4 0xb174547150719741 0 7 (117170885283436) box27654_3_gram62 box27654_3_gram63
private theorem box27654_3_gram61_checked : box27654_3_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram61_run box27654_3_gram61_left_eq box27654_3_gram61_right_eq box27654_3_gram62_checked box27654_3_gram63_checked

def box27654_3_gram57 : Tree 12 := .split 0 0x0 1 7 (-80868937370013) box27654_3_gram58 box27654_3_gram61
private theorem box27654_3_gram57_checked : box27654_3_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram57_run box27654_3_gram57_left_eq box27654_3_gram57_right_eq box27654_3_gram58_checked box27654_3_gram61_checked

private def box27654_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram56_right.bind (run row27654Orientation.signs 11 0xb175b5324350b287507187213270b170217073207310))).map Grid.toRows)
private def box27654_3_gram66_run0 : Option (Grid 12) := box27654_3_gram66_run0Rows.map Grid.ofRows
private theorem box27654_3_gram66_run0_eq : (box27654_3_gram56_right.bind (run row27654Orientation.signs 11 0xb175b5324350b287507187213270b170217073207310)) = box27654_3_gram66_run0 := by decide +kernel

private theorem box27654_3_gram66_run : box27654_3_gram56_right.bind (run row27654Orientation.signs 11 0xb175b5324350b287507187213270b170217073207310) = box27654_3_gram66_run0 :=
  box27654_3_gram66_run0_eq

private def box27654_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram66_run0 0 0 1 7 (-80868937370013) false).map Grid.toRows)
private def box27654_3_gram66_left : Option (Grid 12) := box27654_3_gram66_leftRows.map Grid.ofRows
private theorem box27654_3_gram66_left_eq : splitChild? row27654Orientation.signs box27654_3_gram66_run0 0 0 1 7 (-80868937370013) false = box27654_3_gram66_left := by decide +kernel

private def box27654_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram66_run0 0 0 1 7 (-80868937370013) true).map Grid.toRows)
private def box27654_3_gram66_right : Option (Grid 12) := box27654_3_gram66_rightRows.map Grid.ofRows
private theorem box27654_3_gram66_right_eq : splitChild? row27654Orientation.signs box27654_3_gram66_run0 0 0 1 7 (-80868937370013) true = box27654_3_gram66_right := by decide +kernel

private def box27654_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram66_left.bind (run row27654Orientation.signs 20 0xa095a0b49053b072b281a45153419540b175a152b532b281547143715071b3213270b17021707310))).map Grid.toRows)
private def box27654_3_gram67_run0 : Option (Grid 12) := box27654_3_gram67_run0Rows.map Grid.ofRows
private theorem box27654_3_gram67_run0_eq : (box27654_3_gram66_left.bind (run row27654Orientation.signs 20 0xa095a0b49053b072b281a45153419540b175a152b532b281547143715071b3213270b17021707310)) = box27654_3_gram67_run0 := by decide +kernel

private theorem box27654_3_gram67_run : box27654_3_gram66_left.bind (run row27654Orientation.signs 20 0xa095a0b49053b072b281a45153419540b175a152b532b281547143715071b3213270b17021707310) = box27654_3_gram67_run0 :=
  box27654_3_gram67_run0_eq

def box27654_3_gram67 : Tree 12 := .close 20 0xa095a0b49053b072b281a45153419540b175a152b532b281547143715071b3213270b17021707310
private theorem box27654_3_gram67_checked : box27654_3_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram66_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram67_run (by decide +kernel)

private def box27654_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram66_right.bind (run row27654Orientation.signs 32 0x805385b2807287b182b1b281b57121b0b270b170b54085bab0a9a095b9839053a8b2b0729852b352a0523250954085baa29592539053a8b2b28153414350b5409540b17454715071))).map Grid.toRows)
private def box27654_3_gram68_run0 : Option (Grid 12) := box27654_3_gram68_run0Rows.map Grid.ofRows
private theorem box27654_3_gram68_run0_eq : (box27654_3_gram66_right.bind (run row27654Orientation.signs 32 0x805385b2807287b182b1b281b57121b0b270b170b54085bab0a9a095b9839053a8b2b0729852b352a0523250954085baa29592539053a8b2b28153414350b5409540b17454715071)) = box27654_3_gram68_run0 := by decide +kernel

private def box27654_3_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram68_run0.bind (run row27654Orientation.signs 4 0x805385b2807287b1))).map Grid.toRows)
private def box27654_3_gram68_run32 : Option (Grid 12) := box27654_3_gram68_run32Rows.map Grid.ofRows
private theorem box27654_3_gram68_run32_eq : (box27654_3_gram68_run0.bind (run row27654Orientation.signs 4 0x805385b2807287b1)) = box27654_3_gram68_run32 := by decide +kernel

private theorem box27654_3_gram68_run : box27654_3_gram66_right.bind (run row27654Orientation.signs 36 0x805385b2807287b182b1b281b57121b0b270b170b54085bab0a9a095b9839053a8b2b0729852b352a0523250954085baa29592539053a8b2b28153414350b5409540b17454715071) = box27654_3_gram68_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0x805385b2807287b182b1b281b57121b0b270b170b54085bab0a9a095b9839053a8b2b0729852b352a0523250954085baa29592539053a8b2b28153414350b5409540b17454715071 box27654_3_gram68_run0_eq (box27654_3_gram68_run32_eq)

def box27654_3_gram68 : Tree 12 := .close 36 0x805385b2807287b182b1b281b57121b0b270b170b54085bab0a9a095b9839053a8b2b0729852b352a0523250954085baa29592539053a8b2b28153414350b5409540b17454715071
private theorem box27654_3_gram68_checked : box27654_3_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram66_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram68_run (by decide +kernel)

def box27654_3_gram66 : Tree 12 := .split 11 0xb175b5324350b287507187213270b170217073207310 1 7 (-80868937370013) box27654_3_gram67 box27654_3_gram68
private theorem box27654_3_gram66_checked : box27654_3_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram66_run box27654_3_gram66_left_eq box27654_3_gram66_right_eq box27654_3_gram67_checked box27654_3_gram68_checked

def box27654_3_gram56 : Tree 12 := .split 0 0x0 0 7 (123043868048957) box27654_3_gram57 box27654_3_gram66
private theorem box27654_3_gram56_checked : box27654_3_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram56_run box27654_3_gram56_left_eq box27654_3_gram56_right_eq box27654_3_gram57_checked box27654_3_gram66_checked

private def box27654_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram55_right.bind (run row27654Orientation.signs 5 0x4350b174547150717351))).map Grid.toRows)
private def box27654_3_gram69_run0 : Option (Grid 12) := box27654_3_gram69_run0Rows.map Grid.ofRows
private theorem box27654_3_gram69_run0_eq : (box27654_3_gram55_right.bind (run row27654Orientation.signs 5 0x4350b174547150717351)) = box27654_3_gram69_run0 := by decide +kernel

private theorem box27654_3_gram69_run : box27654_3_gram55_right.bind (run row27654Orientation.signs 5 0x4350b174547150717351) = box27654_3_gram69_run0 :=
  box27654_3_gram69_run0_eq

private def box27654_3_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram69_run0 0 0 0 7 (123043868048957) false).map Grid.toRows)
private def box27654_3_gram69_left : Option (Grid 12) := box27654_3_gram69_leftRows.map Grid.ofRows
private theorem box27654_3_gram69_left_eq : splitChild? row27654Orientation.signs box27654_3_gram69_run0 0 0 0 7 (123043868048957) false = box27654_3_gram69_left := by decide +kernel

private def box27654_3_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram69_run0 0 0 0 7 (123043868048957) true).map Grid.toRows)
private def box27654_3_gram69_right : Option (Grid 12) := box27654_3_gram69_rightRows.map Grid.ofRows
private theorem box27654_3_gram69_right_eq : splitChild? row27654Orientation.signs box27654_3_gram69_run0 0 0 0 7 (123043868048957) true = box27654_3_gram69_right := by decide +kernel

private theorem box27654_3_gram70_run : box27654_3_gram69_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram69_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram69_left

private def box27654_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram69_left 0 0 1 7 (-62571602451907) false).map Grid.toRows)
private def box27654_3_gram70_left : Option (Grid 12) := box27654_3_gram70_leftRows.map Grid.ofRows
private theorem box27654_3_gram70_left_eq : splitChild? row27654Orientation.signs box27654_3_gram69_left 0 0 1 7 (-62571602451907) false = box27654_3_gram70_left := by decide +kernel

private def box27654_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram69_left 0 0 1 7 (-62571602451907) true).map Grid.toRows)
private def box27654_3_gram70_right : Option (Grid 12) := box27654_3_gram70_rightRows.map Grid.ofRows
private theorem box27654_3_gram70_right_eq : splitChild? row27654Orientation.signs box27654_3_gram69_left 0 0 1 7 (-62571602451907) true = box27654_3_gram70_right := by decide +kernel

private def box27654_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram70_left.bind (run row27654Orientation.signs 14 0xb072b281b1702170b0a9a0952174a052507142709540507450714071))).map Grid.toRows)
private def box27654_3_gram71_run0 : Option (Grid 12) := box27654_3_gram71_run0Rows.map Grid.ofRows
private theorem box27654_3_gram71_run0_eq : (box27654_3_gram70_left.bind (run row27654Orientation.signs 14 0xb072b281b1702170b0a9a0952174a052507142709540507450714071)) = box27654_3_gram71_run0 := by decide +kernel

private theorem box27654_3_gram71_run : box27654_3_gram70_left.bind (run row27654Orientation.signs 14 0xb072b281b1702170b0a9a0952174a052507142709540507450714071) = box27654_3_gram71_run0 :=
  box27654_3_gram71_run0_eq

def box27654_3_gram71 : Tree 12 := .close 14 0xb072b281b1702170b0a9a0952174a052507142709540507450714071
private theorem box27654_3_gram71_checked : box27654_3_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram71_run (by decide +kernel)

private def box27654_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram70_right.bind (run row27654Orientation.signs 17 0x80b4b094b9748493b983b07398328432803243714071b37092703270974097307310))).map Grid.toRows)
private def box27654_3_gram72_run0 : Option (Grid 12) := box27654_3_gram72_run0Rows.map Grid.ofRows
private theorem box27654_3_gram72_run0_eq : (box27654_3_gram70_right.bind (run row27654Orientation.signs 17 0x80b4b094b9748493b983b07398328432803243714071b37092703270974097307310)) = box27654_3_gram72_run0 := by decide +kernel

private theorem box27654_3_gram72_run : box27654_3_gram70_right.bind (run row27654Orientation.signs 17 0x80b4b094b9748493b983b07398328432803243714071b37092703270974097307310) = box27654_3_gram72_run0 :=
  box27654_3_gram72_run0_eq

def box27654_3_gram72 : Tree 12 := .close 17 0x80b4b094b9748493b983b07398328432803243714071b37092703270974097307310
private theorem box27654_3_gram72_checked : box27654_3_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram72_run (by decide +kernel)

def box27654_3_gram70 : Tree 12 := .split 0 0x0 1 7 (-62571602451907) box27654_3_gram71 box27654_3_gram72
private theorem box27654_3_gram70_checked : box27654_3_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram69_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram70_run box27654_3_gram70_left_eq box27654_3_gram70_right_eq box27654_3_gram71_checked box27654_3_gram72_checked

private def box27654_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram69_right.bind (run row27654Orientation.signs 3 0x9540b0745071))).map Grid.toRows)
private def box27654_3_gram73_run0 : Option (Grid 12) := box27654_3_gram73_run0Rows.map Grid.ofRows
private theorem box27654_3_gram73_run0_eq : (box27654_3_gram69_right.bind (run row27654Orientation.signs 3 0x9540b0745071)) = box27654_3_gram73_run0 := by decide +kernel

private theorem box27654_3_gram73_run : box27654_3_gram69_right.bind (run row27654Orientation.signs 3 0x9540b0745071) = box27654_3_gram73_run0 :=
  box27654_3_gram73_run0_eq

private def box27654_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram73_run0 0 0 1 7 (-62571602451907) false).map Grid.toRows)
private def box27654_3_gram73_left : Option (Grid 12) := box27654_3_gram73_leftRows.map Grid.ofRows
private theorem box27654_3_gram73_left_eq : splitChild? row27654Orientation.signs box27654_3_gram73_run0 0 0 1 7 (-62571602451907) false = box27654_3_gram73_left := by decide +kernel

private def box27654_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram73_run0 0 0 1 7 (-62571602451907) true).map Grid.toRows)
private def box27654_3_gram73_right : Option (Grid 12) := box27654_3_gram73_rightRows.map Grid.ofRows
private theorem box27654_3_gram73_right_eq : splitChild? row27654Orientation.signs box27654_3_gram73_run0 0 0 1 7 (-62571602451907) true = box27654_3_gram73_right := by decide +kernel

private def box27654_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram73_left.bind (run row27654Orientation.signs 32 0x90a5a0b4b094b9839053b3829852b352b281b571a45121b0b9a0b270b170a150b540954085bab0a9a095b9839053a8b29852a052b53295402130a29592539053b352b532853232509540905354715071))).map Grid.toRows)
private def box27654_3_gram74_run0 : Option (Grid 12) := box27654_3_gram74_run0Rows.map Grid.ofRows
private theorem box27654_3_gram74_run0_eq : (box27654_3_gram73_left.bind (run row27654Orientation.signs 32 0x90a5a0b4b094b9839053b3829852b352b281b571a45121b0b9a0b270b170a150b540954085bab0a9a095b9839053a8b29852a052b53295402130a29592539053b352b532853232509540905354715071)) = box27654_3_gram74_run0 := by decide +kernel

private def box27654_3_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram74_run0.bind (run row27654Orientation.signs 8 0x90a5a0b4b094b9839053b3829852b352))).map Grid.toRows)
private def box27654_3_gram74_run32 : Option (Grid 12) := box27654_3_gram74_run32Rows.map Grid.ofRows
private theorem box27654_3_gram74_run32_eq : (box27654_3_gram74_run0.bind (run row27654Orientation.signs 8 0x90a5a0b4b094b9839053b3829852b352)) = box27654_3_gram74_run32 := by decide +kernel

private theorem box27654_3_gram74_run : box27654_3_gram73_left.bind (run row27654Orientation.signs 40 0x90a5a0b4b094b9839053b3829852b352b281b571a45121b0b9a0b270b170a150b540954085bab0a9a095b9839053a8b29852a052b53295402130a29592539053b352b532853232509540905354715071) = box27654_3_gram74_run32 :=
  run_from_eq row27654Orientation.signs 32 8 0x90a5a0b4b094b9839053b3829852b352b281b571a45121b0b9a0b270b170a150b540954085bab0a9a095b9839053a8b29852a052b53295402130a29592539053b352b532853232509540905354715071 box27654_3_gram74_run0_eq (box27654_3_gram74_run32_eq)

def box27654_3_gram74 : Tree 12 := .close 40 0x90a5a0b4b094b9839053b3829852b352b281b571a45121b0b9a0b270b170a150b540954085bab0a9a095b9839053a8b29852a052b53295402130a29592539053b352b532853232509540905354715071
private theorem box27654_3_gram74_checked : box27654_3_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram73_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram74_run (by decide +kernel)

private def box27654_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram73_right.bind (run row27654Orientation.signs 3 0x547171545471))).map Grid.toRows)
private def box27654_3_gram75_run0 : Option (Grid 12) := box27654_3_gram75_run0Rows.map Grid.ofRows
private theorem box27654_3_gram75_run0_eq : (box27654_3_gram73_right.bind (run row27654Orientation.signs 3 0x547171545471)) = box27654_3_gram75_run0 := by decide +kernel

private theorem box27654_3_gram75_run : box27654_3_gram73_right.bind (run row27654Orientation.signs 3 0x547171545471) = box27654_3_gram75_run0 :=
  box27654_3_gram75_run0_eq

def box27654_3_gram75 : Tree 12 := .close 3 0x547171545471
private theorem box27654_3_gram75_checked : box27654_3_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram73_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram75_run (by decide +kernel)

def box27654_3_gram73 : Tree 12 := .split 3 0x9540b0745071 1 7 (-62571602451907) box27654_3_gram74 box27654_3_gram75
private theorem box27654_3_gram73_checked : box27654_3_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram69_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram73_run box27654_3_gram73_left_eq box27654_3_gram73_right_eq box27654_3_gram74_checked box27654_3_gram75_checked

def box27654_3_gram69 : Tree 12 := .split 5 0x4350b174547150717351 0 7 (123043868048957) box27654_3_gram70 box27654_3_gram73
private theorem box27654_3_gram69_checked : box27654_3_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram69_run box27654_3_gram69_left_eq box27654_3_gram69_right_eq box27654_3_gram70_checked box27654_3_gram73_checked

def box27654_3_gram55 : Tree 12 := .split 0 0x0 1 7 (-71720269910960) box27654_3_gram56 box27654_3_gram69
private theorem box27654_3_gram55_checked : box27654_3_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram55_run box27654_3_gram55_left_eq box27654_3_gram55_right_eq box27654_3_gram56_checked box27654_3_gram69_checked

private def box27654_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram54_right.bind (run row27654Orientation.signs 2 0xb074b170))).map Grid.toRows)
private def box27654_3_gram76_run0 : Option (Grid 12) := box27654_3_gram76_run0Rows.map Grid.ofRows
private theorem box27654_3_gram76_run0_eq : (box27654_3_gram54_right.bind (run row27654Orientation.signs 2 0xb074b170)) = box27654_3_gram76_run0 := by decide +kernel

private theorem box27654_3_gram76_run : box27654_3_gram54_right.bind (run row27654Orientation.signs 2 0xb074b170) = box27654_3_gram76_run0 :=
  box27654_3_gram76_run0_eq

private def box27654_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram76_run0 0 0 1 7 (-71720269910960) false).map Grid.toRows)
private def box27654_3_gram76_left : Option (Grid 12) := box27654_3_gram76_leftRows.map Grid.ofRows
private theorem box27654_3_gram76_left_eq : splitChild? row27654Orientation.signs box27654_3_gram76_run0 0 0 1 7 (-71720269910960) false = box27654_3_gram76_left := by decide +kernel

private def box27654_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram76_run0 0 0 1 7 (-71720269910960) true).map Grid.toRows)
private def box27654_3_gram76_right : Option (Grid 12) := box27654_3_gram76_rightRows.map Grid.ofRows
private theorem box27654_3_gram76_right_eq : splitChild? row27654Orientation.signs box27654_3_gram76_run0 0 0 1 7 (-71720269910960) true = box27654_3_gram76_right := by decide +kernel

private def box27654_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram76_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram77_run0 : Option (Grid 12) := box27654_3_gram77_run0Rows.map Grid.ofRows
private theorem box27654_3_gram77_run0_eq : (box27654_3_gram76_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram77_run0 := by decide +kernel

private theorem box27654_3_gram77_run : box27654_3_gram76_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram77_run0 :=
  box27654_3_gram77_run0_eq

def box27654_3_gram77 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram77_checked : box27654_3_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram76_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram77_run (by decide +kernel)

private def box27654_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram76_right.bind (run row27654Orientation.signs 22 0xb983b38298b0b270b940b930b310b0a9a095b98390539852a052a295b3528532803232509540b17454715071))).map Grid.toRows)
private def box27654_3_gram78_run0 : Option (Grid 12) := box27654_3_gram78_run0Rows.map Grid.ofRows
private theorem box27654_3_gram78_run0_eq : (box27654_3_gram76_right.bind (run row27654Orientation.signs 22 0xb983b38298b0b270b940b930b310b0a9a095b98390539852a052a295b3528532803232509540b17454715071)) = box27654_3_gram78_run0 := by decide +kernel

private theorem box27654_3_gram78_run : box27654_3_gram76_right.bind (run row27654Orientation.signs 22 0xb983b38298b0b270b940b930b310b0a9a095b98390539852a052a295b3528532803232509540b17454715071) = box27654_3_gram78_run0 :=
  box27654_3_gram78_run0_eq

def box27654_3_gram78 : Tree 12 := .close 22 0xb983b38298b0b270b940b930b310b0a9a095b98390539852a052a295b3528532803232509540b17454715071
private theorem box27654_3_gram78_checked : box27654_3_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram76_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram78_run (by decide +kernel)

def box27654_3_gram76 : Tree 12 := .split 2 0xb074b170 1 7 (-71720269910960) box27654_3_gram77 box27654_3_gram78
private theorem box27654_3_gram76_checked : box27654_3_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram76_run box27654_3_gram76_left_eq box27654_3_gram76_right_eq box27654_3_gram77_checked box27654_3_gram78_checked

def box27654_3_gram54 : Tree 12 := .split 0 0x0 0 7 (134789833579998) box27654_3_gram55 box27654_3_gram76
private theorem box27654_3_gram54_checked : box27654_3_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram53_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram54_run box27654_3_gram54_left_eq box27654_3_gram54_right_eq box27654_3_gram55_checked box27654_3_gram76_checked

private def box27654_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram53_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_3_gram79_run0 : Option (Grid 12) := box27654_3_gram79_run0Rows.map Grid.ofRows
private theorem box27654_3_gram79_run0_eq : (box27654_3_gram53_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_3_gram79_run0 := by decide +kernel

private theorem box27654_3_gram79_run : box27654_3_gram53_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_3_gram79_run0 :=
  box27654_3_gram79_run0_eq

def box27654_3_gram79 : Tree 12 := .close 1 0x5471
private theorem box27654_3_gram79_checked : box27654_3_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram79_run (by decide +kernel)

def box27654_3_gram53 : Tree 12 := .split 0 0x0 1 7 (-53422934992854) box27654_3_gram54 box27654_3_gram79
private theorem box27654_3_gram53_checked : box27654_3_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram53_run box27654_3_gram53_left_eq box27654_3_gram53_right_eq box27654_3_gram54_checked box27654_3_gram79_checked

private def box27654_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram52_right.bind (run row27654Orientation.signs 3 0x721071545470))).map Grid.toRows)
private def box27654_3_gram80_run0 : Option (Grid 12) := box27654_3_gram80_run0Rows.map Grid.ofRows
private theorem box27654_3_gram80_run0_eq : (box27654_3_gram52_right.bind (run row27654Orientation.signs 3 0x721071545470)) = box27654_3_gram80_run0 := by decide +kernel

private theorem box27654_3_gram80_run : box27654_3_gram52_right.bind (run row27654Orientation.signs 3 0x721071545470) = box27654_3_gram80_run0 :=
  box27654_3_gram80_run0_eq

def box27654_3_gram80 : Tree 12 := .close 3 0x721071545470
private theorem box27654_3_gram80_checked : box27654_3_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram80_run (by decide +kernel)

def box27654_3_gram52 : Tree 12 := .split 0 0x0 0 7 (158281764642080) box27654_3_gram53 box27654_3_gram80
private theorem box27654_3_gram52_checked : box27654_3_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram52_run box27654_3_gram52_left_eq box27654_3_gram52_right_eq box27654_3_gram53_checked box27654_3_gram80_checked

def box27654_3_gram42 : Tree 12 := .split 1 0xb074 1 7 (-90017604829066) box27654_3_gram43 box27654_3_gram52
theorem box27654_3_gram42_checked : box27654_3_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram42_run box27654_3_gram42_left_eq box27654_3_gram42_right_eq box27654_3_gram43_checked box27654_3_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
