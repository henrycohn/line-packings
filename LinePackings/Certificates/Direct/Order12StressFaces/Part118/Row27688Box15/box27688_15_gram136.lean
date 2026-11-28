module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram108_right.bind (run row27688Orientation.signs 7 0x75817541548184a7a187b174a471))).map Grid.toRows)
private def box27688_15_gram136_run0 : Option (Grid 12) := box27688_15_gram136_run0Rows.map Grid.ofRows
private theorem box27688_15_gram136_run0_eq : (box27688_15_gram108_right.bind (run row27688Orientation.signs 7 0x75817541548184a7a187b174a471)) = box27688_15_gram136_run0 := by decide +kernel

private theorem box27688_15_gram136_run : box27688_15_gram108_right.bind (run row27688Orientation.signs 7 0x75817541548184a7a187b174a471) = box27688_15_gram136_run0 :=
  box27688_15_gram136_run0_eq

private def box27688_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram136_run0 0 0 3 7 (48582726188716) false).map Grid.toRows)
private def box27688_15_gram136_left : Option (Grid 12) := box27688_15_gram136_leftRows.map Grid.ofRows
private theorem box27688_15_gram136_left_eq : splitChild? row27688Orientation.signs box27688_15_gram136_run0 0 0 3 7 (48582726188716) false = box27688_15_gram136_left := by decide +kernel

private def box27688_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram136_run0 0 0 3 7 (48582726188716) true).map Grid.toRows)
private def box27688_15_gram136_right : Option (Grid 12) := box27688_15_gram136_rightRows.map Grid.ofRows
private theorem box27688_15_gram136_right_eq : splitChild? row27688Orientation.signs box27688_15_gram136_run0 0 0 3 7 (48582726188716) true = box27688_15_gram136_right := by decide +kernel

private def box27688_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram136_left.bind (run row27688Orientation.signs 32 0x217343812130321084a7a490213032109031403121303210917491732173321097b421733210b4a743a7a073a471a4902130a387a187a08781738073a3717031))).map Grid.toRows)
private def box27688_15_gram137_run0 : Option (Grid 12) := box27688_15_gram137_run0Rows.map Grid.ofRows
private theorem box27688_15_gram137_run0_eq : (box27688_15_gram136_left.bind (run row27688Orientation.signs 32 0x217343812130321084a7a490213032109031403121303210917491732173321097b421733210b4a743a7a073a471a4902130a387a187a08781738073a3717031)) = box27688_15_gram137_run0 := by decide +kernel

private theorem box27688_15_gram137_run : box27688_15_gram136_left.bind (run row27688Orientation.signs 32 0x217343812130321084a7a490213032109031403121303210917491732173321097b421733210b4a743a7a073a471a4902130a387a187a08781738073a3717031) = box27688_15_gram137_run0 :=
  box27688_15_gram137_run0_eq

private def box27688_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram137_run0 0 0 1 7 (-40559843157724) false).map Grid.toRows)
private def box27688_15_gram137_left : Option (Grid 12) := box27688_15_gram137_leftRows.map Grid.ofRows
private theorem box27688_15_gram137_left_eq : splitChild? row27688Orientation.signs box27688_15_gram137_run0 0 0 1 7 (-40559843157724) false = box27688_15_gram137_left := by decide +kernel

private def box27688_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram137_run0 0 0 1 7 (-40559843157724) true).map Grid.toRows)
private def box27688_15_gram137_right : Option (Grid 12) := box27688_15_gram137_rightRows.map Grid.ofRows
private theorem box27688_15_gram137_right_eq : splitChild? row27688Orientation.signs box27688_15_gram137_run0 0 0 1 7 (-40559843157724) true = box27688_15_gram137_right := by decide +kernel

private def box27688_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram137_left.bind (run row27688Orientation.signs 32 0xa471a17490a3a490a94090a3a471a94021303210a17490a32173a490a9402130321090a32173a471a371403121303210b1a7a187a087a974817321738073a471537143719731703121303210))).map Grid.toRows)
private def box27688_15_gram138_run0 : Option (Grid 12) := box27688_15_gram138_run0Rows.map Grid.ofRows
private theorem box27688_15_gram138_run0_eq : (box27688_15_gram137_left.bind (run row27688Orientation.signs 32 0xa471a17490a3a490a94090a3a471a94021303210a17490a32173a490a9402130321090a32173a471a371403121303210b1a7a187a087a974817321738073a471537143719731703121303210)) = box27688_15_gram138_run0 := by decide +kernel

private def box27688_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram138_run0.bind (run row27688Orientation.signs 6 0xa471a17490a3a490a94090a3))).map Grid.toRows)
private def box27688_15_gram138_run32 : Option (Grid 12) := box27688_15_gram138_run32Rows.map Grid.ofRows
private theorem box27688_15_gram138_run32_eq : (box27688_15_gram138_run0.bind (run row27688Orientation.signs 6 0xa471a17490a3a490a94090a3)) = box27688_15_gram138_run32 := by decide +kernel

private theorem box27688_15_gram138_run : box27688_15_gram137_left.bind (run row27688Orientation.signs 38 0xa471a17490a3a490a94090a3a471a94021303210a17490a32173a490a9402130321090a32173a471a371403121303210b1a7a187a087a974817321738073a471537143719731703121303210) = box27688_15_gram138_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0xa471a17490a3a490a94090a3a471a94021303210a17490a32173a490a9402130321090a32173a471a371403121303210b1a7a187a087a974817321738073a471537143719731703121303210 box27688_15_gram138_run0_eq (box27688_15_gram138_run32_eq)

private def box27688_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram138_run32 0 0 3 7 (39229549071159) false).map Grid.toRows)
private def box27688_15_gram138_left : Option (Grid 12) := box27688_15_gram138_leftRows.map Grid.ofRows
private theorem box27688_15_gram138_left_eq : splitChild? row27688Orientation.signs box27688_15_gram138_run32 0 0 3 7 (39229549071159) false = box27688_15_gram138_left := by decide +kernel

private def box27688_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram138_run32 0 0 3 7 (39229549071159) true).map Grid.toRows)
private def box27688_15_gram138_right : Option (Grid 12) := box27688_15_gram138_rightRows.map Grid.ofRows
private theorem box27688_15_gram138_right_eq : splitChild? row27688Orientation.signs box27688_15_gram138_run32 0 0 3 7 (39229549071159) true = box27688_15_gram138_right := by decide +kernel

private def box27688_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram138_left.bind (run row27688Orientation.signs 32 0x52b6b29492a3a273527375a17381b571a371537142714231b4902180a94082103210b1a7b0a7a387a187a08775a390a371837083827381732173b073a0738073b371a37153717031))).map Grid.toRows)
private def box27688_15_gram139_run0 : Option (Grid 12) := box27688_15_gram139_run0Rows.map Grid.ofRows
private theorem box27688_15_gram139_run0_eq : (box27688_15_gram138_left.bind (run row27688Orientation.signs 32 0x52b6b29492a3a273527375a17381b571a371537142714231b4902180a94082103210b1a7b0a7a387a187a08775a390a371837083827381732173b073a0738073b371a37153717031)) = box27688_15_gram139_run0 := by decide +kernel

private def box27688_15_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram139_run0.bind (run row27688Orientation.signs 4 0x52b6b29492a3a273))).map Grid.toRows)
private def box27688_15_gram139_run32 : Option (Grid 12) := box27688_15_gram139_run32Rows.map Grid.ofRows
private theorem box27688_15_gram139_run32_eq : (box27688_15_gram139_run0.bind (run row27688Orientation.signs 4 0x52b6b29492a3a273)) = box27688_15_gram139_run32 := by decide +kernel

private theorem box27688_15_gram139_run : box27688_15_gram138_left.bind (run row27688Orientation.signs 36 0x52b6b29492a3a273527375a17381b571a371537142714231b4902180a94082103210b1a7b0a7a387a187a08775a390a371837083827381732173b073a0738073b371a37153717031) = box27688_15_gram139_run32 :=
  run_from_eq row27688Orientation.signs 32 4 0x52b6b29492a3a273527375a17381b571a371537142714231b4902180a94082103210b1a7b0a7a387a187a08775a390a371837083827381732173b073a0738073b371a37153717031 box27688_15_gram139_run0_eq (box27688_15_gram139_run32_eq)

def box27688_15_gram139 : Tree 12 := .close 36 0x52b6b29492a3a273527375a17381b571a371537142714231b4902180a94082103210b1a7b0a7a387a187a08775a390a371837083827381732173b073a0738073b371a37153717031
private theorem box27688_15_gram139_checked : box27688_15_gram139.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram138_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram139_run (by decide +kernel)

private def box27688_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram138_right.bind (run row27688Orientation.signs 19 0xa17575a3a35275325371321052b675a352a3b573b273a27321733210b3a9a3872173b371a940))).map Grid.toRows)
private def box27688_15_gram140_run0 : Option (Grid 12) := box27688_15_gram140_run0Rows.map Grid.ofRows
private theorem box27688_15_gram140_run0_eq : (box27688_15_gram138_right.bind (run row27688Orientation.signs 19 0xa17575a3a35275325371321052b675a352a3b573b273a27321733210b3a9a3872173b371a940)) = box27688_15_gram140_run0 := by decide +kernel

private theorem box27688_15_gram140_run : box27688_15_gram138_right.bind (run row27688Orientation.signs 19 0xa17575a3a35275325371321052b675a352a3b573b273a27321733210b3a9a3872173b371a940) = box27688_15_gram140_run0 :=
  box27688_15_gram140_run0_eq

def box27688_15_gram140 : Tree 12 := .close 19 0xa17575a3a35275325371321052b675a352a3b573b273a27321733210b3a9a3872173b371a940
private theorem box27688_15_gram140_checked : box27688_15_gram140.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram138_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram140_run (by decide +kernel)

def box27688_15_gram138 : Tree 12 := .split 38 0xa471a17490a3a490a94090a3a471a94021303210a17490a32173a490a9402130321090a32173a471a371403121303210b1a7a187a087a974817321738073a471537143719731703121303210 3 7 (39229549071159) box27688_15_gram139 box27688_15_gram140
private theorem box27688_15_gram138_checked : box27688_15_gram138.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram138_run box27688_15_gram138_left_eq box27688_15_gram138_right_eq box27688_15_gram139_checked box27688_15_gram140_checked

private def box27688_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram137_right.bind (run row27688Orientation.signs 6 0x9174917397a1a187a1749174))).map Grid.toRows)
private def box27688_15_gram141_run0 : Option (Grid 12) := box27688_15_gram141_run0Rows.map Grid.ofRows
private theorem box27688_15_gram141_run0_eq : (box27688_15_gram137_right.bind (run row27688Orientation.signs 6 0x9174917397a1a187a1749174)) = box27688_15_gram141_run0 := by decide +kernel

private theorem box27688_15_gram141_run : box27688_15_gram137_right.bind (run row27688Orientation.signs 6 0x9174917397a1a187a1749174) = box27688_15_gram141_run0 :=
  box27688_15_gram141_run0_eq

def box27688_15_gram141 : Tree 12 := .close 6 0x9174917397a1a187a1749174
private theorem box27688_15_gram141_checked : box27688_15_gram141.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram141_run (by decide +kernel)

def box27688_15_gram137 : Tree 12 := .split 32 0x217343812130321084a7a490213032109031403121303210917491732173321097b421733210b4a743a7a073a471a4902130a387a187a08781738073a3717031 1 7 (-40559843157724) box27688_15_gram138 box27688_15_gram141
private theorem box27688_15_gram137_checked : box27688_15_gram137.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram137_run box27688_15_gram137_left_eq box27688_15_gram137_right_eq box27688_15_gram138_checked box27688_15_gram141_checked

private def box27688_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram136_right.bind (run row27688Orientation.signs 7 0xa193a97197319173917497a3a387))).map Grid.toRows)
private def box27688_15_gram142_run0 : Option (Grid 12) := box27688_15_gram142_run0Rows.map Grid.ofRows
private theorem box27688_15_gram142_run0_eq : (box27688_15_gram136_right.bind (run row27688Orientation.signs 7 0xa193a97197319173917497a3a387)) = box27688_15_gram142_run0 := by decide +kernel

private theorem box27688_15_gram142_run : box27688_15_gram136_right.bind (run row27688Orientation.signs 7 0xa193a97197319173917497a3a387) = box27688_15_gram142_run0 :=
  box27688_15_gram142_run0_eq

private def box27688_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram142_run0 0 0 1 7 (-40559843157724) false).map Grid.toRows)
private def box27688_15_gram142_left : Option (Grid 12) := box27688_15_gram142_leftRows.map Grid.ofRows
private theorem box27688_15_gram142_left_eq : splitChild? row27688Orientation.signs box27688_15_gram142_run0 0 0 1 7 (-40559843157724) false = box27688_15_gram142_left := by decide +kernel

private def box27688_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram142_run0 0 0 1 7 (-40559843157724) true).map Grid.toRows)
private def box27688_15_gram142_right : Option (Grid 12) := box27688_15_gram142_rightRows.map Grid.ofRows
private theorem box27688_15_gram142_right_eq : splitChild? row27688Orientation.signs box27688_15_gram142_run0 0 0 1 7 (-40559843157724) true = box27688_15_gram142_right := by decide +kernel

private def box27688_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram142_left.bind (run row27688Orientation.signs 2 0xb3a9b1a7))).map Grid.toRows)
private def box27688_15_gram143_run0 : Option (Grid 12) := box27688_15_gram143_run0Rows.map Grid.ofRows
private theorem box27688_15_gram143_run0_eq : (box27688_15_gram142_left.bind (run row27688Orientation.signs 2 0xb3a9b1a7)) = box27688_15_gram143_run0 := by decide +kernel

private theorem box27688_15_gram143_run : box27688_15_gram142_left.bind (run row27688Orientation.signs 2 0xb3a9b1a7) = box27688_15_gram143_run0 :=
  box27688_15_gram143_run0_eq

private def box27688_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram143_run0 0 0 3 7 (57935903306273) false).map Grid.toRows)
private def box27688_15_gram143_left : Option (Grid 12) := box27688_15_gram143_leftRows.map Grid.ofRows
private theorem box27688_15_gram143_left_eq : splitChild? row27688Orientation.signs box27688_15_gram143_run0 0 0 3 7 (57935903306273) false = box27688_15_gram143_left := by decide +kernel

private def box27688_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram143_run0 0 0 3 7 (57935903306273) true).map Grid.toRows)
private def box27688_15_gram143_right : Option (Grid 12) := box27688_15_gram143_rightRows.map Grid.ofRows
private theorem box27688_15_gram143_right_eq : splitChild? row27688Orientation.signs box27688_15_gram143_run0 0 0 3 7 (57935903306273) true = box27688_15_gram143_right := by decide +kernel

private def box27688_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram143_left.bind (run row27688Orientation.signs 14 0x52b6b2735273b571b3713270b3a9a38775a3a973b173537197317031))).map Grid.toRows)
private def box27688_15_gram144_run0 : Option (Grid 12) := box27688_15_gram144_run0Rows.map Grid.ofRows
private theorem box27688_15_gram144_run0_eq : (box27688_15_gram143_left.bind (run row27688Orientation.signs 14 0x52b6b2735273b571b3713270b3a9a38775a3a973b173537197317031)) = box27688_15_gram144_run0 := by decide +kernel

private theorem box27688_15_gram144_run : box27688_15_gram143_left.bind (run row27688Orientation.signs 14 0x52b6b2735273b571b3713270b3a9a38775a3a973b173537197317031) = box27688_15_gram144_run0 :=
  box27688_15_gram144_run0_eq

def box27688_15_gram144 : Tree 12 := .close 14 0x52b6b2735273b571b3713270b3a9a38775a3a973b173537197317031
private theorem box27688_15_gram144_checked : box27688_15_gram144.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram143_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram144_run (by decide +kernel)

private def box27688_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram143_right.bind (run row27688Orientation.signs 11 0x1095917497a395a3a953957153719731a387917497a3))).map Grid.toRows)
private def box27688_15_gram145_run0 : Option (Grid 12) := box27688_15_gram145_run0Rows.map Grid.ofRows
private theorem box27688_15_gram145_run0_eq : (box27688_15_gram143_right.bind (run row27688Orientation.signs 11 0x1095917497a395a3a953957153719731a387917497a3)) = box27688_15_gram145_run0 := by decide +kernel

private theorem box27688_15_gram145_run : box27688_15_gram143_right.bind (run row27688Orientation.signs 11 0x1095917497a395a3a953957153719731a387917497a3) = box27688_15_gram145_run0 :=
  box27688_15_gram145_run0_eq

def box27688_15_gram145 : Tree 12 := .close 11 0x1095917497a395a3a953957153719731a387917497a3
private theorem box27688_15_gram145_checked : box27688_15_gram145.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram145_run (by decide +kernel)

def box27688_15_gram143 : Tree 12 := .split 2 0xb3a9b1a7 3 7 (57935903306273) box27688_15_gram144 box27688_15_gram145
private theorem box27688_15_gram143_checked : box27688_15_gram143.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram143_run box27688_15_gram143_left_eq box27688_15_gram143_right_eq box27688_15_gram144_checked box27688_15_gram145_checked

private def box27688_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram142_right.bind (run row27688Orientation.signs 2 0xa094a471))).map Grid.toRows)
private def box27688_15_gram146_run0 : Option (Grid 12) := box27688_15_gram146_run0Rows.map Grid.ofRows
private theorem box27688_15_gram146_run0_eq : (box27688_15_gram142_right.bind (run row27688Orientation.signs 2 0xa094a471)) = box27688_15_gram146_run0 := by decide +kernel

private theorem box27688_15_gram146_run : box27688_15_gram142_right.bind (run row27688Orientation.signs 2 0xa094a471) = box27688_15_gram146_run0 :=
  box27688_15_gram146_run0_eq

def box27688_15_gram146 : Tree 12 := .close 2 0xa094a471
private theorem box27688_15_gram146_checked : box27688_15_gram146.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram146_run (by decide +kernel)

def box27688_15_gram142 : Tree 12 := .split 7 0xa193a97197319173917497a3a387 1 7 (-40559843157724) box27688_15_gram143 box27688_15_gram146
private theorem box27688_15_gram142_checked : box27688_15_gram142.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram142_run box27688_15_gram142_left_eq box27688_15_gram142_right_eq box27688_15_gram143_checked box27688_15_gram146_checked

def box27688_15_gram136 : Tree 12 := .split 7 0x75817541548184a7a187b174a471 3 7 (48582726188716) box27688_15_gram137 box27688_15_gram142
theorem box27688_15_gram136_checked : box27688_15_gram136.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram136_run box27688_15_gram136_left_eq box27688_15_gram136_right_eq box27688_15_gram137_checked box27688_15_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
