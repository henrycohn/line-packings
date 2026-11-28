module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_12_gram137_run : box18909_12_gram47_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram47_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram47_right

private def box18909_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram47_right 0 0 5 9 (33544808337840) false).map Grid.toRows)
private def box18909_12_gram137_left : Option (Grid 12) := box18909_12_gram137_leftRows.map Grid.ofRows
private theorem box18909_12_gram137_left_eq : splitChild? row18909Orientation.signs box18909_12_gram47_right 0 0 5 9 (33544808337840) false = box18909_12_gram137_left := by decide +kernel

private def box18909_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram47_right 0 0 5 9 (33544808337840) true).map Grid.toRows)
private def box18909_12_gram137_right : Option (Grid 12) := box18909_12_gram137_rightRows.map Grid.ofRows
private theorem box18909_12_gram137_right_eq : splitChild? row18909Orientation.signs box18909_12_gram47_right 0 0 5 9 (33544808337840) true = box18909_12_gram137_right := by decide +kernel

private def box18909_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram137_left.bind (run row18909Orientation.signs 5 0x50315391925391539351))).map Grid.toRows)
private def box18909_12_gram138_run0 : Option (Grid 12) := box18909_12_gram138_run0Rows.map Grid.ofRows
private theorem box18909_12_gram138_run0_eq : (box18909_12_gram137_left.bind (run row18909Orientation.signs 5 0x50315391925391539351)) = box18909_12_gram138_run0 := by decide +kernel

private theorem box18909_12_gram138_run : box18909_12_gram137_left.bind (run row18909Orientation.signs 5 0x50315391925391539351) = box18909_12_gram138_run0 :=
  box18909_12_gram138_run0_eq

private def box18909_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram138_run0 0 0 1 9 (103181888878923) false).map Grid.toRows)
private def box18909_12_gram138_left : Option (Grid 12) := box18909_12_gram138_leftRows.map Grid.ofRows
private theorem box18909_12_gram138_left_eq : splitChild? row18909Orientation.signs box18909_12_gram138_run0 0 0 1 9 (103181888878923) false = box18909_12_gram138_left := by decide +kernel

private def box18909_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram138_run0 0 0 1 9 (103181888878923) true).map Grid.toRows)
private def box18909_12_gram138_right : Option (Grid 12) := box18909_12_gram138_rightRows.map Grid.ofRows
private theorem box18909_12_gram138_right_eq : splitChild? row18909Orientation.signs box18909_12_gram138_run0 0 0 1 9 (103181888878923) true = box18909_12_gram138_right := by decide +kernel

private def box18909_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram138_left.bind (run row18909Orientation.signs 26 0x10636352615260526532659163913210619465936493619321536392435150316390321092532153609254915391439190519031))).map Grid.toRows)
private def box18909_12_gram139_run0 : Option (Grid 12) := box18909_12_gram139_run0Rows.map Grid.ofRows
private theorem box18909_12_gram139_run0_eq : (box18909_12_gram138_left.bind (run row18909Orientation.signs 26 0x10636352615260526532659163913210619465936493619321536392435150316390321092532153609254915391439190519031)) = box18909_12_gram139_run0 := by decide +kernel

private theorem box18909_12_gram139_run : box18909_12_gram138_left.bind (run row18909Orientation.signs 26 0x10636352615260526532659163913210619465936493619321536392435150316390321092532153609254915391439190519031) = box18909_12_gram139_run0 :=
  box18909_12_gram139_run0_eq

def box18909_12_gram139 : Tree 12 := .close 26 0x10636352615260526532659163913210619465936493619321536392435150316390321092532153609254915391439190519031
private theorem box18909_12_gram139_checked : box18909_12_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram138_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram139_run (by decide +kernel)

private def box18909_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram138_right.bind (run row18909Orientation.signs 3 0x957353919351))).map Grid.toRows)
private def box18909_12_gram140_run0 : Option (Grid 12) := box18909_12_gram140_run0Rows.map Grid.ofRows
private theorem box18909_12_gram140_run0_eq : (box18909_12_gram138_right.bind (run row18909Orientation.signs 3 0x957353919351)) = box18909_12_gram140_run0 := by decide +kernel

private theorem box18909_12_gram140_run : box18909_12_gram138_right.bind (run row18909Orientation.signs 3 0x957353919351) = box18909_12_gram140_run0 :=
  box18909_12_gram140_run0_eq

def box18909_12_gram140 : Tree 12 := .close 3 0x957353919351
private theorem box18909_12_gram140_checked : box18909_12_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram140_run (by decide +kernel)

def box18909_12_gram138 : Tree 12 := .split 5 0x50315391925391539351 1 9 (103181888878923) box18909_12_gram139 box18909_12_gram140
private theorem box18909_12_gram138_checked : box18909_12_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram137_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram138_run box18909_12_gram138_left_eq box18909_12_gram138_right_eq box18909_12_gram139_checked box18909_12_gram140_checked

private def box18909_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram137_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_12_gram141_run0 : Option (Grid 12) := box18909_12_gram141_run0Rows.map Grid.ofRows
private theorem box18909_12_gram141_run0_eq : (box18909_12_gram137_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_12_gram141_run0 := by decide +kernel

private theorem box18909_12_gram141_run : box18909_12_gram137_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_12_gram141_run0 :=
  box18909_12_gram141_run0_eq

private def box18909_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram141_run0 0 0 3 9 (-54872286606937) false).map Grid.toRows)
private def box18909_12_gram141_left : Option (Grid 12) := box18909_12_gram141_leftRows.map Grid.ofRows
private theorem box18909_12_gram141_left_eq : splitChild? row18909Orientation.signs box18909_12_gram141_run0 0 0 3 9 (-54872286606937) false = box18909_12_gram141_left := by decide +kernel

private def box18909_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram141_run0 0 0 3 9 (-54872286606937) true).map Grid.toRows)
private def box18909_12_gram141_right : Option (Grid 12) := box18909_12_gram141_rightRows.map Grid.ofRows
private theorem box18909_12_gram141_right_eq : splitChild? row18909Orientation.signs box18909_12_gram141_run0 0 0 3 9 (-54872286606937) true = box18909_12_gram141_right := by decide +kernel

private theorem box18909_12_gram142_run : box18909_12_gram141_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram141_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram141_left

private def box18909_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram141_left 0 0 1 9 (109044327845955) false).map Grid.toRows)
private def box18909_12_gram142_left : Option (Grid 12) := box18909_12_gram142_leftRows.map Grid.ofRows
private theorem box18909_12_gram142_left_eq : splitChild? row18909Orientation.signs box18909_12_gram141_left 0 0 1 9 (109044327845955) false = box18909_12_gram142_left := by decide +kernel

private def box18909_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram141_left 0 0 1 9 (109044327845955) true).map Grid.toRows)
private def box18909_12_gram142_right : Option (Grid 12) := box18909_12_gram142_rightRows.map Grid.ofRows
private theorem box18909_12_gram142_right_eq : splitChild? row18909Orientation.signs box18909_12_gram141_left 0 0 1 9 (109044327845955) true = box18909_12_gram142_right := by decide +kernel

private def box18909_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram142_left.bind (run row18909Orientation.signs 32 0x10636352615260526591639163956194645361526532639132106194659364932153639060929031925321303210215353919351435190515031213032102153549153914391))).map Grid.toRows)
private def box18909_12_gram143_run0 : Option (Grid 12) := box18909_12_gram143_run0Rows.map Grid.ofRows
private theorem box18909_12_gram143_run0_eq : (box18909_12_gram142_left.bind (run row18909Orientation.signs 32 0x10636352615260526591639163956194645361526532639132106194659364932153639060929031925321303210215353919351435190515031213032102153549153914391)) = box18909_12_gram143_run0 := by decide +kernel

private def box18909_12_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram143_run0.bind (run row18909Orientation.signs 3 0x106363526152))).map Grid.toRows)
private def box18909_12_gram143_run32 : Option (Grid 12) := box18909_12_gram143_run32Rows.map Grid.ofRows
private theorem box18909_12_gram143_run32_eq : (box18909_12_gram143_run0.bind (run row18909Orientation.signs 3 0x106363526152)) = box18909_12_gram143_run32 := by decide +kernel

private theorem box18909_12_gram143_run : box18909_12_gram142_left.bind (run row18909Orientation.signs 35 0x10636352615260526591639163956194645361526532639132106194659364932153639060929031925321303210215353919351435190515031213032102153549153914391) = box18909_12_gram143_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x10636352615260526591639163956194645361526532639132106194659364932153639060929031925321303210215353919351435190515031213032102153549153914391 box18909_12_gram143_run0_eq (box18909_12_gram143_run32_eq)

def box18909_12_gram143 : Tree 12 := .close 35 0x10636352615260526591639163956194645361526532639132106194659364932153639060929031925321303210215353919351435190515031213032102153549153914391
private theorem box18909_12_gram143_checked : box18909_12_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram142_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram143_run (by decide +kernel)

private def box18909_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram142_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_12_gram144_run0 : Option (Grid 12) := box18909_12_gram144_run0Rows.map Grid.ofRows
private theorem box18909_12_gram144_run0_eq : (box18909_12_gram142_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_12_gram144_run0 := by decide +kernel

private theorem box18909_12_gram144_run : box18909_12_gram142_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_12_gram144_run0 :=
  box18909_12_gram144_run0_eq

def box18909_12_gram144 : Tree 12 := .close 1 0x9531
private theorem box18909_12_gram144_checked : box18909_12_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram142_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram144_run (by decide +kernel)

def box18909_12_gram142 : Tree 12 := .split 0 0x0 1 9 (109044327845955) box18909_12_gram143 box18909_12_gram144
private theorem box18909_12_gram142_checked : box18909_12_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram141_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram142_run box18909_12_gram142_left_eq box18909_12_gram142_right_eq box18909_12_gram143_checked box18909_12_gram144_checked

private def box18909_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram141_right.bind (run row18909Orientation.signs 5 0x91747495439575915491))).map Grid.toRows)
private def box18909_12_gram145_run0 : Option (Grid 12) := box18909_12_gram145_run0Rows.map Grid.ofRows
private theorem box18909_12_gram145_run0_eq : (box18909_12_gram141_right.bind (run row18909Orientation.signs 5 0x91747495439575915491)) = box18909_12_gram145_run0 := by decide +kernel

private theorem box18909_12_gram145_run : box18909_12_gram141_right.bind (run row18909Orientation.signs 5 0x91747495439575915491) = box18909_12_gram145_run0 :=
  box18909_12_gram145_run0_eq

private def box18909_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram145_run0 0 0 1 9 (109049786404391) false).map Grid.toRows)
private def box18909_12_gram145_left : Option (Grid 12) := box18909_12_gram145_leftRows.map Grid.ofRows
private theorem box18909_12_gram145_left_eq : splitChild? row18909Orientation.signs box18909_12_gram145_run0 0 0 1 9 (109049786404391) false = box18909_12_gram145_left := by decide +kernel

private def box18909_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram145_run0 0 0 1 9 (109049786404391) true).map Grid.toRows)
private def box18909_12_gram145_right : Option (Grid 12) := box18909_12_gram145_rightRows.map Grid.ofRows
private theorem box18909_12_gram145_right_eq : splitChild? row18909Orientation.signs box18909_12_gram145_run0 0 0 1 9 (109049786404391) true = box18909_12_gram145_right := by decide +kernel

private def box18909_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram145_left.bind (run row18909Orientation.signs 3 0x925353914391))).map Grid.toRows)
private def box18909_12_gram146_run0 : Option (Grid 12) := box18909_12_gram146_run0Rows.map Grid.ofRows
private theorem box18909_12_gram146_run0_eq : (box18909_12_gram145_left.bind (run row18909Orientation.signs 3 0x925353914391)) = box18909_12_gram146_run0 := by decide +kernel

private theorem box18909_12_gram146_run : box18909_12_gram145_left.bind (run row18909Orientation.signs 3 0x925353914391) = box18909_12_gram146_run0 :=
  box18909_12_gram146_run0_eq

private def box18909_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram146_run0 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram146_left : Option (Grid 12) := box18909_12_gram146_leftRows.map Grid.ofRows
private theorem box18909_12_gram146_left_eq : splitChild? row18909Orientation.signs box18909_12_gram146_run0 0 0 5 9 (50899934969851) false = box18909_12_gram146_left := by decide +kernel

private def box18909_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram146_run0 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram146_right : Option (Grid 12) := box18909_12_gram146_rightRows.map Grid.ofRows
private theorem box18909_12_gram146_right_eq : splitChild? row18909Orientation.signs box18909_12_gram146_run0 0 0 5 9 (50899934969851) true = box18909_12_gram146_right := by decide +kernel

private def box18909_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram146_left.bind (run row18909Orientation.signs 20 0x91656594619464536152653265916391619465936493619363926390925360929051503154915391))).map Grid.toRows)
private def box18909_12_gram147_run0 : Option (Grid 12) := box18909_12_gram147_run0Rows.map Grid.ofRows
private theorem box18909_12_gram147_run0_eq : (box18909_12_gram146_left.bind (run row18909Orientation.signs 20 0x91656594619464536152653265916391619465936493619363926390925360929051503154915391)) = box18909_12_gram147_run0 := by decide +kernel

private theorem box18909_12_gram147_run : box18909_12_gram146_left.bind (run row18909Orientation.signs 20 0x91656594619464536152653265916391619465936493619363926390925360929051503154915391) = box18909_12_gram147_run0 :=
  box18909_12_gram147_run0_eq

def box18909_12_gram147 : Tree 12 := .close 20 0x91656594619464536152653265916391619465936493619363926390925360929051503154915391
private theorem box18909_12_gram147_checked : box18909_12_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram146_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram147_run (by decide +kernel)

private def box18909_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram146_right.bind (run row18909Orientation.signs 31 0x2196619591656594619492636453635261526532659163916194645365326391619465936493619363926390213032109253215360925491905121303210))).map Grid.toRows)
private def box18909_12_gram148_run0 : Option (Grid 12) := box18909_12_gram148_run0Rows.map Grid.ofRows
private theorem box18909_12_gram148_run0_eq : (box18909_12_gram146_right.bind (run row18909Orientation.signs 31 0x2196619591656594619492636453635261526532659163916194645365326391619465936493619363926390213032109253215360925491905121303210)) = box18909_12_gram148_run0 := by decide +kernel

private theorem box18909_12_gram148_run : box18909_12_gram146_right.bind (run row18909Orientation.signs 31 0x2196619591656594619492636453635261526532659163916194645365326391619465936493619363926390213032109253215360925491905121303210) = box18909_12_gram148_run0 :=
  box18909_12_gram148_run0_eq

def box18909_12_gram148 : Tree 12 := .close 31 0x2196619591656594619492636453635261526532659163916194645365326391619465936493619363926390213032109253215360925491905121303210
private theorem box18909_12_gram148_checked : box18909_12_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram146_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram148_run (by decide +kernel)

def box18909_12_gram146 : Tree 12 := .split 3 0x925353914391 5 9 (50899934969851) box18909_12_gram147 box18909_12_gram148
private theorem box18909_12_gram146_checked : box18909_12_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram145_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram146_run box18909_12_gram146_left_eq box18909_12_gram146_right_eq box18909_12_gram147_checked box18909_12_gram148_checked

private def box18909_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram145_right.bind (run row18909Orientation.signs 25 0x9541542042966493925363925391403163903210439591742153609254714371905150317495719492535491539193519531))).map Grid.toRows)
private def box18909_12_gram149_run0 : Option (Grid 12) := box18909_12_gram149_run0Rows.map Grid.ofRows
private theorem box18909_12_gram149_run0_eq : (box18909_12_gram145_right.bind (run row18909Orientation.signs 25 0x9541542042966493925363925391403163903210439591742153609254714371905150317495719492535491539193519531)) = box18909_12_gram149_run0 := by decide +kernel

private theorem box18909_12_gram149_run : box18909_12_gram145_right.bind (run row18909Orientation.signs 25 0x9541542042966493925363925391403163903210439591742153609254714371905150317495719492535491539193519531) = box18909_12_gram149_run0 :=
  box18909_12_gram149_run0_eq

def box18909_12_gram149 : Tree 12 := .close 25 0x9541542042966493925363925391403163903210439591742153609254714371905150317495719492535491539193519531
private theorem box18909_12_gram149_checked : box18909_12_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram149_run (by decide +kernel)

def box18909_12_gram145 : Tree 12 := .split 5 0x91747495439575915491 1 9 (109049786404391) box18909_12_gram146 box18909_12_gram149
private theorem box18909_12_gram145_checked : box18909_12_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram141_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram145_run box18909_12_gram145_left_eq box18909_12_gram145_right_eq box18909_12_gram146_checked box18909_12_gram149_checked

def box18909_12_gram141 : Tree 12 := .split 1 0x9174 3 9 (-54872286606937) box18909_12_gram142 box18909_12_gram145
private theorem box18909_12_gram141_checked : box18909_12_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram137_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram141_run box18909_12_gram141_left_eq box18909_12_gram141_right_eq box18909_12_gram142_checked box18909_12_gram145_checked

def box18909_12_gram137 : Tree 12 := .split 0 0x0 5 9 (33544808337840) box18909_12_gram138 box18909_12_gram141
theorem box18909_12_gram137_checked : box18909_12_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram137_run box18909_12_gram137_left_eq box18909_12_gram137_right_eq box18909_12_gram138_checked box18909_12_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
