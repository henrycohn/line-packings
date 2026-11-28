module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_4_gram163_run : box18909_4_gram143_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram143_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram143_right

private def box18909_4_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram143_right 0 0 5 9 (91034913658524) false).map Grid.toRows)
private def box18909_4_gram163_left : Option (Grid 12) := box18909_4_gram163_leftRows.map Grid.ofRows
private theorem box18909_4_gram163_left_eq : splitChild? row18909Orientation.signs box18909_4_gram143_right 0 0 5 9 (91034913658524) false = box18909_4_gram163_left := by decide +kernel

private def box18909_4_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram143_right 0 0 5 9 (91034913658524) true).map Grid.toRows)
private def box18909_4_gram163_right : Option (Grid 12) := box18909_4_gram163_rightRows.map Grid.ofRows
private theorem box18909_4_gram163_right_eq : splitChild? row18909Orientation.signs box18909_4_gram143_right 0 0 5 9 (91034913658524) true = box18909_4_gram163_right := by decide +kernel

private def box18909_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram163_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_4_gram164_run0 : Option (Grid 12) := box18909_4_gram164_run0Rows.map Grid.ofRows
private theorem box18909_4_gram164_run0_eq : (box18909_4_gram163_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_4_gram164_run0 := by decide +kernel

private theorem box18909_4_gram164_run : box18909_4_gram163_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_4_gram164_run0 :=
  box18909_4_gram164_run0_eq

private def box18909_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram164_run0 0 0 1 9 (110007589150080) false).map Grid.toRows)
private def box18909_4_gram164_left : Option (Grid 12) := box18909_4_gram164_leftRows.map Grid.ofRows
private theorem box18909_4_gram164_left_eq : splitChild? row18909Orientation.signs box18909_4_gram164_run0 0 0 1 9 (110007589150080) false = box18909_4_gram164_left := by decide +kernel

private def box18909_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram164_run0 0 0 1 9 (110007589150080) true).map Grid.toRows)
private def box18909_4_gram164_right : Option (Grid 12) := box18909_4_gram164_rightRows.map Grid.ofRows
private theorem box18909_4_gram164_right_eq : splitChild? row18909Orientation.signs box18909_4_gram164_run0 0 0 1 9 (110007589150080) true = box18909_4_gram164_right := by decide +kernel

private def box18909_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram164_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_4_gram165_run0 : Option (Grid 12) := box18909_4_gram165_run0Rows.map Grid.ofRows
private theorem box18909_4_gram165_run0_eq : (box18909_4_gram164_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_4_gram165_run0 := by decide +kernel

private theorem box18909_4_gram165_run : box18909_4_gram164_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_4_gram165_run0 :=
  box18909_4_gram165_run0_eq

private def box18909_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram165_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram165_left : Option (Grid 12) := box18909_4_gram165_leftRows.map Grid.ofRows
private theorem box18909_4_gram165_left_eq : splitChild? row18909Orientation.signs box18909_4_gram165_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram165_left := by decide +kernel

private def box18909_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram165_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram165_right : Option (Grid 12) := box18909_4_gram165_rightRows.map Grid.ofRows
private theorem box18909_4_gram165_right_eq : splitChild? row18909Orientation.signs box18909_4_gram165_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram165_right := by decide +kernel

private def box18909_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram165_left.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_4_gram166_run0 : Option (Grid 12) := box18909_4_gram166_run0Rows.map Grid.ofRows
private theorem box18909_4_gram166_run0_eq : (box18909_4_gram165_left.bind (run row18909Orientation.signs 1 0x4391)) = box18909_4_gram166_run0 := by decide +kernel

private theorem box18909_4_gram166_run : box18909_4_gram165_left.bind (run row18909Orientation.signs 1 0x4391) = box18909_4_gram166_run0 :=
  box18909_4_gram166_run0_eq

private def box18909_4_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram166_run0 0 0 5 9 (72387465145694) false).map Grid.toRows)
private def box18909_4_gram166_left : Option (Grid 12) := box18909_4_gram166_leftRows.map Grid.ofRows
private theorem box18909_4_gram166_left_eq : splitChild? row18909Orientation.signs box18909_4_gram166_run0 0 0 5 9 (72387465145694) false = box18909_4_gram166_left := by decide +kernel

private def box18909_4_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram166_run0 0 0 5 9 (72387465145694) true).map Grid.toRows)
private def box18909_4_gram166_right : Option (Grid 12) := box18909_4_gram166_rightRows.map Grid.ofRows
private theorem box18909_4_gram166_right_eq : splitChild? row18909Orientation.signs box18909_4_gram166_run0 0 0 5 9 (72387465145694) true = box18909_4_gram166_right := by decide +kernel

private def box18909_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram166_left.bind (run row18909Orientation.signs 17 0x61526532659163912130321021966194649361936392639060924395925354915391))).map Grid.toRows)
private def box18909_4_gram167_run0 : Option (Grid 12) := box18909_4_gram167_run0Rows.map Grid.ofRows
private theorem box18909_4_gram167_run0_eq : (box18909_4_gram166_left.bind (run row18909Orientation.signs 17 0x61526532659163912130321021966194649361936392639060924395925354915391)) = box18909_4_gram167_run0 := by decide +kernel

private theorem box18909_4_gram167_run : box18909_4_gram166_left.bind (run row18909Orientation.signs 17 0x61526532659163912130321021966194649361936392639060924395925354915391) = box18909_4_gram167_run0 :=
  box18909_4_gram167_run0_eq

def box18909_4_gram167 : Tree 12 := .close 17 0x61526532659163912130321021966194649361936392639060924395925354915391
private theorem box18909_4_gram167_checked : box18909_4_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram166_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram167_run (by decide +kernel)

private def box18909_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram166_right.bind (run row18909Orientation.signs 18 0x219661956194645392536152653263912130321021966194649361936392639060929253))).map Grid.toRows)
private def box18909_4_gram168_run0 : Option (Grid 12) := box18909_4_gram168_run0Rows.map Grid.ofRows
private theorem box18909_4_gram168_run0_eq : (box18909_4_gram166_right.bind (run row18909Orientation.signs 18 0x219661956194645392536152653263912130321021966194649361936392639060929253)) = box18909_4_gram168_run0 := by decide +kernel

private theorem box18909_4_gram168_run : box18909_4_gram166_right.bind (run row18909Orientation.signs 18 0x219661956194645392536152653263912130321021966194649361936392639060929253) = box18909_4_gram168_run0 :=
  box18909_4_gram168_run0_eq

def box18909_4_gram168 : Tree 12 := .close 18 0x219661956194645392536152653263912130321021966194649361936392639060929253
private theorem box18909_4_gram168_checked : box18909_4_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram166_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram168_run (by decide +kernel)

def box18909_4_gram166 : Tree 12 := .split 1 0x4391 5 9 (72387465145694) box18909_4_gram167 box18909_4_gram168
private theorem box18909_4_gram166_checked : box18909_4_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram165_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram166_run box18909_4_gram166_left_eq box18909_4_gram166_right_eq box18909_4_gram167_checked box18909_4_gram168_checked

private def box18909_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram165_right.bind (run row18909Orientation.signs 31 0x2196619561949263645392536152653265916391213032102196619464536152653263916194645365326391619465936493639263906092925343919031))).map Grid.toRows)
private def box18909_4_gram169_run0 : Option (Grid 12) := box18909_4_gram169_run0Rows.map Grid.ofRows
private theorem box18909_4_gram169_run0_eq : (box18909_4_gram165_right.bind (run row18909Orientation.signs 31 0x2196619561949263645392536152653265916391213032102196619464536152653263916194645365326391619465936493639263906092925343919031)) = box18909_4_gram169_run0 := by decide +kernel

private theorem box18909_4_gram169_run : box18909_4_gram165_right.bind (run row18909Orientation.signs 31 0x2196619561949263645392536152653265916391213032102196619464536152653263916194645365326391619465936493639263906092925343919031) = box18909_4_gram169_run0 :=
  box18909_4_gram169_run0_eq

def box18909_4_gram169 : Tree 12 := .close 31 0x2196619561949263645392536152653265916391213032102196619464536152653263916194645365326391619465936493639263906092925343919031
private theorem box18909_4_gram169_checked : box18909_4_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram165_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram169_run (by decide +kernel)

def box18909_4_gram165 : Tree 12 := .split 2 0x54919051 3 9 (-41371205271069) box18909_4_gram166 box18909_4_gram169
private theorem box18909_4_gram165_checked : box18909_4_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram164_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram165_run box18909_4_gram165_left_eq box18909_4_gram165_right_eq box18909_4_gram166_checked box18909_4_gram169_checked

private def box18909_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram164_right.bind (run row18909Orientation.signs 20 0x92535041403132109174215374915491539143513210917421537491549153919174749143717194))).map Grid.toRows)
private def box18909_4_gram170_run0 : Option (Grid 12) := box18909_4_gram170_run0Rows.map Grid.ofRows
private theorem box18909_4_gram170_run0_eq : (box18909_4_gram164_right.bind (run row18909Orientation.signs 20 0x92535041403132109174215374915491539143513210917421537491549153919174749143717194)) = box18909_4_gram170_run0 := by decide +kernel

private theorem box18909_4_gram170_run : box18909_4_gram164_right.bind (run row18909Orientation.signs 20 0x92535041403132109174215374915491539143513210917421537491549153919174749143717194) = box18909_4_gram170_run0 :=
  box18909_4_gram170_run0_eq

private def box18909_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram170_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram170_left : Option (Grid 12) := box18909_4_gram170_leftRows.map Grid.ofRows
private theorem box18909_4_gram170_left_eq : splitChild? row18909Orientation.signs box18909_4_gram170_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram170_left := by decide +kernel

private def box18909_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram170_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram170_right : Option (Grid 12) := box18909_4_gram170_rightRows.map Grid.ofRows
private theorem box18909_4_gram170_right_eq : splitChild? row18909Orientation.signs box18909_4_gram170_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram170_right := by decide +kernel

private def box18909_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram170_left.bind (run row18909Orientation.signs 32 0x6120219661946094619364539253639260926532639140316390213032106194659364939253215360924351639021303210925321536092549153914391905195319031))).map Grid.toRows)
private def box18909_4_gram171_run0 : Option (Grid 12) := box18909_4_gram171_run0Rows.map Grid.ofRows
private theorem box18909_4_gram171_run0_eq : (box18909_4_gram170_left.bind (run row18909Orientation.signs 32 0x6120219661946094619364539253639260926532639140316390213032106194659364939253215360924351639021303210925321536092549153914391905195319031)) = box18909_4_gram171_run0 := by decide +kernel

private def box18909_4_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram171_run0.bind (run row18909Orientation.signs 2 0x61202196))).map Grid.toRows)
private def box18909_4_gram171_run32 : Option (Grid 12) := box18909_4_gram171_run32Rows.map Grid.ofRows
private theorem box18909_4_gram171_run32_eq : (box18909_4_gram171_run0.bind (run row18909Orientation.signs 2 0x61202196)) = box18909_4_gram171_run32 := by decide +kernel

private theorem box18909_4_gram171_run : box18909_4_gram170_left.bind (run row18909Orientation.signs 34 0x6120219661946094619364539253639260926532639140316390213032106194659364939253215360924351639021303210925321536092549153914391905195319031) = box18909_4_gram171_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x6120219661946094619364539253639260926532639140316390213032106194659364939253215360924351639021303210925321536092549153914391905195319031 box18909_4_gram171_run0_eq (box18909_4_gram171_run32_eq)

def box18909_4_gram171 : Tree 12 := .close 34 0x6120219661946094619364539253639260926532639140316390213032106194659364939253215360924351639021303210925321536092549153914391905195319031
private theorem box18909_4_gram171_checked : box18909_4_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram170_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram171_run (by decide +kernel)

private def box18909_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram170_right.bind (run row18909Orientation.signs 17 0x61956194659364536152653265916391619464936193639263906092905192534391))).map Grid.toRows)
private def box18909_4_gram172_run0 : Option (Grid 12) := box18909_4_gram172_run0Rows.map Grid.ofRows
private theorem box18909_4_gram172_run0_eq : (box18909_4_gram170_right.bind (run row18909Orientation.signs 17 0x61956194659364536152653265916391619464936193639263906092905192534391)) = box18909_4_gram172_run0 := by decide +kernel

private theorem box18909_4_gram172_run : box18909_4_gram170_right.bind (run row18909Orientation.signs 17 0x61956194659364536152653265916391619464936193639263906092905192534391) = box18909_4_gram172_run0 :=
  box18909_4_gram172_run0_eq

def box18909_4_gram172 : Tree 12 := .close 17 0x61956194659364536152653265916391619464936193639263906092905192534391
private theorem box18909_4_gram172_checked : box18909_4_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram170_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram172_run (by decide +kernel)

def box18909_4_gram170 : Tree 12 := .split 20 0x92535041403132109174215374915491539143513210917421537491549153919174749143717194 3 9 (-41371205271069) box18909_4_gram171 box18909_4_gram172
private theorem box18909_4_gram170_checked : box18909_4_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram164_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram170_run box18909_4_gram170_left_eq box18909_4_gram170_right_eq box18909_4_gram171_checked box18909_4_gram172_checked

def box18909_4_gram164 : Tree 12 := .split 2 0x43955491 1 9 (110007589150080) box18909_4_gram165 box18909_4_gram170
private theorem box18909_4_gram164_checked : box18909_4_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram163_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram164_run box18909_4_gram164_left_eq box18909_4_gram164_right_eq box18909_4_gram165_checked box18909_4_gram170_checked

private def box18909_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram163_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_4_gram173_run0 : Option (Grid 12) := box18909_4_gram173_run0Rows.map Grid.ofRows
private theorem box18909_4_gram173_run0_eq : (box18909_4_gram163_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_4_gram173_run0 := by decide +kernel

private theorem box18909_4_gram173_run : box18909_4_gram163_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_4_gram173_run0 :=
  box18909_4_gram173_run0_eq

private def box18909_4_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram173_run0 0 0 1 9 (110226205190196) false).map Grid.toRows)
private def box18909_4_gram173_left : Option (Grid 12) := box18909_4_gram173_leftRows.map Grid.ofRows
private theorem box18909_4_gram173_left_eq : splitChild? row18909Orientation.signs box18909_4_gram173_run0 0 0 1 9 (110226205190196) false = box18909_4_gram173_left := by decide +kernel

private def box18909_4_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram173_run0 0 0 1 9 (110226205190196) true).map Grid.toRows)
private def box18909_4_gram173_right : Option (Grid 12) := box18909_4_gram173_rightRows.map Grid.ofRows
private theorem box18909_4_gram173_right_eq : splitChild? row18909Orientation.signs box18909_4_gram173_run0 0 0 1 9 (110226205190196) true = box18909_4_gram173_right := by decide +kernel

private def box18909_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram173_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_4_gram174_run0 : Option (Grid 12) := box18909_4_gram174_run0Rows.map Grid.ofRows
private theorem box18909_4_gram174_run0_eq : (box18909_4_gram173_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_4_gram174_run0 := by decide +kernel

private theorem box18909_4_gram174_run : box18909_4_gram173_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_4_gram174_run0 :=
  box18909_4_gram174_run0_eq

private def box18909_4_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram174_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram174_left : Option (Grid 12) := box18909_4_gram174_leftRows.map Grid.ofRows
private theorem box18909_4_gram174_left_eq : splitChild? row18909Orientation.signs box18909_4_gram174_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram174_left := by decide +kernel

private def box18909_4_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram174_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram174_right : Option (Grid 12) := box18909_4_gram174_rightRows.map Grid.ofRows
private theorem box18909_4_gram174_right_eq : splitChild? row18909Orientation.signs box18909_4_gram174_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram174_right := by decide +kernel

private def box18909_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram174_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_4_gram175_run0 : Option (Grid 12) := box18909_4_gram175_run0Rows.map Grid.ofRows
private theorem box18909_4_gram175_run0_eq : (box18909_4_gram174_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_4_gram175_run0 := by decide +kernel

private theorem box18909_4_gram175_run : box18909_4_gram174_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_4_gram175_run0 :=
  box18909_4_gram175_run0_eq

private def box18909_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram175_run0 0 0 5 9 (109682362171354) false).map Grid.toRows)
private def box18909_4_gram175_left : Option (Grid 12) := box18909_4_gram175_leftRows.map Grid.ofRows
private theorem box18909_4_gram175_left_eq : splitChild? row18909Orientation.signs box18909_4_gram175_run0 0 0 5 9 (109682362171354) false = box18909_4_gram175_left := by decide +kernel

private def box18909_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram175_run0 0 0 5 9 (109682362171354) true).map Grid.toRows)
private def box18909_4_gram175_right : Option (Grid 12) := box18909_4_gram175_rightRows.map Grid.ofRows
private theorem box18909_4_gram175_right_eq : splitChild? row18909Orientation.signs box18909_4_gram175_run0 0 0 5 9 (109682362171354) true = box18909_4_gram175_right := by decide +kernel

private def box18909_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram175_left.bind (run row18909Orientation.signs 2 0x92539051))).map Grid.toRows)
private def box18909_4_gram176_run0 : Option (Grid 12) := box18909_4_gram176_run0Rows.map Grid.ofRows
private theorem box18909_4_gram176_run0_eq : (box18909_4_gram175_left.bind (run row18909Orientation.signs 2 0x92539051)) = box18909_4_gram176_run0 := by decide +kernel

private theorem box18909_4_gram176_run : box18909_4_gram175_left.bind (run row18909Orientation.signs 2 0x92539051) = box18909_4_gram176_run0 :=
  box18909_4_gram176_run0_eq

private def box18909_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram176_run0 0 0 1 9 (95428610337366) false).map Grid.toRows)
private def box18909_4_gram176_left : Option (Grid 12) := box18909_4_gram176_leftRows.map Grid.ofRows
private theorem box18909_4_gram176_left_eq : splitChild? row18909Orientation.signs box18909_4_gram176_run0 0 0 1 9 (95428610337366) false = box18909_4_gram176_left := by decide +kernel

private def box18909_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram176_run0 0 0 1 9 (95428610337366) true).map Grid.toRows)
private def box18909_4_gram176_right : Option (Grid 12) := box18909_4_gram176_rightRows.map Grid.ofRows
private theorem box18909_4_gram176_right_eq : splitChild? row18909Orientation.signs box18909_4_gram176_run0 0 0 1 9 (95428610337366) true = box18909_4_gram176_right := by decide +kernel

private def box18909_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram176_left.bind (run row18909Orientation.signs 16 0x4321213032104296219661946493619363926390321092532153539143919031))).map Grid.toRows)
private def box18909_4_gram177_run0 : Option (Grid 12) := box18909_4_gram177_run0Rows.map Grid.ofRows
private theorem box18909_4_gram177_run0_eq : (box18909_4_gram176_left.bind (run row18909Orientation.signs 16 0x4321213032104296219661946493619363926390321092532153539143919031)) = box18909_4_gram177_run0 := by decide +kernel

private theorem box18909_4_gram177_run : box18909_4_gram176_left.bind (run row18909Orientation.signs 16 0x4321213032104296219661946493619363926390321092532153539143919031) = box18909_4_gram177_run0 :=
  box18909_4_gram177_run0_eq

def box18909_4_gram177 : Tree 12 := .close 16 0x4321213032104296219661946493619363926390321092532153539143919031
private theorem box18909_4_gram177_checked : box18909_4_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram177_run (by decide +kernel)

private def box18909_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram176_right.bind (run row18909Orientation.signs 18 0x916561946453615265326391619464536532639161946593649363906092549143919051))).map Grid.toRows)
private def box18909_4_gram178_run0 : Option (Grid 12) := box18909_4_gram178_run0Rows.map Grid.ofRows
private theorem box18909_4_gram178_run0_eq : (box18909_4_gram176_right.bind (run row18909Orientation.signs 18 0x916561946453615265326391619464536532639161946593649363906092549143919051)) = box18909_4_gram178_run0 := by decide +kernel

private theorem box18909_4_gram178_run : box18909_4_gram176_right.bind (run row18909Orientation.signs 18 0x916561946453615265326391619464536532639161946593649363906092549143919051) = box18909_4_gram178_run0 :=
  box18909_4_gram178_run0_eq

def box18909_4_gram178 : Tree 12 := .close 18 0x916561946453615265326391619464536532639161946593649363906092549143919051
private theorem box18909_4_gram178_checked : box18909_4_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram178_run (by decide +kernel)

def box18909_4_gram176 : Tree 12 := .split 2 0x92539051 1 9 (95428610337366) box18909_4_gram177 box18909_4_gram178
private theorem box18909_4_gram176_checked : box18909_4_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram175_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram176_run box18909_4_gram176_left_eq box18909_4_gram176_right_eq box18909_4_gram177_checked box18909_4_gram178_checked

private def box18909_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram175_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051))).map Grid.toRows)
private def box18909_4_gram179_run0 : Option (Grid 12) := box18909_4_gram179_run0Rows.map Grid.ofRows
private theorem box18909_4_gram179_run0_eq : (box18909_4_gram175_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051)) = box18909_4_gram179_run0 := by decide +kernel

private theorem box18909_4_gram179_run : box18909_4_gram175_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051) = box18909_4_gram179_run0 :=
  box18909_4_gram179_run0_eq

private def box18909_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram179_run0 0 0 1 9 (95428610337366) false).map Grid.toRows)
private def box18909_4_gram179_left : Option (Grid 12) := box18909_4_gram179_leftRows.map Grid.ofRows
private theorem box18909_4_gram179_left_eq : splitChild? row18909Orientation.signs box18909_4_gram179_run0 0 0 1 9 (95428610337366) false = box18909_4_gram179_left := by decide +kernel

private def box18909_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram179_run0 0 0 1 9 (95428610337366) true).map Grid.toRows)
private def box18909_4_gram179_right : Option (Grid 12) := box18909_4_gram179_rightRows.map Grid.ofRows
private theorem box18909_4_gram179_right_eq : splitChild? row18909Orientation.signs box18909_4_gram179_run0 0 0 1 9 (95428610337366) true = box18909_4_gram179_right := by decide +kernel

private def box18909_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram179_left.bind (run row18909Orientation.signs 13 0x4296645363926532925142316390923021303210219343919031))).map Grid.toRows)
private def box18909_4_gram180_run0 : Option (Grid 12) := box18909_4_gram180_run0Rows.map Grid.ofRows
private theorem box18909_4_gram180_run0_eq : (box18909_4_gram179_left.bind (run row18909Orientation.signs 13 0x4296645363926532925142316390923021303210219343919031)) = box18909_4_gram180_run0 := by decide +kernel

private theorem box18909_4_gram180_run : box18909_4_gram179_left.bind (run row18909Orientation.signs 13 0x4296645363926532925142316390923021303210219343919031) = box18909_4_gram180_run0 :=
  box18909_4_gram180_run0_eq

def box18909_4_gram180 : Tree 12 := .close 13 0x4296645363926532925142316390923021303210219343919031
private theorem box18909_4_gram180_checked : box18909_4_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram179_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram180_run (by decide +kernel)

private def box18909_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram179_right.bind (run row18909Orientation.signs 24 0x432121303210429621966194645392536152653263912130619464536532639163903290619464535491439190519031))).map Grid.toRows)
private def box18909_4_gram181_run0 : Option (Grid 12) := box18909_4_gram181_run0Rows.map Grid.ofRows
private theorem box18909_4_gram181_run0_eq : (box18909_4_gram179_right.bind (run row18909Orientation.signs 24 0x432121303210429621966194645392536152653263912130619464536532639163903290619464535491439190519031)) = box18909_4_gram181_run0 := by decide +kernel

private theorem box18909_4_gram181_run : box18909_4_gram179_right.bind (run row18909Orientation.signs 24 0x432121303210429621966194645392536152653263912130619464536532639163903290619464535491439190519031) = box18909_4_gram181_run0 :=
  box18909_4_gram181_run0_eq

def box18909_4_gram181 : Tree 12 := .close 24 0x432121303210429621966194645392536152653263912130619464536532639163903290619464535491439190519031
private theorem box18909_4_gram181_checked : box18909_4_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram179_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram181_run (by decide +kernel)

def box18909_4_gram179 : Tree 12 := .split 6 0x653263906395659392539051 1 9 (95428610337366) box18909_4_gram180 box18909_4_gram181
private theorem box18909_4_gram179_checked : box18909_4_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram175_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram179_run box18909_4_gram179_left_eq box18909_4_gram179_right_eq box18909_4_gram180_checked box18909_4_gram181_checked

def box18909_4_gram175 : Tree 12 := .split 1 0x9031 5 9 (109682362171354) box18909_4_gram176 box18909_4_gram179
private theorem box18909_4_gram175_checked : box18909_4_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram174_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram175_run box18909_4_gram175_left_eq box18909_4_gram175_right_eq box18909_4_gram176_checked box18909_4_gram179_checked

private def box18909_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram174_right.bind (run row18909Orientation.signs 25 0x7431432142966493639292314231639021303210219392536052905150212130321021939253213032102193925343919031))).map Grid.toRows)
private def box18909_4_gram182_run0 : Option (Grid 12) := box18909_4_gram182_run0Rows.map Grid.ofRows
private theorem box18909_4_gram182_run0_eq : (box18909_4_gram174_right.bind (run row18909Orientation.signs 25 0x7431432142966493639292314231639021303210219392536052905150212130321021939253213032102193925343919031)) = box18909_4_gram182_run0 := by decide +kernel

private theorem box18909_4_gram182_run : box18909_4_gram174_right.bind (run row18909Orientation.signs 25 0x7431432142966493639292314231639021303210219392536052905150212130321021939253213032102193925343919031) = box18909_4_gram182_run0 :=
  box18909_4_gram182_run0_eq

def box18909_4_gram182 : Tree 12 := .close 25 0x7431432142966493639292314231639021303210219392536052905150212130321021939253213032102193925343919031
private theorem box18909_4_gram182_checked : box18909_4_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram174_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram182_run (by decide +kernel)

def box18909_4_gram174 : Tree 12 := .split 2 0x43955491 3 9 (-41371205271069) box18909_4_gram175 box18909_4_gram182
private theorem box18909_4_gram174_checked : box18909_4_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram173_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram174_run box18909_4_gram174_left_eq box18909_4_gram174_right_eq box18909_4_gram175_checked box18909_4_gram182_checked

private def box18909_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram173_right.bind (run row18909Orientation.signs 13 0x9174749143519174749161949174749154919174749143717194))).map Grid.toRows)
private def box18909_4_gram183_run0 : Option (Grid 12) := box18909_4_gram183_run0Rows.map Grid.ofRows
private theorem box18909_4_gram183_run0_eq : (box18909_4_gram173_right.bind (run row18909Orientation.signs 13 0x9174749143519174749161949174749154919174749143717194)) = box18909_4_gram183_run0 := by decide +kernel

private theorem box18909_4_gram183_run : box18909_4_gram173_right.bind (run row18909Orientation.signs 13 0x9174749143519174749161949174749154919174749143717194) = box18909_4_gram183_run0 :=
  box18909_4_gram183_run0_eq

private def box18909_4_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram183_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram183_left : Option (Grid 12) := box18909_4_gram183_leftRows.map Grid.ofRows
private theorem box18909_4_gram183_left_eq : splitChild? row18909Orientation.signs box18909_4_gram183_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram183_left := by decide +kernel

private def box18909_4_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram183_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram183_right : Option (Grid 12) := box18909_4_gram183_rightRows.map Grid.ofRows
private theorem box18909_4_gram183_right_eq : splitChild? row18909Orientation.signs box18909_4_gram183_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram183_right := by decide +kernel

private def box18909_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram183_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_4_gram184_run0 : Option (Grid 12) := box18909_4_gram184_run0Rows.map Grid.ofRows
private theorem box18909_4_gram184_run0_eq : (box18909_4_gram183_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_4_gram184_run0 := by decide +kernel

private theorem box18909_4_gram184_run : box18909_4_gram183_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_4_gram184_run0 :=
  box18909_4_gram184_run0_eq

private def box18909_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram184_run0 0 0 5 9 (109682362171354) false).map Grid.toRows)
private def box18909_4_gram184_left : Option (Grid 12) := box18909_4_gram184_leftRows.map Grid.ofRows
private theorem box18909_4_gram184_left_eq : splitChild? row18909Orientation.signs box18909_4_gram184_run0 0 0 5 9 (109682362171354) false = box18909_4_gram184_left := by decide +kernel

private def box18909_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram184_run0 0 0 5 9 (109682362171354) true).map Grid.toRows)
private def box18909_4_gram184_right : Option (Grid 12) := box18909_4_gram184_rightRows.map Grid.ofRows
private theorem box18909_4_gram184_right_eq : splitChild? row18909Orientation.signs box18909_4_gram184_run0 0 0 5 9 (109682362171354) true = box18909_4_gram184_right := by decide +kernel

private def box18909_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram184_left.bind (run row18909Orientation.signs 26 0x92414231924021303210429621966194619364536392653242314031639032106593215360924351639063959253549153919051))).map Grid.toRows)
private def box18909_4_gram185_run0 : Option (Grid 12) := box18909_4_gram185_run0Rows.map Grid.ofRows
private theorem box18909_4_gram185_run0_eq : (box18909_4_gram184_left.bind (run row18909Orientation.signs 26 0x92414231924021303210429621966194619364536392653242314031639032106593215360924351639063959253549153919051)) = box18909_4_gram185_run0 := by decide +kernel

private theorem box18909_4_gram185_run : box18909_4_gram184_left.bind (run row18909Orientation.signs 26 0x92414231924021303210429621966194619364536392653242314031639032106593215360924351639063959253549153919051) = box18909_4_gram185_run0 :=
  box18909_4_gram185_run0_eq

def box18909_4_gram185 : Tree 12 := .close 26 0x92414231924021303210429621966194619364536392653242314031639032106593215360924351639063959253549153919051
private theorem box18909_4_gram185_checked : box18909_4_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram184_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram185_run (by decide +kernel)

private def box18909_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram184_right.bind (run row18909Orientation.signs 5 0x63906395659354919051))).map Grid.toRows)
private def box18909_4_gram186_run0 : Option (Grid 12) := box18909_4_gram186_run0Rows.map Grid.ofRows
private theorem box18909_4_gram186_run0_eq : (box18909_4_gram184_right.bind (run row18909Orientation.signs 5 0x63906395659354919051)) = box18909_4_gram186_run0 := by decide +kernel

private theorem box18909_4_gram186_run : box18909_4_gram184_right.bind (run row18909Orientation.signs 5 0x63906395659354919051) = box18909_4_gram186_run0 :=
  box18909_4_gram186_run0_eq

private def box18909_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram186_run0 0 0 3 9 (-53104337942648) false).map Grid.toRows)
private def box18909_4_gram186_left : Option (Grid 12) := box18909_4_gram186_leftRows.map Grid.ofRows
private theorem box18909_4_gram186_left_eq : splitChild? row18909Orientation.signs box18909_4_gram186_run0 0 0 3 9 (-53104337942648) false = box18909_4_gram186_left := by decide +kernel

private def box18909_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram186_run0 0 0 3 9 (-53104337942648) true).map Grid.toRows)
private def box18909_4_gram186_right : Option (Grid 12) := box18909_4_gram186_rightRows.map Grid.ofRows
private theorem box18909_4_gram186_right_eq : splitChild? row18909Orientation.signs box18909_4_gram186_run0 0 0 3 9 (-53104337942648) true = box18909_4_gram186_right := by decide +kernel

private def box18909_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram186_left.bind (run row18909Orientation.signs 21 0x543154214321213032104296219464534253653263916390429661946453925365326391539143919031))).map Grid.toRows)
private def box18909_4_gram187_run0 : Option (Grid 12) := box18909_4_gram187_run0Rows.map Grid.ofRows
private theorem box18909_4_gram187_run0_eq : (box18909_4_gram186_left.bind (run row18909Orientation.signs 21 0x543154214321213032104296219464534253653263916390429661946453925365326391539143919031)) = box18909_4_gram187_run0 := by decide +kernel

private theorem box18909_4_gram187_run : box18909_4_gram186_left.bind (run row18909Orientation.signs 21 0x543154214321213032104296219464534253653263916390429661946453925365326391539143919031) = box18909_4_gram187_run0 :=
  box18909_4_gram187_run0_eq

def box18909_4_gram187 : Tree 12 := .close 21 0x543154214321213032104296219464534253653263916390429661946453925365326391539143919031
private theorem box18909_4_gram187_checked : box18909_4_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram186_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram187_run (by decide +kernel)

private def box18909_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram186_right.bind (run row18909Orientation.signs 32 0x91656194645361526532639143216390329092402130321042966194219464539253609265326391423140316390329042966194645392536532439190316390))).map Grid.toRows)
private def box18909_4_gram188_run0 : Option (Grid 12) := box18909_4_gram188_run0Rows.map Grid.ofRows
private theorem box18909_4_gram188_run0_eq : (box18909_4_gram186_right.bind (run row18909Orientation.signs 32 0x91656194645361526532639143216390329092402130321042966194219464539253609265326391423140316390329042966194645392536532439190316390)) = box18909_4_gram188_run0 := by decide +kernel

private theorem box18909_4_gram188_run : box18909_4_gram186_right.bind (run row18909Orientation.signs 32 0x91656194645361526532639143216390329092402130321042966194219464539253609265326391423140316390329042966194645392536532439190316390) = box18909_4_gram188_run0 :=
  box18909_4_gram188_run0_eq

def box18909_4_gram188 : Tree 12 := .close 32 0x91656194645361526532639143216390329092402130321042966194219464539253609265326391423140316390329042966194645392536532439190316390
private theorem box18909_4_gram188_checked : box18909_4_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram186_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram188_run (by decide +kernel)

def box18909_4_gram186 : Tree 12 := .split 5 0x63906395659354919051 3 9 (-53104337942648) box18909_4_gram187 box18909_4_gram188
private theorem box18909_4_gram186_checked : box18909_4_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram184_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram186_run box18909_4_gram186_left_eq box18909_4_gram186_right_eq box18909_4_gram187_checked box18909_4_gram188_checked

def box18909_4_gram184 : Tree 12 := .split 2 0x43919031 5 9 (109682362171354) box18909_4_gram185 box18909_4_gram186
private theorem box18909_4_gram184_checked : box18909_4_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram183_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram184_run box18909_4_gram184_left_eq box18909_4_gram184_right_eq box18909_4_gram185_checked box18909_4_gram186_checked

private def box18909_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram183_right.bind (run row18909Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box18909_4_gram189_run0 : Option (Grid 12) := box18909_4_gram189_run0Rows.map Grid.ofRows
private theorem box18909_4_gram189_run0_eq : (box18909_4_gram183_right.bind (run row18909Orientation.signs 3 0x403143919031)) = box18909_4_gram189_run0 := by decide +kernel

private theorem box18909_4_gram189_run : box18909_4_gram183_right.bind (run row18909Orientation.signs 3 0x403143919031) = box18909_4_gram189_run0 :=
  box18909_4_gram189_run0_eq

private def box18909_4_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram189_run0 0 0 5 9 (109682362171354) false).map Grid.toRows)
private def box18909_4_gram189_left : Option (Grid 12) := box18909_4_gram189_leftRows.map Grid.ofRows
private theorem box18909_4_gram189_left_eq : splitChild? row18909Orientation.signs box18909_4_gram189_run0 0 0 5 9 (109682362171354) false = box18909_4_gram189_left := by decide +kernel

private def box18909_4_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram189_run0 0 0 5 9 (109682362171354) true).map Grid.toRows)
private def box18909_4_gram189_right : Option (Grid 12) := box18909_4_gram189_rightRows.map Grid.ofRows
private theorem box18909_4_gram189_right_eq : splitChild? row18909Orientation.signs box18909_4_gram189_run0 0 0 5 9 (109682362171354) true = box18909_4_gram189_right := by decide +kernel

private def box18909_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram189_left.bind (run row18909Orientation.signs 16 0x9241423192402130321042962196619464936193639242316390609292539051))).map Grid.toRows)
private def box18909_4_gram190_run0 : Option (Grid 12) := box18909_4_gram190_run0Rows.map Grid.ofRows
private theorem box18909_4_gram190_run0_eq : (box18909_4_gram189_left.bind (run row18909Orientation.signs 16 0x9241423192402130321042962196619464936193639242316390609292539051)) = box18909_4_gram190_run0 := by decide +kernel

private theorem box18909_4_gram190_run : box18909_4_gram189_left.bind (run row18909Orientation.signs 16 0x9241423192402130321042962196619464936193639242316390609292539051) = box18909_4_gram190_run0 :=
  box18909_4_gram190_run0_eq

def box18909_4_gram190 : Tree 12 := .close 16 0x9241423192402130321042962196619464936193639242316390609292539051
private theorem box18909_4_gram190_checked : box18909_4_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram189_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram190_run (by decide +kernel)

private def box18909_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram189_right.bind (run row18909Orientation.signs 16 0x9253215360929051502132902130925390515021329021309253329092539051))).map Grid.toRows)
private def box18909_4_gram191_run0 : Option (Grid 12) := box18909_4_gram191_run0Rows.map Grid.ofRows
private theorem box18909_4_gram191_run0_eq : (box18909_4_gram189_right.bind (run row18909Orientation.signs 16 0x9253215360929051502132902130925390515021329021309253329092539051)) = box18909_4_gram191_run0 := by decide +kernel

private theorem box18909_4_gram191_run : box18909_4_gram189_right.bind (run row18909Orientation.signs 16 0x9253215360929051502132902130925390515021329021309253329092539051) = box18909_4_gram191_run0 :=
  box18909_4_gram191_run0_eq

private def box18909_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram191_run0 0 0 3 9 (-29638072599490) false).map Grid.toRows)
private def box18909_4_gram191_left : Option (Grid 12) := box18909_4_gram191_leftRows.map Grid.ofRows
private theorem box18909_4_gram191_left_eq : splitChild? row18909Orientation.signs box18909_4_gram191_run0 0 0 3 9 (-29638072599490) false = box18909_4_gram191_left := by decide +kernel

private def box18909_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram191_run0 0 0 3 9 (-29638072599490) true).map Grid.toRows)
private def box18909_4_gram191_right : Option (Grid 12) := box18909_4_gram191_rightRows.map Grid.ofRows
private theorem box18909_4_gram191_right_eq : splitChild? row18909Orientation.signs box18909_4_gram191_run0 0 0 3 9 (-29638072599490) true = box18909_4_gram191_right := by decide +kernel

private def box18909_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram191_left.bind (run row18909Orientation.signs 22 0x4321213032104296219464539253653263914231213042966194645363903290639565936092439190316390))).map Grid.toRows)
private def box18909_4_gram192_run0 : Option (Grid 12) := box18909_4_gram192_run0Rows.map Grid.ofRows
private theorem box18909_4_gram192_run0_eq : (box18909_4_gram191_left.bind (run row18909Orientation.signs 22 0x4321213032104296219464539253653263914231213042966194645363903290639565936092439190316390)) = box18909_4_gram192_run0 := by decide +kernel

private theorem box18909_4_gram192_run : box18909_4_gram191_left.bind (run row18909Orientation.signs 22 0x4321213032104296219464539253653263914231213042966194645363903290639565936092439190316390) = box18909_4_gram192_run0 :=
  box18909_4_gram192_run0_eq

def box18909_4_gram192 : Tree 12 := .close 22 0x4321213032104296219464539253653263914231213042966194645363903290639565936092439190316390
private theorem box18909_4_gram192_checked : box18909_4_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram191_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram192_run (by decide +kernel)

private def box18909_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram191_right.bind (run row18909Orientation.signs 17 0x42966493925363924231639021303210219392536092439190519031502132902130))).map Grid.toRows)
private def box18909_4_gram193_run0 : Option (Grid 12) := box18909_4_gram193_run0Rows.map Grid.ofRows
private theorem box18909_4_gram193_run0_eq : (box18909_4_gram191_right.bind (run row18909Orientation.signs 17 0x42966493925363924231639021303210219392536092439190519031502132902130)) = box18909_4_gram193_run0 := by decide +kernel

private theorem box18909_4_gram193_run : box18909_4_gram191_right.bind (run row18909Orientation.signs 17 0x42966493925363924231639021303210219392536092439190519031502132902130) = box18909_4_gram193_run0 :=
  box18909_4_gram193_run0_eq

def box18909_4_gram193 : Tree 12 := .close 17 0x42966493925363924231639021303210219392536092439190519031502132902130
private theorem box18909_4_gram193_checked : box18909_4_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram193_run (by decide +kernel)

def box18909_4_gram191 : Tree 12 := .split 16 0x9253215360929051502132902130925390515021329021309253329092539051 3 9 (-29638072599490) box18909_4_gram192 box18909_4_gram193
private theorem box18909_4_gram191_checked : box18909_4_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram189_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram191_run box18909_4_gram191_left_eq box18909_4_gram191_right_eq box18909_4_gram192_checked box18909_4_gram193_checked

def box18909_4_gram189 : Tree 12 := .split 3 0x403143919031 5 9 (109682362171354) box18909_4_gram190 box18909_4_gram191
private theorem box18909_4_gram189_checked : box18909_4_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram183_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram189_run box18909_4_gram189_left_eq box18909_4_gram189_right_eq box18909_4_gram190_checked box18909_4_gram191_checked

def box18909_4_gram183 : Tree 12 := .split 13 0x9174749143519174749161949174749154919174749143717194 3 9 (-41371205271069) box18909_4_gram184 box18909_4_gram189
private theorem box18909_4_gram183_checked : box18909_4_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram173_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram183_run box18909_4_gram183_left_eq box18909_4_gram183_right_eq box18909_4_gram184_checked box18909_4_gram189_checked

def box18909_4_gram173 : Tree 12 := .split 1 0x9051 1 9 (110226205190196) box18909_4_gram174 box18909_4_gram183
private theorem box18909_4_gram173_checked : box18909_4_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram163_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram173_run box18909_4_gram173_left_eq box18909_4_gram173_right_eq box18909_4_gram174_checked box18909_4_gram183_checked

def box18909_4_gram163 : Tree 12 := .split 0 0x0 5 9 (91034913658524) box18909_4_gram164 box18909_4_gram173
theorem box18909_4_gram163_checked : box18909_4_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram143_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram163_run box18909_4_gram163_left_eq box18909_4_gram163_right_eq box18909_4_gram164_checked box18909_4_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
