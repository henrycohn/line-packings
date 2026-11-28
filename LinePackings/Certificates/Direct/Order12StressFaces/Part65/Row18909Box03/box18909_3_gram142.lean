module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram141_left.bind (run row18909Orientation.signs 8 0x91747491917474919174749163979174))).map Grid.toRows)
private def box18909_3_gram142_run0 : Option (Grid 12) := box18909_3_gram142_run0Rows.map Grid.ofRows
private theorem box18909_3_gram142_run0_eq : (box18909_3_gram141_left.bind (run row18909Orientation.signs 8 0x91747491917474919174749163979174)) = box18909_3_gram142_run0 := by decide +kernel

private theorem box18909_3_gram142_run : box18909_3_gram141_left.bind (run row18909Orientation.signs 8 0x91747491917474919174749163979174) = box18909_3_gram142_run0 :=
  box18909_3_gram142_run0_eq

private def box18909_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram142_run0 0 0 5 9 (89908653646550) false).map Grid.toRows)
private def box18909_3_gram142_left : Option (Grid 12) := box18909_3_gram142_leftRows.map Grid.ofRows
private theorem box18909_3_gram142_left_eq : splitChild? row18909Orientation.signs box18909_3_gram142_run0 0 0 5 9 (89908653646550) false = box18909_3_gram142_left := by decide +kernel

private def box18909_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram142_run0 0 0 5 9 (89908653646550) true).map Grid.toRows)
private def box18909_3_gram142_right : Option (Grid 12) := box18909_3_gram142_rightRows.map Grid.ofRows
private theorem box18909_3_gram142_right_eq : splitChild? row18909Orientation.signs box18909_3_gram142_run0 0 0 5 9 (89908653646550) true = box18909_3_gram142_right := by decide +kernel

private theorem box18909_3_gram143_run : box18909_3_gram142_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram142_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram142_left

private def box18909_3_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram142_left 0 0 1 9 (109659069957389) false).map Grid.toRows)
private def box18909_3_gram143_left : Option (Grid 12) := box18909_3_gram143_leftRows.map Grid.ofRows
private theorem box18909_3_gram143_left_eq : splitChild? row18909Orientation.signs box18909_3_gram142_left 0 0 1 9 (109659069957389) false = box18909_3_gram143_left := by decide +kernel

private def box18909_3_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram142_left 0 0 1 9 (109659069957389) true).map Grid.toRows)
private def box18909_3_gram143_right : Option (Grid 12) := box18909_3_gram143_rightRows.map Grid.ofRows
private theorem box18909_3_gram143_right_eq : splitChild? row18909Orientation.signs box18909_3_gram142_left 0 0 1 9 (109659069957389) true = box18909_3_gram143_right := by decide +kernel

private def box18909_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram143_left.bind (run row18909Orientation.signs 4 0x4351549143919051))).map Grid.toRows)
private def box18909_3_gram144_run0 : Option (Grid 12) := box18909_3_gram144_run0Rows.map Grid.ofRows
private theorem box18909_3_gram144_run0_eq : (box18909_3_gram143_left.bind (run row18909Orientation.signs 4 0x4351549143919051)) = box18909_3_gram144_run0 := by decide +kernel

private theorem box18909_3_gram144_run : box18909_3_gram143_left.bind (run row18909Orientation.signs 4 0x4351549143919051) = box18909_3_gram144_run0 :=
  box18909_3_gram144_run0_eq

private def box18909_3_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram144_run0 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram144_left : Option (Grid 12) := box18909_3_gram144_leftRows.map Grid.ofRows
private theorem box18909_3_gram144_left_eq : splitChild? row18909Orientation.signs box18909_3_gram144_run0 0 0 3 9 (-87492275760244) false = box18909_3_gram144_left := by decide +kernel

private def box18909_3_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram144_run0 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram144_right : Option (Grid 12) := box18909_3_gram144_rightRows.map Grid.ofRows
private theorem box18909_3_gram144_right_eq : splitChild? row18909Orientation.signs box18909_3_gram144_run0 0 0 3 9 (-87492275760244) true = box18909_3_gram144_right := by decide +kernel

private def box18909_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram144_left.bind (run row18909Orientation.signs 13 0x9165659461946453615265325431639063975391439195319031))).map Grid.toRows)
private def box18909_3_gram145_run0 : Option (Grid 12) := box18909_3_gram145_run0Rows.map Grid.ofRows
private theorem box18909_3_gram145_run0_eq : (box18909_3_gram144_left.bind (run row18909Orientation.signs 13 0x9165659461946453615265325431639063975391439195319031)) = box18909_3_gram145_run0 := by decide +kernel

private theorem box18909_3_gram145_run : box18909_3_gram144_left.bind (run row18909Orientation.signs 13 0x9165659461946453615265325431639063975391439195319031) = box18909_3_gram145_run0 :=
  box18909_3_gram145_run0_eq

def box18909_3_gram145 : Tree 12 := .close 13 0x9165659461946453615265325431639063975391439195319031
private theorem box18909_3_gram145_checked : box18909_3_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram144_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram145_run (by decide +kernel)

private def box18909_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram144_right.bind (run row18909Orientation.signs 3 0x639021535391))).map Grid.toRows)
private def box18909_3_gram146_run0 : Option (Grid 12) := box18909_3_gram146_run0Rows.map Grid.ofRows
private theorem box18909_3_gram146_run0_eq : (box18909_3_gram144_right.bind (run row18909Orientation.signs 3 0x639021535391)) = box18909_3_gram146_run0 := by decide +kernel

private theorem box18909_3_gram146_run : box18909_3_gram144_right.bind (run row18909Orientation.signs 3 0x639021535391) = box18909_3_gram146_run0 :=
  box18909_3_gram146_run0_eq

private def box18909_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram146_run0 0 0 5 9 (70935269949845) false).map Grid.toRows)
private def box18909_3_gram146_left : Option (Grid 12) := box18909_3_gram146_leftRows.map Grid.ofRows
private theorem box18909_3_gram146_left_eq : splitChild? row18909Orientation.signs box18909_3_gram146_run0 0 0 5 9 (70935269949845) false = box18909_3_gram146_left := by decide +kernel

private def box18909_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram146_run0 0 0 5 9 (70935269949845) true).map Grid.toRows)
private def box18909_3_gram146_right : Option (Grid 12) := box18909_3_gram146_rightRows.map Grid.ofRows
private theorem box18909_3_gram146_right_eq : splitChild? row18909Orientation.signs box18909_3_gram146_run0 0 0 5 9 (70935269949845) true = box18909_3_gram146_right := by decide +kernel

private def box18909_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram146_left.bind (run row18909Orientation.signs 21 0x543253414321213032104296219661946453925342536152653243512130321043956593215354915391))).map Grid.toRows)
private def box18909_3_gram147_run0 : Option (Grid 12) := box18909_3_gram147_run0Rows.map Grid.ofRows
private theorem box18909_3_gram147_run0_eq : (box18909_3_gram146_left.bind (run row18909Orientation.signs 21 0x543253414321213032104296219661946453925342536152653243512130321043956593215354915391)) = box18909_3_gram147_run0 := by decide +kernel

private theorem box18909_3_gram147_run : box18909_3_gram146_left.bind (run row18909Orientation.signs 21 0x543253414321213032104296219661946453925342536152653243512130321043956593215354915391) = box18909_3_gram147_run0 :=
  box18909_3_gram147_run0_eq

def box18909_3_gram147 : Tree 12 := .close 21 0x543253414321213032104296219661946453925342536152653243512130321043956593215354915391
private theorem box18909_3_gram147_checked : box18909_3_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram146_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram147_run (by decide +kernel)

private def box18909_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram146_right.bind (run row18909Orientation.signs 26 0x21656594219492636453425363926152653254326391432121303210429621966395619464536152653263906593925390513210))).map Grid.toRows)
private def box18909_3_gram148_run0 : Option (Grid 12) := box18909_3_gram148_run0Rows.map Grid.ofRows
private theorem box18909_3_gram148_run0_eq : (box18909_3_gram146_right.bind (run row18909Orientation.signs 26 0x21656594219492636453425363926152653254326391432121303210429621966395619464536152653263906593925390513210)) = box18909_3_gram148_run0 := by decide +kernel

private theorem box18909_3_gram148_run : box18909_3_gram146_right.bind (run row18909Orientation.signs 26 0x21656594219492636453425363926152653254326391432121303210429621966395619464536152653263906593925390513210) = box18909_3_gram148_run0 :=
  box18909_3_gram148_run0_eq

def box18909_3_gram148 : Tree 12 := .close 26 0x21656594219492636453425363926152653254326391432121303210429621966395619464536152653263906593925390513210
private theorem box18909_3_gram148_checked : box18909_3_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram146_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram148_run (by decide +kernel)

def box18909_3_gram146 : Tree 12 := .split 3 0x639021535391 5 9 (70935269949845) box18909_3_gram147 box18909_3_gram148
private theorem box18909_3_gram146_checked : box18909_3_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram144_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram146_run box18909_3_gram146_left_eq box18909_3_gram146_right_eq box18909_3_gram147_checked box18909_3_gram148_checked

def box18909_3_gram144 : Tree 12 := .split 4 0x4351549143919051 3 9 (-87492275760244) box18909_3_gram145 box18909_3_gram146
private theorem box18909_3_gram144_checked : box18909_3_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram143_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram144_run box18909_3_gram144_left_eq box18909_3_gram144_right_eq box18909_3_gram145_checked box18909_3_gram146_checked

private def box18909_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram143_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_3_gram149_run0 : Option (Grid 12) := box18909_3_gram149_run0Rows.map Grid.ofRows
private theorem box18909_3_gram149_run0_eq : (box18909_3_gram143_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_3_gram149_run0 := by decide +kernel

private theorem box18909_3_gram149_run : box18909_3_gram143_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_3_gram149_run0 :=
  box18909_3_gram149_run0_eq

def box18909_3_gram149 : Tree 12 := .close 1 0x9531
private theorem box18909_3_gram149_checked : box18909_3_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram143_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram149_run (by decide +kernel)

def box18909_3_gram143 : Tree 12 := .split 0 0x0 1 9 (109659069957389) box18909_3_gram144 box18909_3_gram149
private theorem box18909_3_gram143_checked : box18909_3_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram142_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram143_run box18909_3_gram143_left_eq box18909_3_gram143_right_eq box18909_3_gram144_checked box18909_3_gram149_checked

private theorem box18909_3_gram150_run : box18909_3_gram142_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram142_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram142_right

private def box18909_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram142_right 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram150_left : Option (Grid 12) := box18909_3_gram150_leftRows.map Grid.ofRows
private theorem box18909_3_gram150_left_eq : splitChild? row18909Orientation.signs box18909_3_gram142_right 0 0 1 9 (109769308644660) false = box18909_3_gram150_left := by decide +kernel

private def box18909_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram142_right 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram150_right : Option (Grid 12) := box18909_3_gram150_rightRows.map Grid.ofRows
private theorem box18909_3_gram150_right_eq : splitChild? row18909Orientation.signs box18909_3_gram142_right 0 0 1 9 (109769308644660) true = box18909_3_gram150_right := by decide +kernel

private def box18909_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram150_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195549143919051))).map Grid.toRows)
private def box18909_3_gram151_run0 : Option (Grid 12) := box18909_3_gram151_run0Rows.map Grid.ofRows
private theorem box18909_3_gram151_run0_eq : (box18909_3_gram150_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195549143919051)) = box18909_3_gram151_run0 := by decide +kernel

private theorem box18909_3_gram151_run : box18909_3_gram150_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195549143919051) = box18909_3_gram151_run0 :=
  box18909_3_gram151_run0_eq

private def box18909_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram151_run0 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram151_left : Option (Grid 12) := box18909_3_gram151_leftRows.map Grid.ofRows
private theorem box18909_3_gram151_left_eq : splitChild? row18909Orientation.signs box18909_3_gram151_run0 0 0 3 9 (-87492275760244) false = box18909_3_gram151_left := by decide +kernel

private def box18909_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram151_run0 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram151_right : Option (Grid 12) := box18909_3_gram151_rightRows.map Grid.ofRows
private theorem box18909_3_gram151_right_eq : splitChild? row18909Orientation.signs box18909_3_gram151_run0 0 0 3 9 (-87492275760244) true = box18909_3_gram151_right := by decide +kernel

private def box18909_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram151_left.bind (run row18909Orientation.signs 32 0xa395a195619464532153605265326391a9715021639021303210a195619421536052a971502121303210a19564532153a97121303210a19521536532a971a195a971a195a9715341543163907290a3976397a097a195709392534391a9719031))).map Grid.toRows)
private def box18909_3_gram152_run0 : Option (Grid 12) := box18909_3_gram152_run0Rows.map Grid.ofRows
private theorem box18909_3_gram152_run0_eq : (box18909_3_gram151_left.bind (run row18909Orientation.signs 32 0xa395a195619464532153605265326391a9715021639021303210a195619421536052a971502121303210a19564532153a97121303210a19521536532a971a195a971a195a9715341543163907290a3976397a097a195709392534391a9719031)) = box18909_3_gram152_run0 := by decide +kernel

private def box18909_3_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram152_run0.bind (run row18909Orientation.signs 16 0xa395a195619464532153605265326391a9715021639021303210a19561942153))).map Grid.toRows)
private def box18909_3_gram152_run32 : Option (Grid 12) := box18909_3_gram152_run32Rows.map Grid.ofRows
private theorem box18909_3_gram152_run32_eq : (box18909_3_gram152_run0.bind (run row18909Orientation.signs 16 0xa395a195619464532153605265326391a9715021639021303210a19561942153)) = box18909_3_gram152_run32 := by decide +kernel

private theorem box18909_3_gram152_run : box18909_3_gram151_left.bind (run row18909Orientation.signs 48 0xa395a195619464532153605265326391a9715021639021303210a195619421536052a971502121303210a19564532153a97121303210a19521536532a971a195a971a195a9715341543163907290a3976397a097a195709392534391a9719031) = box18909_3_gram152_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0xa395a195619464532153605265326391a9715021639021303210a195619421536052a971502121303210a19564532153a97121303210a19521536532a971a195a971a195a9715341543163907290a3976397a097a195709392534391a9719031 box18909_3_gram152_run0_eq (box18909_3_gram152_run32_eq)

private def box18909_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram152_run32 0 0 5 9 (108882037343255) false).map Grid.toRows)
private def box18909_3_gram152_left : Option (Grid 12) := box18909_3_gram152_leftRows.map Grid.ofRows
private theorem box18909_3_gram152_left_eq : splitChild? row18909Orientation.signs box18909_3_gram152_run32 0 0 5 9 (108882037343255) false = box18909_3_gram152_left := by decide +kernel

private def box18909_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram152_run32 0 0 5 9 (108882037343255) true).map Grid.toRows)
private def box18909_3_gram152_right : Option (Grid 12) := box18909_3_gram152_rightRows.map Grid.ofRows
private theorem box18909_3_gram152_right_eq : splitChild? row18909Orientation.signs box18909_3_gram152_run32 0 0 5 9 (108882037343255) true = box18909_3_gram152_right := by decide +kernel

private def box18909_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram152_left.bind (run row18909Orientation.signs 18 0x605265916031632150212130321021966395619561946453925361526532639054919051))).map Grid.toRows)
private def box18909_3_gram153_run0 : Option (Grid 12) := box18909_3_gram153_run0Rows.map Grid.ofRows
private theorem box18909_3_gram153_run0_eq : (box18909_3_gram152_left.bind (run row18909Orientation.signs 18 0x605265916031632150212130321021966395619561946453925361526532639054919051)) = box18909_3_gram153_run0 := by decide +kernel

private theorem box18909_3_gram153_run : box18909_3_gram152_left.bind (run row18909Orientation.signs 18 0x605265916031632150212130321021966395619561946453925361526532639054919051) = box18909_3_gram153_run0 :=
  box18909_3_gram153_run0_eq

def box18909_3_gram153 : Tree 12 := .close 18 0x605265916031632150212130321021966395619561946453925361526532639054919051
private theorem box18909_3_gram153_checked : box18909_3_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram152_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram153_run (by decide +kernel)

private def box18909_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram152_right.bind (run row18909Orientation.signs 32 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194a9736453a3526152a052653275a1a4916391a271a031639072a5a195a97561947593a2937293645392536052653275a154916391a97190515021639021303210))).map Grid.toRows)
private def box18909_3_gram154_run0 : Option (Grid 12) := box18909_3_gram154_run0Rows.map Grid.ofRows
private theorem box18909_3_gram154_run0_eq : (box18909_3_gram152_right.bind (run row18909Orientation.signs 32 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194a9736453a3526152a052653275a1a4916391a271a031639072a5a195a97561947593a2937293645392536052653275a154916391a97190515021639021303210)) = box18909_3_gram154_run0 := by decide +kernel

private def box18909_3_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram154_run0.bind (run row18909Orientation.signs 26 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194))).map Grid.toRows)
private def box18909_3_gram154_run32 : Option (Grid 12) := box18909_3_gram154_run32Rows.map Grid.ofRows
private theorem box18909_3_gram154_run32_eq : (box18909_3_gram154_run0.bind (run row18909Orientation.signs 26 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194)) = box18909_3_gram154_run32 := by decide +kernel

private theorem box18909_3_gram154_run : box18909_3_gram152_right.bind (run row18909Orientation.signs 58 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194a9736453a3526152a052653275a1a4916391a271a031639072a5a195a97561947593a2937293645392536052653275a154916391a97190515021639021303210) = box18909_3_gram154_run32 :=
  run_from_eq row18909Orientation.signs 32 26 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194a9736453a3526152a052653275a1a4916391a271a031639072a5a195a97561947593a2937293645392536052653275a154916391a97190515021639021303210 box18909_3_gram154_run0_eq (box18909_3_gram154_run32_eq)

def box18909_3_gram154 : Tree 12 := .close 58 0xa261a62121706120a61072a5619475937093605275a164a170a160a1a691a2719051a0315031a480a840539772a5a495a1956194a9736453a3526152a052653275a1a4916391a271a031639072a5a195a97561947593a2937293645392536052653275a154916391a97190515021639021303210
private theorem box18909_3_gram154_checked : box18909_3_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram154_run (by decide +kernel)

def box18909_3_gram152 : Tree 12 := .split 48 0xa395a195619464532153605265326391a9715021639021303210a195619421536052a971502121303210a19564532153a97121303210a19521536532a971a195a971a195a9715341543163907290a3976397a097a195709392534391a9719031 5 9 (108882037343255) box18909_3_gram153 box18909_3_gram154
private theorem box18909_3_gram152_checked : box18909_3_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram151_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram152_run box18909_3_gram152_left_eq box18909_3_gram152_right_eq box18909_3_gram153_checked box18909_3_gram154_checked

private def box18909_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram151_right.bind (run row18909Orientation.signs 26 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1956593a9716390))).map Grid.toRows)
private def box18909_3_gram155_run0 : Option (Grid 12) := box18909_3_gram155_run0Rows.map Grid.ofRows
private theorem box18909_3_gram155_run0_eq : (box18909_3_gram151_right.bind (run row18909Orientation.signs 26 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1956593a9716390)) = box18909_3_gram155_run0 := by decide +kernel

private theorem box18909_3_gram155_run : box18909_3_gram151_right.bind (run row18909Orientation.signs 26 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1956593a9716390) = box18909_3_gram155_run0 :=
  box18909_3_gram155_run0_eq

private def box18909_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram155_run0 0 0 5 9 (108882037343255) false).map Grid.toRows)
private def box18909_3_gram155_left : Option (Grid 12) := box18909_3_gram155_leftRows.map Grid.ofRows
private theorem box18909_3_gram155_left_eq : splitChild? row18909Orientation.signs box18909_3_gram155_run0 0 0 5 9 (108882037343255) false = box18909_3_gram155_left := by decide +kernel

private def box18909_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram155_run0 0 0 5 9 (108882037343255) true).map Grid.toRows)
private def box18909_3_gram155_right : Option (Grid 12) := box18909_3_gram155_rightRows.map Grid.ofRows
private theorem box18909_3_gram155_right_eq : splitChild? row18909Orientation.signs box18909_3_gram155_run0 0 0 5 9 (108882037343255) true = box18909_3_gram155_right := by decide +kernel

private def box18909_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram155_left.bind (run row18909Orientation.signs 18 0x916561946453653263916395619464536152653263916194645365324351639054919051))).map Grid.toRows)
private def box18909_3_gram156_run0 : Option (Grid 12) := box18909_3_gram156_run0Rows.map Grid.ofRows
private theorem box18909_3_gram156_run0_eq : (box18909_3_gram155_left.bind (run row18909Orientation.signs 18 0x916561946453653263916395619464536152653263916194645365324351639054919051)) = box18909_3_gram156_run0 := by decide +kernel

private theorem box18909_3_gram156_run : box18909_3_gram155_left.bind (run row18909Orientation.signs 18 0x916561946453653263916395619464536152653263916194645365324351639054919051) = box18909_3_gram156_run0 :=
  box18909_3_gram156_run0_eq

def box18909_3_gram156 : Tree 12 := .close 18 0x916561946453653263916395619464536152653263916194645365324351639054919051
private theorem box18909_3_gram156_checked : box18909_3_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram155_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram156_run (by decide +kernel)

private def box18909_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram155_right.bind (run row18909Orientation.signs 32 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1a97190515031639021303210539763954395a1952153605275a1a97190515031213032105397a195215375a1a9715397a19575a1a971a195a975759375a15491))).map Grid.toRows)
private def box18909_3_gram157_run0 : Option (Grid 12) := box18909_3_gram157_run0Rows.map Grid.ofRows
private theorem box18909_3_gram157_run0_eq : (box18909_3_gram155_right.bind (run row18909Orientation.signs 32 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1a97190515031639021303210539763954395a1952153605275a1a97190515031213032105397a195215375a1a9715397a19575a1a971a195a975759375a15491)) = box18909_3_gram157_run0 := by decide +kernel

private def box18909_3_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram157_run0.bind (run row18909Orientation.signs 32 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1))).map Grid.toRows)
private def box18909_3_gram157_run32 : Option (Grid 12) := box18909_3_gram157_run32Rows.map Grid.ofRows
private theorem box18909_3_gram157_run32_eq : (box18909_3_gram157_run0.bind (run row18909Orientation.signs 32 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1)) = box18909_3_gram157_run32 := by decide +kernel

private def box18909_3_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram157_run32.bind (run row18909Orientation.signs 18 0x219661959165216561946593926392535362615265326431632143212130321042962196))).map Grid.toRows)
private def box18909_3_gram157_run64 : Option (Grid 12) := box18909_3_gram157_run64Rows.map Grid.ofRows
private theorem box18909_3_gram157_run64_eq : (box18909_3_gram157_run32.bind (run row18909Orientation.signs 18 0x219661959165216561946593926392535362615265326431632143212130321042962196)) = box18909_3_gram157_run64 := by decide +kernel

private theorem box18909_3_gram157_run : box18909_3_gram155_right.bind (run row18909Orientation.signs 82 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1a97190515031639021303210539763954395a1952153605275a1a97190515031213032105397a195215375a1a9715397a19575a1a971a195a975759375a15491) = box18909_3_gram157_run64 :=
  run_from_eq row18909Orientation.signs 32 50 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1a97190515031639021303210539763954395a1952153605275a1a97190515031213032105397a195215375a1a9715397a19575a1a971a195a975759375a15491 box18909_3_gram157_run0_eq (run_from_eq row18909Orientation.signs 32 18 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1 box18909_3_gram157_run32_eq (box18909_3_gram157_run64_eq))

def box18909_3_gram157 : Tree 12 := .close 82 0x2196619591652165619465939263925353626152653264316321432121303210429621966395619492536152653263916451639021303210539761946453215361526052653275a16391905150316390213032105397a1956194645321536052653275a1a97190515031639021303210539763954395a1952153605275a1a97190515031213032105397a195215375a1a9715397a19575a1a971a195a975759375a15491
private theorem box18909_3_gram157_checked : box18909_3_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram155_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram157_run (by decide +kernel)

def box18909_3_gram155 : Tree 12 := .split 26 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1956593a9716390 5 9 (108882037343255) box18909_3_gram156 box18909_3_gram157
private theorem box18909_3_gram155_checked : box18909_3_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram151_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram155_run box18909_3_gram155_left_eq box18909_3_gram155_right_eq box18909_3_gram156_checked box18909_3_gram157_checked

def box18909_3_gram151 : Tree 12 := .split 8 0xa195a971a195a971a195549143919051 3 9 (-87492275760244) box18909_3_gram152 box18909_3_gram155
private theorem box18909_3_gram151_checked : box18909_3_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram151_run box18909_3_gram151_left_eq box18909_3_gram151_right_eq box18909_3_gram152_checked box18909_3_gram155_checked

private def box18909_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram150_right.bind (run row18909Orientation.signs 32 0x60535362506260526532659163916051534150316390619460949174645361526052653274915491639153415031403163902130321061949174645321536052653274915491639143919351435190515341903150316390321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031))).map Grid.toRows)
private def box18909_3_gram158_run0 : Option (Grid 12) := box18909_3_gram158_run0Rows.map Grid.ofRows
private theorem box18909_3_gram158_run0_eq : (box18909_3_gram150_right.bind (run row18909Orientation.signs 32 0x60535362506260526532659163916051534150316390619460949174645361526052653274915491639153415031403163902130321061949174645321536052653274915491639143919351435190515341903150316390321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031)) = box18909_3_gram158_run0 := by decide +kernel

private def box18909_3_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram158_run0.bind (run row18909Orientation.signs 32 0x605353625062605265326591639160515341503163906194609491746453615260526532749154916391534150314031639021303210619491746453215360526532749154916391439193514351))).map Grid.toRows)
private def box18909_3_gram158_run32 : Option (Grid 12) := box18909_3_gram158_run32Rows.map Grid.ofRows
private theorem box18909_3_gram158_run32_eq : (box18909_3_gram158_run0.bind (run row18909Orientation.signs 32 0x605353625062605265326591639160515341503163906194609491746453615260526532749154916391534150314031639021303210619491746453215360526532749154916391439193514351)) = box18909_3_gram158_run32 := by decide +kernel

private def box18909_3_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram158_run32.bind (run row18909Orientation.signs 7 0x6053536250626052653265916391))).map Grid.toRows)
private def box18909_3_gram158_run64 : Option (Grid 12) := box18909_3_gram158_run64Rows.map Grid.ofRows
private theorem box18909_3_gram158_run64_eq : (box18909_3_gram158_run32.bind (run row18909Orientation.signs 7 0x6053536250626052653265916391)) = box18909_3_gram158_run64 := by decide +kernel

private theorem box18909_3_gram158_run : box18909_3_gram150_right.bind (run row18909Orientation.signs 71 0x60535362506260526532659163916051534150316390619460949174645361526052653274915491639153415031403163902130321061949174645321536052653274915491639143919351435190515341903150316390321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031) = box18909_3_gram158_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x60535362506260526532659163916051534150316390619460949174645361526052653274915491639153415031403163902130321061949174645321536052653274915491639143919351435190515341903150316390321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031 box18909_3_gram158_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x605353625062605265326591639160515341503163906194609491746453615260526532749154916391534150314031639021303210619491746453215360526532749154916391439193514351 box18909_3_gram158_run32_eq (box18909_3_gram158_run64_eq))

def box18909_3_gram158 : Tree 12 := .close 71 0x60535362506260526532659163916051534150316390619460949174645361526052653274915491639153415031403163902130321061949174645321536052653274915491639143919351435190515341903150316390321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031
private theorem box18909_3_gram158_checked : box18909_3_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram150_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram158_run (by decide +kernel)

def box18909_3_gram150 : Tree 12 := .split 0 0x0 1 9 (109769308644660) box18909_3_gram151 box18909_3_gram158
private theorem box18909_3_gram150_checked : box18909_3_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram142_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram150_run box18909_3_gram150_left_eq box18909_3_gram150_right_eq box18909_3_gram151_checked box18909_3_gram158_checked

def box18909_3_gram142 : Tree 12 := .split 8 0x91747491917474919174749163979174 5 9 (89908653646550) box18909_3_gram143 box18909_3_gram150
theorem box18909_3_gram142_checked : box18909_3_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram141_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram142_run box18909_3_gram142_left_eq box18909_3_gram142_right_eq box18909_3_gram143_checked box18909_3_gram150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
