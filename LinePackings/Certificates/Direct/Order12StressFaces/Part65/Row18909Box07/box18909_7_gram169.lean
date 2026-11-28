module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram149_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195))).map Grid.toRows)
private def box18909_7_gram169_run0 : Option (Grid 12) := box18909_7_gram169_run0Rows.map Grid.ofRows
private theorem box18909_7_gram169_run0_eq : (box18909_7_gram149_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195)) = box18909_7_gram169_run0 := by decide +kernel

private theorem box18909_7_gram169_run : box18909_7_gram149_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195) = box18909_7_gram169_run0 :=
  box18909_7_gram169_run0_eq

private def box18909_7_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram169_run0 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram169_left : Option (Grid 12) := box18909_7_gram169_leftRows.map Grid.ofRows
private theorem box18909_7_gram169_left_eq : splitChild? row18909Orientation.signs box18909_7_gram169_run0 0 0 1 9 (51736125059987) false = box18909_7_gram169_left := by decide +kernel

private def box18909_7_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram169_run0 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram169_right : Option (Grid 12) := box18909_7_gram169_rightRows.map Grid.ofRows
private theorem box18909_7_gram169_right_eq : splitChild? row18909Orientation.signs box18909_7_gram169_run0 0 0 1 9 (51736125059987) true = box18909_7_gram169_right := by decide +kernel

private def box18909_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram169_left.bind (run row18909Orientation.signs 24 0xa93193a7a39793a1a391a95193a7a39791a5a195a391a971a95191a5a195a971a95191a5a195a971a951a195a971a951))).map Grid.toRows)
private def box18909_7_gram170_run0 : Option (Grid 12) := box18909_7_gram170_run0Rows.map Grid.ofRows
private theorem box18909_7_gram170_run0_eq : (box18909_7_gram169_left.bind (run row18909Orientation.signs 24 0xa93193a7a39793a1a391a95193a7a39791a5a195a391a971a95191a5a195a971a95191a5a195a971a951a195a971a951)) = box18909_7_gram170_run0 := by decide +kernel

private theorem box18909_7_gram170_run : box18909_7_gram169_left.bind (run row18909Orientation.signs 24 0xa93193a7a39793a1a391a95193a7a39791a5a195a391a971a95191a5a195a971a95191a5a195a971a951a195a971a951) = box18909_7_gram170_run0 :=
  box18909_7_gram170_run0_eq

def box18909_7_gram170 : Tree 12 := .close 24 0xa93193a7a39793a1a391a95193a7a39791a5a195a391a971a95191a5a195a971a95191a5a195a971a951a195a971a951
private theorem box18909_7_gram170_checked : box18909_7_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram169_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram170_run (by decide +kernel)

private def box18909_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram169_right.bind (run row18909Orientation.signs 12 0xa951a195a971a951a195a971a951a451a1955491a9719051))).map Grid.toRows)
private def box18909_7_gram171_run0 : Option (Grid 12) := box18909_7_gram171_run0Rows.map Grid.ofRows
private theorem box18909_7_gram171_run0_eq : (box18909_7_gram169_right.bind (run row18909Orientation.signs 12 0xa951a195a971a951a195a971a951a451a1955491a9719051)) = box18909_7_gram171_run0 := by decide +kernel

private theorem box18909_7_gram171_run : box18909_7_gram169_right.bind (run row18909Orientation.signs 12 0xa951a195a971a951a195a971a951a451a1955491a9719051) = box18909_7_gram171_run0 :=
  box18909_7_gram171_run0_eq

private def box18909_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram171_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18909_7_gram171_left : Option (Grid 12) := box18909_7_gram171_leftRows.map Grid.ofRows
private theorem box18909_7_gram171_left_eq : splitChild? row18909Orientation.signs box18909_7_gram171_run0 0 0 3 9 (-90745389818229) false = box18909_7_gram171_left := by decide +kernel

private def box18909_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram171_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18909_7_gram171_right : Option (Grid 12) := box18909_7_gram171_rightRows.map Grid.ofRows
private theorem box18909_7_gram171_right_eq : splitChild? row18909Orientation.signs box18909_7_gram171_run0 0 0 3 9 (-90745389818229) true = box18909_7_gram171_right := by decide +kernel

private def box18909_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram171_left.bind (run row18909Orientation.signs 23 0x72a572939253215363902130321021536052a2917291725190515031a3976397539775936593925375a14391a971))).map Grid.toRows)
private def box18909_7_gram172_run0 : Option (Grid 12) := box18909_7_gram172_run0Rows.map Grid.ofRows
private theorem box18909_7_gram172_run0_eq : (box18909_7_gram171_left.bind (run row18909Orientation.signs 23 0x72a572939253215363902130321021536052a2917291725190515031a3976397539775936593925375a14391a971)) = box18909_7_gram172_run0 := by decide +kernel

private theorem box18909_7_gram172_run : box18909_7_gram171_left.bind (run row18909Orientation.signs 23 0x72a572939253215363902130321021536052a2917291725190515031a3976397539775936593925375a14391a971) = box18909_7_gram172_run0 :=
  box18909_7_gram172_run0_eq

private def box18909_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram172_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram172_left : Option (Grid 12) := box18909_7_gram172_leftRows.map Grid.ofRows
private theorem box18909_7_gram172_left_eq : splitChild? row18909Orientation.signs box18909_7_gram172_run0 0 0 5 9 (112186069131177) false = box18909_7_gram172_left := by decide +kernel

private def box18909_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram172_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram172_right : Option (Grid 12) := box18909_7_gram172_rightRows.map Grid.ofRows
private theorem box18909_7_gram172_right_eq : splitChild? row18909Orientation.signs box18909_7_gram172_run0 0 0 5 9 (112186069131177) true = box18909_7_gram172_right := by decide +kernel

private def box18909_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram172_left.bind (run row18909Orientation.signs 32 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1a691a491a971a271a951425190514051a0315031639021303210539772a5a495a3956395a195619575937293925321536152a05265325491a271905121303210))).map Grid.toRows)
private def box18909_7_gram173_run0 : Option (Grid 12) := box18909_7_gram173_run0Rows.map Grid.ofRows
private theorem box18909_7_gram173_run0_eq : (box18909_7_gram172_left.bind (run row18909Orientation.signs 32 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1a691a491a971a271a951425190514051a0315031639021303210539772a5a495a3956395a195619575937293925321536152a05265325491a271905121303210)) = box18909_7_gram173_run0 := by decide +kernel

private def box18909_7_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram173_run0.bind (run row18909Orientation.signs 32 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1))).map Grid.toRows)
private def box18909_7_gram173_run32 : Option (Grid 12) := box18909_7_gram173_run32Rows.map Grid.ofRows
private theorem box18909_7_gram173_run32_eq : (box18909_7_gram173_run0.bind (run row18909Orientation.signs 32 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1)) = box18909_7_gram173_run32 := by decide +kernel

private def box18909_7_gram173_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram173_run32.bind (run row18909Orientation.signs 32 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5))).map Grid.toRows)
private def box18909_7_gram173_run64 : Option (Grid 12) := box18909_7_gram173_run64Rows.map Grid.ofRows
private theorem box18909_7_gram173_run64_eq : (box18909_7_gram173_run32.bind (run row18909Orientation.signs 32 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5)) = box18909_7_gram173_run64 := by decide +kernel

private def box18909_7_gram173_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram173_run64.bind (run row18909Orientation.signs 16 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120))).map Grid.toRows)
private def box18909_7_gram173_run96 : Option (Grid 12) := box18909_7_gram173_run96Rows.map Grid.ofRows
private theorem box18909_7_gram173_run96_eq : (box18909_7_gram173_run64.bind (run row18909Orientation.signs 16 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120)) = box18909_7_gram173_run96 := by decide +kernel

private theorem box18909_7_gram173_run : box18909_7_gram172_left.bind (run row18909Orientation.signs 112 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1a691a491a971a271a951425190514051a0315031639021303210539772a5a495a3956395a195619575937293925321536152a05265325491a271905121303210) = box18909_7_gram173_run96 :=
  run_from_eq row18909Orientation.signs 32 80 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1a691a491a971a271a951425190514051a0315031639021303210539772a5a495a3956395a195619575937293925321536152a05265325491a271905121303210 box18909_7_gram173_run0_eq (run_from_eq row18909Orientation.signs 32 48 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1 box18909_7_gram173_run32_eq (run_from_eq row18909Orientation.signs 32 16 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5 box18909_7_gram173_run64_eq (box18909_7_gram173_run96_eq)))

def box18909_7_gram173 : Tree 12 := .close 112 0x90739063639293726052653263a172a170a1a2619261a0615031a62121306120a610a2103210a3975397219692a56395a19561946152a0526052653275a16391a9719261a95164516051a03150316390a24021303210a39753974296219692a5a195619461526052653275a164a160a1a691a491a971a271a9519051a031503164a0639021303210a39753976395a1956194645321536152a0526052653275a1a691a491a971a271a951425190514051a0315031639021303210539772a5a495a3956395a195619575937293925321536152a05265325491a271905121303210
private theorem box18909_7_gram173_checked : box18909_7_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram173_run (by decide +kernel)

private def box18909_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram172_right.bind (run row18909Orientation.signs 5 0x312032a5a397a271a951))).map Grid.toRows)
private def box18909_7_gram174_run0 : Option (Grid 12) := box18909_7_gram174_run0Rows.map Grid.ofRows
private theorem box18909_7_gram174_run0_eq : (box18909_7_gram172_right.bind (run row18909Orientation.signs 5 0x312032a5a397a271a951)) = box18909_7_gram174_run0 := by decide +kernel

private theorem box18909_7_gram174_run : box18909_7_gram172_right.bind (run row18909Orientation.signs 5 0x312032a5a397a271a951) = box18909_7_gram174_run0 :=
  box18909_7_gram174_run0_eq

def box18909_7_gram174 : Tree 12 := .close 5 0x312032a5a397a271a951
private theorem box18909_7_gram174_checked : box18909_7_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram174_run (by decide +kernel)

def box18909_7_gram172 : Tree 12 := .split 23 0x72a572939253215363902130321021536052a2917291725190515031a3976397539775936593925375a14391a971 5 9 (112186069131177) box18909_7_gram173 box18909_7_gram174
private theorem box18909_7_gram172_checked : box18909_7_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram171_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram172_run box18909_7_gram172_left_eq box18909_7_gram172_right_eq box18909_7_gram173_checked box18909_7_gram174_checked

private def box18909_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram171_right.bind (run row18909Orientation.signs 15 0xa971a19575a1a971a951a195615265327491a97163906593719390316390))).map Grid.toRows)
private def box18909_7_gram175_run0 : Option (Grid 12) := box18909_7_gram175_run0Rows.map Grid.ofRows
private theorem box18909_7_gram175_run0_eq : (box18909_7_gram171_right.bind (run row18909Orientation.signs 15 0xa971a19575a1a971a951a195615265327491a97163906593719390316390)) = box18909_7_gram175_run0 := by decide +kernel

private theorem box18909_7_gram175_run : box18909_7_gram171_right.bind (run row18909Orientation.signs 15 0xa971a19575a1a971a951a195615265327491a97163906593719390316390) = box18909_7_gram175_run0 :=
  box18909_7_gram175_run0_eq

private def box18909_7_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram175_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram175_left : Option (Grid 12) := box18909_7_gram175_leftRows.map Grid.ofRows
private theorem box18909_7_gram175_left_eq : splitChild? row18909Orientation.signs box18909_7_gram175_run0 0 0 5 9 (112186069131177) false = box18909_7_gram175_left := by decide +kernel

private def box18909_7_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram175_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram175_right : Option (Grid 12) := box18909_7_gram175_rightRows.map Grid.ofRows
private theorem box18909_7_gram175_right_eq : splitChild? row18909Orientation.signs box18909_7_gram175_run0 0 0 5 9 (112186069131177) true = box18909_7_gram175_right := by decide +kernel

private def box18909_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram175_left.bind (run row18909Orientation.signs 31 0x213032105397639543956194647575932153653275a1769132105397a195215376a175a1a69161526532a971a951a2516390a4956395a195619554919051))).map Grid.toRows)
private def box18909_7_gram176_run0 : Option (Grid 12) := box18909_7_gram176_run0Rows.map Grid.ofRows
private theorem box18909_7_gram176_run0_eq : (box18909_7_gram175_left.bind (run row18909Orientation.signs 31 0x213032105397639543956194647575932153653275a1769132105397a195215376a175a1a69161526532a971a951a2516390a4956395a195619554919051)) = box18909_7_gram176_run0 := by decide +kernel

private theorem box18909_7_gram176_run : box18909_7_gram175_left.bind (run row18909Orientation.signs 31 0x213032105397639543956194647575932153653275a1769132105397a195215376a175a1a69161526532a971a951a2516390a4956395a195619554919051) = box18909_7_gram176_run0 :=
  box18909_7_gram176_run0_eq

private def box18909_7_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram176_run0 0 0 1 9 (67030886853590) false).map Grid.toRows)
private def box18909_7_gram176_left : Option (Grid 12) := box18909_7_gram176_leftRows.map Grid.ofRows
private theorem box18909_7_gram176_left_eq : splitChild? row18909Orientation.signs box18909_7_gram176_run0 0 0 1 9 (67030886853590) false = box18909_7_gram176_left := by decide +kernel

private def box18909_7_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram176_run0 0 0 1 9 (67030886853590) true).map Grid.toRows)
private def box18909_7_gram176_right : Option (Grid 12) := box18909_7_gram176_rightRows.map Grid.ofRows
private theorem box18909_7_gram176_right_eq : splitChild? row18909Orientation.signs box18909_7_gram176_run0 0 0 1 9 (67030886853590) true = box18909_7_gram176_right := by decide +kernel

private def box18909_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram176_left.bind (run row18909Orientation.signs 28 0x94329341924132419231423143212130321093a74296219692a561946152653264a1a691a491a39153914391a291a971a951925121303210))).map Grid.toRows)
private def box18909_7_gram177_run0 : Option (Grid 12) := box18909_7_gram177_run0Rows.map Grid.ofRows
private theorem box18909_7_gram177_run0_eq : (box18909_7_gram176_left.bind (run row18909Orientation.signs 28 0x94329341924132419231423143212130321093a74296219692a561946152653264a1a691a491a39153914391a291a971a951925121303210)) = box18909_7_gram177_run0 := by decide +kernel

private theorem box18909_7_gram177_run : box18909_7_gram176_left.bind (run row18909Orientation.signs 28 0x94329341924132419231423143212130321093a74296219692a561946152653264a1a691a491a39153914391a291a971a951925121303210) = box18909_7_gram177_run0 :=
  box18909_7_gram177_run0_eq

def box18909_7_gram177 : Tree 12 := .close 28 0x94329341924132419231423143212130321093a74296219692a561946152653264a1a691a491a39153914391a291a971a951925121303210
private theorem box18909_7_gram177_checked : box18909_7_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram177_run (by decide +kernel)

private def box18909_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram176_right.bind (run row18909Orientation.signs 26 0x3120219692a56194615265326391a291a9716471a951639021303210219692a5a195619471936453615265327491549143919031))).map Grid.toRows)
private def box18909_7_gram178_run0 : Option (Grid 12) := box18909_7_gram178_run0Rows.map Grid.ofRows
private theorem box18909_7_gram178_run0_eq : (box18909_7_gram176_right.bind (run row18909Orientation.signs 26 0x3120219692a56194615265326391a291a9716471a951639021303210219692a5a195619471936453615265327491549143919031)) = box18909_7_gram178_run0 := by decide +kernel

private theorem box18909_7_gram178_run : box18909_7_gram176_right.bind (run row18909Orientation.signs 26 0x3120219692a56194615265326391a291a9716471a951639021303210219692a5a195619471936453615265327491549143919031) = box18909_7_gram178_run0 :=
  box18909_7_gram178_run0_eq

def box18909_7_gram178 : Tree 12 := .close 26 0x3120219692a56194615265326391a291a9716471a951639021303210219692a5a195619471936453615265327491549143919031
private theorem box18909_7_gram178_checked : box18909_7_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram178_run (by decide +kernel)

def box18909_7_gram176 : Tree 12 := .split 31 0x213032105397639543956194647575932153653275a1769132105397a195215376a175a1a69161526532a971a951a2516390a4956395a195619554919051 1 9 (67030886853590) box18909_7_gram177 box18909_7_gram178
private theorem box18909_7_gram176_checked : box18909_7_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram175_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram176_run box18909_7_gram176_left_eq box18909_7_gram176_right_eq box18909_7_gram177_checked box18909_7_gram178_checked

private def box18909_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram175_right.bind (run row18909Orientation.signs 32 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395a195619421936152a052653275a164a190a160a1a691a491a291a971a951a451a0316390a397539792a5a4956395a19561957593a0525491a291a95192519051))).map Grid.toRows)
private def box18909_7_gram179_run0 : Option (Grid 12) := box18909_7_gram179_run0Rows.map Grid.ofRows
private theorem box18909_7_gram179_run0_eq : (box18909_7_gram175_right.bind (run row18909Orientation.signs 32 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395a195619421936152a052653275a164a190a160a1a691a491a291a971a951a451a0316390a397539792a5a4956395a19561957593a0525491a291a95192519051)) = box18909_7_gram179_run0 := by decide +kernel

private def box18909_7_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram179_run0.bind (run row18909Orientation.signs 32 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395))).map Grid.toRows)
private def box18909_7_gram179_run32 : Option (Grid 12) := box18909_7_gram179_run32Rows.map Grid.ofRows
private theorem box18909_7_gram179_run32_eq : (box18909_7_gram179_run0.bind (run row18909Orientation.signs 32 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395)) = box18909_7_gram179_run32 := by decide +kernel

private def box18909_7_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram179_run32.bind (run row18909Orientation.signs 13 0x31203296219692a591a56194926363926152653264a163a19261))).map Grid.toRows)
private def box18909_7_gram179_run64 : Option (Grid 12) := box18909_7_gram179_run64Rows.map Grid.ofRows
private theorem box18909_7_gram179_run64_eq : (box18909_7_gram179_run32.bind (run row18909Orientation.signs 13 0x31203296219692a591a56194926363926152653264a163a19261)) = box18909_7_gram179_run64 := by decide +kernel

private theorem box18909_7_gram179_run : box18909_7_gram175_right.bind (run row18909Orientation.signs 77 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395a195619421936152a052653275a164a190a160a1a691a491a291a971a951a451a0316390a397539792a5a4956395a19561957593a0525491a291a95192519051) = box18909_7_gram179_run64 :=
  run_from_eq row18909Orientation.signs 32 45 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395a195619421936152a052653275a164a190a160a1a691a491a291a971a951a451a0316390a397539792a5a4956395a19561957593a0525491a291a95192519051 box18909_7_gram179_run0_eq (run_from_eq row18909Orientation.signs 32 13 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395 box18909_7_gram179_run32_eq (box18909_7_gram179_run64_eq))

def box18909_7_gram179 : Tree 12 := .close 77 0x31203296219692a591a56194926363926152653264a163a19261a951a931a621639021306120a2103210a397219692a591a5a195619461526052653264a190a160a1a691a491a951a931a0315031639021303210a39753976395a195619421936152a052653275a164a190a160a1a691a491a291a971a951a451a0316390a397539792a5a4956395a19561957593a0525491a291a95192519051
private theorem box18909_7_gram179_checked : box18909_7_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram175_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram179_run (by decide +kernel)

def box18909_7_gram175 : Tree 12 := .split 15 0xa971a19575a1a971a951a195615265327491a97163906593719390316390 5 9 (112186069131177) box18909_7_gram176 box18909_7_gram179
private theorem box18909_7_gram175_checked : box18909_7_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram171_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram175_run box18909_7_gram175_left_eq box18909_7_gram175_right_eq box18909_7_gram176_checked box18909_7_gram179_checked

def box18909_7_gram171 : Tree 12 := .split 12 0xa951a195a971a951a195a971a951a451a1955491a9719051 3 9 (-90745389818229) box18909_7_gram172 box18909_7_gram175
private theorem box18909_7_gram171_checked : box18909_7_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram171_run box18909_7_gram171_left_eq box18909_7_gram171_right_eq box18909_7_gram172_checked box18909_7_gram175_checked

def box18909_7_gram169 : Tree 12 := .split 5 0xa195a971a195a971a195 1 9 (51736125059987) box18909_7_gram170 box18909_7_gram171
theorem box18909_7_gram169_checked : box18909_7_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram169_run box18909_7_gram169_left_eq box18909_7_gram169_right_eq box18909_7_gram170_checked box18909_7_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
