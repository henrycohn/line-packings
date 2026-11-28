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
private theorem box18909_12_gram67_run : box18909_12_gram49_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram49_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram49_right

private def box18909_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram49_right 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram67_left : Option (Grid 12) := box18909_12_gram67_leftRows.map Grid.ofRows
private theorem box18909_12_gram67_left_eq : splitChild? row18909Orientation.signs box18909_12_gram49_right 0 0 1 9 (55829898340168) false = box18909_12_gram67_left := by decide +kernel

private def box18909_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram49_right 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram67_right : Option (Grid 12) := box18909_12_gram67_rightRows.map Grid.ofRows
private theorem box18909_12_gram67_right_eq : splitChild? row18909Orientation.signs box18909_12_gram49_right 0 0 1 9 (55829898340168) true = box18909_12_gram67_right := by decide +kernel

private def box18909_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram67_left.bind (run row18909Orientation.signs 3 0x425154919051))).map Grid.toRows)
private def box18909_12_gram68_run0 : Option (Grid 12) := box18909_12_gram68_run0Rows.map Grid.ofRows
private theorem box18909_12_gram68_run0_eq : (box18909_12_gram67_left.bind (run row18909Orientation.signs 3 0x425154919051)) = box18909_12_gram68_run0 := by decide +kernel

private theorem box18909_12_gram68_run : box18909_12_gram67_left.bind (run row18909Orientation.signs 3 0x425154919051) = box18909_12_gram68_run0 :=
  box18909_12_gram68_run0_eq

private def box18909_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram68_run0 0 0 3 9 (-82729904972449) false).map Grid.toRows)
private def box18909_12_gram68_left : Option (Grid 12) := box18909_12_gram68_leftRows.map Grid.ofRows
private theorem box18909_12_gram68_left_eq : splitChild? row18909Orientation.signs box18909_12_gram68_run0 0 0 3 9 (-82729904972449) false = box18909_12_gram68_left := by decide +kernel

private def box18909_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram68_run0 0 0 3 9 (-82729904972449) true).map Grid.toRows)
private def box18909_12_gram68_right : Option (Grid 12) := box18909_12_gram68_rightRows.map Grid.ofRows
private theorem box18909_12_gram68_right_eq : splitChild? row18909Orientation.signs box18909_12_gram68_run0 0 0 3 9 (-82729904972449) true = box18909_12_gram68_right := by decide +kernel

private def box18909_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram68_left.bind (run row18909Orientation.signs 8 0x63956152653265936390639771939031))).map Grid.toRows)
private def box18909_12_gram69_run0 : Option (Grid 12) := box18909_12_gram69_run0Rows.map Grid.ofRows
private theorem box18909_12_gram69_run0_eq : (box18909_12_gram68_left.bind (run row18909Orientation.signs 8 0x63956152653265936390639771939031)) = box18909_12_gram69_run0 := by decide +kernel

private theorem box18909_12_gram69_run : box18909_12_gram68_left.bind (run row18909Orientation.signs 8 0x63956152653265936390639771939031) = box18909_12_gram69_run0 :=
  box18909_12_gram69_run0_eq

private def box18909_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram69_run0 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram69_left : Option (Grid 12) := box18909_12_gram69_leftRows.map Grid.ofRows
private theorem box18909_12_gram69_left_eq : splitChild? row18909Orientation.signs box18909_12_gram69_run0 0 0 5 9 (50899934969851) false = box18909_12_gram69_left := by decide +kernel

private def box18909_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram69_run0 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram69_right : Option (Grid 12) := box18909_12_gram69_rightRows.map Grid.ofRows
private theorem box18909_12_gram69_right_eq : splitChild? row18909Orientation.signs box18909_12_gram69_run0 0 0 5 9 (50899934969851) true = box18909_12_gram69_right := by decide +kernel

private def box18909_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram69_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a97575937591))).map Grid.toRows)
private def box18909_12_gram70_run0 : Option (Grid 12) := box18909_12_gram70_run0Rows.map Grid.ofRows
private theorem box18909_12_gram70_run0_eq : (box18909_12_gram69_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a97575937591)) = box18909_12_gram70_run0 := by decide +kernel

private theorem box18909_12_gram70_run : box18909_12_gram69_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a97575937591) = box18909_12_gram70_run0 :=
  box18909_12_gram70_run0_eq

private def box18909_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram70_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram70_left : Option (Grid 12) := box18909_12_gram70_leftRows.map Grid.ofRows
private theorem box18909_12_gram70_left_eq : splitChild? row18909Orientation.signs box18909_12_gram70_run0 0 0 1 9 (41209029912313) false = box18909_12_gram70_left := by decide +kernel

private def box18909_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram70_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram70_right : Option (Grid 12) := box18909_12_gram70_rightRows.map Grid.ofRows
private theorem box18909_12_gram70_right_eq : splitChild? row18909Orientation.signs box18909_12_gram70_run0 0 0 1 9 (41209029912313) true = box18909_12_gram70_right := by decide +kernel

private def box18909_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram70_left.bind (run row18909Orientation.signs 32 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a1956195985321536532a97190518541502121303210a19521538143a971438021303210a1952153a97140515031502121303210a195619471932153549153914391a9719031))).map Grid.toRows)
private def box18909_12_gram71_run0 : Option (Grid 12) := box18909_12_gram71_run0Rows.map Grid.ofRows
private theorem box18909_12_gram71_run0_eq : (box18909_12_gram70_left.bind (run row18909Orientation.signs 32 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a1956195985321536532a97190518541502121303210a19521538143a971438021303210a1952153a97140515031502121303210a195619471932153549153914391a9719031)) = box18909_12_gram71_run0 := by decide +kernel

private def box18909_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram71_run0.bind (run row18909Orientation.signs 32 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a19561959853))).map Grid.toRows)
private def box18909_12_gram71_run32 : Option (Grid 12) := box18909_12_gram71_run32Rows.map Grid.ofRows
private theorem box18909_12_gram71_run32_eq : (box18909_12_gram71_run0.bind (run row18909Orientation.signs 32 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a19561959853)) = box18909_12_gram71_run32 := by decide +kernel

private def box18909_12_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram71_run32.bind (run row18909Orientation.signs 32 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a971))).map Grid.toRows)
private def box18909_12_gram71_run64 : Option (Grid 12) := box18909_12_gram71_run64Rows.map Grid.ofRows
private theorem box18909_12_gram71_run64_eq : (box18909_12_gram71_run32.bind (run row18909Orientation.signs 32 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a971)) = box18909_12_gram71_run64 := by decide +kernel

private def box18909_12_gram71_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram71_run64.bind (run row18909Orientation.signs 15 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653))).map Grid.toRows)
private def box18909_12_gram71_run96 : Option (Grid 12) := box18909_12_gram71_run96Rows.map Grid.ofRows
private theorem box18909_12_gram71_run96_eq : (box18909_12_gram71_run64.bind (run row18909Orientation.signs 15 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653)) = box18909_12_gram71_run96 := by decide +kernel

private theorem box18909_12_gram71_run : box18909_12_gram70_left.bind (run row18909Orientation.signs 111 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a1956195985321536532a97190518541502121303210a19521538143a971438021303210a1952153a97140515031502121303210a195619471932153549153914391a9719031) = box18909_12_gram71_run96 :=
  run_from_eq row18909Orientation.signs 32 79 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a1956195985321536532a97190518541502121303210a19521538143a971438021303210a1952153a97140515031502121303210a195619471932153549153914391a9719031 box18909_12_gram71_run0_eq (run_from_eq row18909Orientation.signs 32 47 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a19561959853 box18909_12_gram71_run32_eq (run_from_eq row18909Orientation.signs 32 15 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a971 box18909_12_gram71_run64_eq (box18909_12_gram71_run96_eq)))

private def box18909_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram71_run96 0 0 3 9 (-92086862220448) false).map Grid.toRows)
private def box18909_12_gram71_left : Option (Grid 12) := box18909_12_gram71_leftRows.map Grid.ofRows
private theorem box18909_12_gram71_left_eq : splitChild? row18909Orientation.signs box18909_12_gram71_run96 0 0 3 9 (-92086862220448) false = box18909_12_gram71_left := by decide +kernel

private def box18909_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram71_run96 0 0 3 9 (-92086862220448) true).map Grid.toRows)
private def box18909_12_gram71_right : Option (Grid 12) := box18909_12_gram71_rightRows.map Grid.ofRows
private theorem box18909_12_gram71_right_eq : splitChild? row18909Orientation.signs box18909_12_gram71_run96 0 0 3 9 (-92086862220448) true = box18909_12_gram71_right := by decide +kernel

private def box18909_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram71_left.bind (run row18909Orientation.signs 20 0xa198a8b68695a1959865985365328591a971a67186ba85a96397a8b6a89598657193865365325391))).map Grid.toRows)
private def box18909_12_gram72_run0 : Option (Grid 12) := box18909_12_gram72_run0Rows.map Grid.ofRows
private theorem box18909_12_gram72_run0_eq : (box18909_12_gram71_left.bind (run row18909Orientation.signs 20 0xa198a8b68695a1959865985365328591a971a67186ba85a96397a8b6a89598657193865365325391)) = box18909_12_gram72_run0 := by decide +kernel

private theorem box18909_12_gram72_run : box18909_12_gram71_left.bind (run row18909Orientation.signs 20 0xa198a8b68695a1959865985365328591a971a67186ba85a96397a8b6a89598657193865365325391) = box18909_12_gram72_run0 :=
  box18909_12_gram72_run0_eq

def box18909_12_gram72 : Tree 12 := .close 20 0xa198a8b68695a1959865985365328591a971a67186ba85a96397a8b6a89598657193865365325391
private theorem box18909_12_gram72_checked : box18909_12_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram72_run (by decide +kernel)

private def box18909_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram71_right.bind (run row18909Orientation.signs 22 0x98658593985398626532925182312130321086ba85a9a8b68296a89598658653925321536532539198403210))).map Grid.toRows)
private def box18909_12_gram73_run0 : Option (Grid 12) := box18909_12_gram73_run0Rows.map Grid.ofRows
private theorem box18909_12_gram73_run0_eq : (box18909_12_gram71_right.bind (run row18909Orientation.signs 22 0x98658593985398626532925182312130321086ba85a9a8b68296a89598658653925321536532539198403210)) = box18909_12_gram73_run0 := by decide +kernel

private theorem box18909_12_gram73_run : box18909_12_gram71_right.bind (run row18909Orientation.signs 22 0x98658593985398626532925182312130321086ba85a9a8b68296a89598658653925321536532539198403210) = box18909_12_gram73_run0 :=
  box18909_12_gram73_run0_eq

def box18909_12_gram73 : Tree 12 := .close 22 0x98658593985398626532925182312130321086ba85a9a8b68296a89598658653925321536532539198403210
private theorem box18909_12_gram73_checked : box18909_12_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram73_run (by decide +kernel)

def box18909_12_gram71 : Tree 12 := .split 111 0x86ba85a9a8b68653213086ba85a9a8b68653a691905186ba85a9a8b68653215386ba85a9a8b66395619586536532a891a691a97150219840321086baa8b68653215365322130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a9712130321086baa8b66395a1956195865321536532a891a691a971213032106395a1956195985321536532a97190518541502121303210a19521538143a971438021303210a1952153a97140515031502121303210a195619471932153549153914391a9719031 3 9 (-92086862220448) box18909_12_gram72 box18909_12_gram73
private theorem box18909_12_gram71_checked : box18909_12_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram71_run box18909_12_gram71_left_eq box18909_12_gram71_right_eq box18909_12_gram72_checked box18909_12_gram73_checked

private def box18909_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram70_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354914391))).map Grid.toRows)
private def box18909_12_gram74_run0 : Option (Grid 12) := box18909_12_gram74_run0Rows.map Grid.ofRows
private theorem box18909_12_gram74_run0_eq : (box18909_12_gram70_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354914391)) = box18909_12_gram74_run0 := by decide +kernel

private theorem box18909_12_gram74_run : box18909_12_gram70_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354914391) = box18909_12_gram74_run0 :=
  box18909_12_gram74_run0_eq

def box18909_12_gram74 : Tree 12 := .close 8 0x31202196619561946453925354914391
private theorem box18909_12_gram74_checked : box18909_12_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram74_run (by decide +kernel)

def box18909_12_gram70 : Tree 12 := .split 8 0xa195a971a195a971a195a97575937591 1 9 (41209029912313) box18909_12_gram71 box18909_12_gram74
private theorem box18909_12_gram70_checked : box18909_12_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram70_run box18909_12_gram70_left_eq box18909_12_gram70_right_eq box18909_12_gram71_checked box18909_12_gram74_checked

private def box18909_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram69_right.bind (run row18909Orientation.signs 7 0xa195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_12_gram75_run0 : Option (Grid 12) := box18909_12_gram75_run0Rows.map Grid.ofRows
private theorem box18909_12_gram75_run0_eq : (box18909_12_gram69_right.bind (run row18909Orientation.signs 7 0xa195a971a195a971a195a971a195)) = box18909_12_gram75_run0 := by decide +kernel

private theorem box18909_12_gram75_run : box18909_12_gram69_right.bind (run row18909Orientation.signs 7 0xa195a971a195a971a195a971a195) = box18909_12_gram75_run0 :=
  box18909_12_gram75_run0_eq

private def box18909_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram75_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram75_left : Option (Grid 12) := box18909_12_gram75_leftRows.map Grid.ofRows
private theorem box18909_12_gram75_left_eq : splitChild? row18909Orientation.signs box18909_12_gram75_run0 0 0 1 9 (41209029912313) false = box18909_12_gram75_left := by decide +kernel

private def box18909_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram75_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram75_right : Option (Grid 12) := box18909_12_gram75_rightRows.map Grid.ofRows
private theorem box18909_12_gram75_right_eq : splitChild? row18909Orientation.signs box18909_12_gram75_run0 0 0 1 9 (41209029912313) true = box18909_12_gram75_right := by decide +kernel

private def box18909_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram75_left.bind (run row18909Orientation.signs 32 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291a9719251423143802130321042966395a1956195985392532153653274916491a971925140518541503121303210a1956195719321538143549153914391a971))).map Grid.toRows)
private def box18909_12_gram76_run0 : Option (Grid 12) := box18909_12_gram76_run0Rows.map Grid.ofRows
private theorem box18909_12_gram76_run0_eq : (box18909_12_gram75_left.bind (run row18909Orientation.signs 32 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291a9719251423143802130321042966395a1956195985392532153653274916491a971925140518541503121303210a1956195719321538143549153914391a971)) = box18909_12_gram76_run0 := by decide +kernel

private def box18909_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram76_run0.bind (run row18909Orientation.signs 32 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291))).map Grid.toRows)
private def box18909_12_gram76_run32 : Option (Grid 12) := box18909_12_gram76_run32Rows.map Grid.ofRows
private theorem box18909_12_gram76_run32_eq : (box18909_12_gram76_run0.bind (run row18909Orientation.signs 32 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291)) = box18909_12_gram76_run32 := by decide +kernel

private def box18909_12_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram76_run32.bind (run row18909Orientation.signs 27 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195))).map Grid.toRows)
private def box18909_12_gram76_run64 : Option (Grid 12) := box18909_12_gram76_run64Rows.map Grid.ofRows
private theorem box18909_12_gram76_run64_eq : (box18909_12_gram76_run32.bind (run row18909Orientation.signs 27 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195)) = box18909_12_gram76_run64 := by decide +kernel

private theorem box18909_12_gram76_run : box18909_12_gram75_left.bind (run row18909Orientation.signs 91 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291a9719251423143802130321042966395a1956195985392532153653274916491a971925140518541503121303210a1956195719321538143549153914391a971) = box18909_12_gram76_run64 :=
  run_from_eq row18909Orientation.signs 32 59 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291a9719251423143802130321042966395a1956195985392532153653274916491a971925140518541503121303210a1956195719321538143549153914391a971 box18909_12_gram76_run0_eq (run_from_eq row18909Orientation.signs 32 27 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291 box18909_12_gram76_run32_eq (box18909_12_gram76_run64_eq))

def box18909_12_gram76 : Tree 12 := .close 91 0xa862a29192518231a680a8602130321086baa6b8a8b68296a89598658653215365326032a691a9718541321086baa8b66395a1956195865321538143a0526532a891a691a9718541432150212130321086baa8b6429664956395a195619586539253215381436472653272a1a891a6917691a2917291a9719251423143802130321042966395a1956195985392532153653274916491a971925140518541503121303210a1956195719321538143549153914391a971
private theorem box18909_12_gram76_checked : box18909_12_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram76_run (by decide +kernel)

private def box18909_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram75_right.bind (run row18909Orientation.signs 21 0x619491626152653264326591639192514251213032102196619561946453925365325491539143919251))).map Grid.toRows)
private def box18909_12_gram77_run0 : Option (Grid 12) := box18909_12_gram77_run0Rows.map Grid.ofRows
private theorem box18909_12_gram77_run0_eq : (box18909_12_gram75_right.bind (run row18909Orientation.signs 21 0x619491626152653264326591639192514251213032102196619561946453925365325491539143919251)) = box18909_12_gram77_run0 := by decide +kernel

private theorem box18909_12_gram77_run : box18909_12_gram75_right.bind (run row18909Orientation.signs 21 0x619491626152653264326591639192514251213032102196619561946453925365325491539143919251) = box18909_12_gram77_run0 :=
  box18909_12_gram77_run0_eq

def box18909_12_gram77 : Tree 12 := .close 21 0x619491626152653264326591639192514251213032102196619561946453925365325491539143919251
private theorem box18909_12_gram77_checked : box18909_12_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram77_run (by decide +kernel)

def box18909_12_gram75 : Tree 12 := .split 7 0xa195a971a195a971a195a971a195 1 9 (41209029912313) box18909_12_gram76 box18909_12_gram77
private theorem box18909_12_gram75_checked : box18909_12_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram75_run box18909_12_gram75_left_eq box18909_12_gram75_right_eq box18909_12_gram76_checked box18909_12_gram77_checked

def box18909_12_gram69 : Tree 12 := .split 8 0x63956152653265936390639771939031 5 9 (50899934969851) box18909_12_gram70 box18909_12_gram75
private theorem box18909_12_gram69_checked : box18909_12_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram69_run box18909_12_gram69_left_eq box18909_12_gram69_right_eq box18909_12_gram70_checked box18909_12_gram75_checked

private def box18909_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram68_right.bind (run row18909Orientation.signs 10 0x6052905150212130321071932153539192319031))).map Grid.toRows)
private def box18909_12_gram78_run0 : Option (Grid 12) := box18909_12_gram78_run0Rows.map Grid.ofRows
private theorem box18909_12_gram78_run0_eq : (box18909_12_gram68_right.bind (run row18909Orientation.signs 10 0x6052905150212130321071932153539192319031)) = box18909_12_gram78_run0 := by decide +kernel

private theorem box18909_12_gram78_run : box18909_12_gram68_right.bind (run row18909Orientation.signs 10 0x6052905150212130321071932153539192319031) = box18909_12_gram78_run0 :=
  box18909_12_gram78_run0_eq

private def box18909_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram78_run0 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram78_left : Option (Grid 12) := box18909_12_gram78_leftRows.map Grid.ofRows
private theorem box18909_12_gram78_left_eq : splitChild? row18909Orientation.signs box18909_12_gram78_run0 0 0 5 9 (50899934969851) false = box18909_12_gram78_left := by decide +kernel

private def box18909_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram78_run0 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram78_right : Option (Grid 12) := box18909_12_gram78_rightRows.map Grid.ofRows
private theorem box18909_12_gram78_right_eq : splitChild? row18909Orientation.signs box18909_12_gram78_run0 0 0 5 9 (50899934969851) true = box18909_12_gram78_right := by decide +kernel

private def box18909_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram78_left.bind (run row18909Orientation.signs 12 0x215361956152653265936392639021303210925321535391))).map Grid.toRows)
private def box18909_12_gram79_run0 : Option (Grid 12) := box18909_12_gram79_run0Rows.map Grid.ofRows
private theorem box18909_12_gram79_run0_eq : (box18909_12_gram78_left.bind (run row18909Orientation.signs 12 0x215361956152653265936392639021303210925321535391)) = box18909_12_gram79_run0 := by decide +kernel

private theorem box18909_12_gram79_run : box18909_12_gram78_left.bind (run row18909Orientation.signs 12 0x215361956152653265936392639021303210925321535391) = box18909_12_gram79_run0 :=
  box18909_12_gram79_run0_eq

private def box18909_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram79_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram79_left : Option (Grid 12) := box18909_12_gram79_leftRows.map Grid.ofRows
private theorem box18909_12_gram79_left_eq : splitChild? row18909Orientation.signs box18909_12_gram79_run0 0 0 1 9 (41209029912313) false = box18909_12_gram79_left := by decide +kernel

private def box18909_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram79_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram79_right : Option (Grid 12) := box18909_12_gram79_rightRows.map Grid.ofRows
private theorem box18909_12_gram79_right_eq : splitChild? row18909Orientation.signs box18909_12_gram79_run0 0 0 1 9 (41209029912313) true = box18909_12_gram79_right := by decide +kernel

private def box18909_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram79_left.bind (run row18909Orientation.signs 32 0x92839853986285329251923182312130321082969853865321538543814354329231432143802130321042966495639521536472653276917491729192514251405185419231503172302130321042966194719370932153814364915491539143919251903121303210))).map Grid.toRows)
private def box18909_12_gram80_run0 : Option (Grid 12) := box18909_12_gram80_run0Rows.map Grid.ofRows
private theorem box18909_12_gram80_run0_eq : (box18909_12_gram79_left.bind (run row18909Orientation.signs 32 0x92839853986285329251923182312130321082969853865321538543814354329231432143802130321042966495639521536472653276917491729192514251405185419231503172302130321042966194719370932153814364915491539143919251903121303210)) = box18909_12_gram80_run0 := by decide +kernel

private def box18909_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram80_run0.bind (run row18909Orientation.signs 21 0x928398539862853292519231823121303210829698538653215385438143543292314321438021303210))).map Grid.toRows)
private def box18909_12_gram80_run32 : Option (Grid 12) := box18909_12_gram80_run32Rows.map Grid.ofRows
private theorem box18909_12_gram80_run32_eq : (box18909_12_gram80_run0.bind (run row18909Orientation.signs 21 0x928398539862853292519231823121303210829698538653215385438143543292314321438021303210)) = box18909_12_gram80_run32 := by decide +kernel

private theorem box18909_12_gram80_run : box18909_12_gram79_left.bind (run row18909Orientation.signs 53 0x92839853986285329251923182312130321082969853865321538543814354329231432143802130321042966495639521536472653276917491729192514251405185419231503172302130321042966194719370932153814364915491539143919251903121303210) = box18909_12_gram80_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x92839853986285329251923182312130321082969853865321538543814354329231432143802130321042966495639521536472653276917491729192514251405185419231503172302130321042966194719370932153814364915491539143919251903121303210 box18909_12_gram80_run0_eq (box18909_12_gram80_run32_eq)

def box18909_12_gram80 : Tree 12 := .close 53 0x92839853986285329251923182312130321082969853865321538543814354329231432143802130321042966495639521536472653276917491729192514251405185419231503172302130321042966194719370932153814364915491539143919251903121303210
private theorem box18909_12_gram80_checked : box18909_12_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram80_run (by decide +kernel)

private def box18909_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram79_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391))).map Grid.toRows)
private def box18909_12_gram81_run0 : Option (Grid 12) := box18909_12_gram81_run0Rows.map Grid.ofRows
private theorem box18909_12_gram81_run0_eq : (box18909_12_gram79_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391)) = box18909_12_gram81_run0 := by decide +kernel

private theorem box18909_12_gram81_run : box18909_12_gram79_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391) = box18909_12_gram81_run0 :=
  box18909_12_gram81_run0_eq

def box18909_12_gram81 : Tree 12 := .close 10 0x3120219661956194645392536532549153914391
private theorem box18909_12_gram81_checked : box18909_12_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram81_run (by decide +kernel)

def box18909_12_gram79 : Tree 12 := .split 12 0x215361956152653265936392639021303210925321535391 1 9 (41209029912313) box18909_12_gram80 box18909_12_gram81
private theorem box18909_12_gram79_checked : box18909_12_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram79_run box18909_12_gram79_left_eq box18909_12_gram79_right_eq box18909_12_gram80_checked box18909_12_gram81_checked

private def box18909_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram78_right.bind (run row18909Orientation.signs 29 0x42962153438021303210619564937293925321536392615265329251405150312130321076936593925321535491539172919251639021303210))).map Grid.toRows)
private def box18909_12_gram82_run0 : Option (Grid 12) := box18909_12_gram82_run0Rows.map Grid.ofRows
private theorem box18909_12_gram82_run0_eq : (box18909_12_gram78_right.bind (run row18909Orientation.signs 29 0x42962153438021303210619564937293925321536392615265329251405150312130321076936593925321535491539172919251639021303210)) = box18909_12_gram82_run0 := by decide +kernel

private theorem box18909_12_gram82_run : box18909_12_gram78_right.bind (run row18909Orientation.signs 29 0x42962153438021303210619564937293925321536392615265329251405150312130321076936593925321535491539172919251639021303210) = box18909_12_gram82_run0 :=
  box18909_12_gram82_run0_eq

private def box18909_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram82_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram82_left : Option (Grid 12) := box18909_12_gram82_leftRows.map Grid.ofRows
private theorem box18909_12_gram82_left_eq : splitChild? row18909Orientation.signs box18909_12_gram82_run0 0 0 1 9 (41209029912313) false = box18909_12_gram82_left := by decide +kernel

private def box18909_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram82_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram82_right : Option (Grid 12) := box18909_12_gram82_rightRows.map Grid.ofRows
private theorem box18909_12_gram82_right_eq : splitChild? row18909Orientation.signs box18909_12_gram82_run0 0 0 1 9 (41209029912313) true = box18909_12_gram82_right := by decide +kernel

private def box18909_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram82_left.bind (run row18909Orientation.signs 28 0x2196618386538543814363925391329192519231542143218530213032104296619521936472769174917291329192519231423121303210))).map Grid.toRows)
private def box18909_12_gram83_run0 : Option (Grid 12) := box18909_12_gram83_run0Rows.map Grid.ofRows
private theorem box18909_12_gram83_run0_eq : (box18909_12_gram82_left.bind (run row18909Orientation.signs 28 0x2196618386538543814363925391329192519231542143218530213032104296619521936472769174917291329192519231423121303210)) = box18909_12_gram83_run0 := by decide +kernel

private theorem box18909_12_gram83_run : box18909_12_gram82_left.bind (run row18909Orientation.signs 28 0x2196618386538543814363925391329192519231542143218530213032104296619521936472769174917291329192519231423121303210) = box18909_12_gram83_run0 :=
  box18909_12_gram83_run0_eq

def box18909_12_gram83 : Tree 12 := .close 28 0x2196618386538543814363925391329192519231542143218530213032104296619521936472769174917291329192519231423121303210
private theorem box18909_12_gram83_checked : box18909_12_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram83_run (by decide +kernel)

private def box18909_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram82_right.bind (run row18909Orientation.signs 11 0x31202196619492536192647261727691749153914231))).map Grid.toRows)
private def box18909_12_gram84_run0 : Option (Grid 12) := box18909_12_gram84_run0Rows.map Grid.ofRows
private theorem box18909_12_gram84_run0_eq : (box18909_12_gram82_right.bind (run row18909Orientation.signs 11 0x31202196619492536192647261727691749153914231)) = box18909_12_gram84_run0 := by decide +kernel

private theorem box18909_12_gram84_run : box18909_12_gram82_right.bind (run row18909Orientation.signs 11 0x31202196619492536192647261727691749153914231) = box18909_12_gram84_run0 :=
  box18909_12_gram84_run0_eq

def box18909_12_gram84 : Tree 12 := .close 11 0x31202196619492536192647261727691749153914231
private theorem box18909_12_gram84_checked : box18909_12_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram84_run (by decide +kernel)

def box18909_12_gram82 : Tree 12 := .split 29 0x42962153438021303210619564937293925321536392615265329251405150312130321076936593925321535491539172919251639021303210 1 9 (41209029912313) box18909_12_gram83 box18909_12_gram84
private theorem box18909_12_gram82_checked : box18909_12_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram82_run box18909_12_gram82_left_eq box18909_12_gram82_right_eq box18909_12_gram83_checked box18909_12_gram84_checked

def box18909_12_gram78 : Tree 12 := .split 10 0x6052905150212130321071932153539192319031 5 9 (50899934969851) box18909_12_gram79 box18909_12_gram82
private theorem box18909_12_gram78_checked : box18909_12_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram78_run box18909_12_gram78_left_eq box18909_12_gram78_right_eq box18909_12_gram79_checked box18909_12_gram82_checked

def box18909_12_gram68 : Tree 12 := .split 3 0x425154919051 3 9 (-82729904972449) box18909_12_gram69 box18909_12_gram78
private theorem box18909_12_gram68_checked : box18909_12_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram68_run box18909_12_gram68_left_eq box18909_12_gram68_right_eq box18909_12_gram69_checked box18909_12_gram78_checked

private def box18909_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram67_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_12_gram85_run0 : Option (Grid 12) := box18909_12_gram85_run0Rows.map Grid.ofRows
private theorem box18909_12_gram85_run0_eq : (box18909_12_gram67_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_12_gram85_run0 := by decide +kernel

private theorem box18909_12_gram85_run : box18909_12_gram67_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_12_gram85_run0 :=
  box18909_12_gram85_run0_eq

private def box18909_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram85_run0 0 0 3 9 (-82729904972449) false).map Grid.toRows)
private def box18909_12_gram85_left : Option (Grid 12) := box18909_12_gram85_leftRows.map Grid.ofRows
private theorem box18909_12_gram85_left_eq : splitChild? row18909Orientation.signs box18909_12_gram85_run0 0 0 3 9 (-82729904972449) false = box18909_12_gram85_left := by decide +kernel

private def box18909_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram85_run0 0 0 3 9 (-82729904972449) true).map Grid.toRows)
private def box18909_12_gram85_right : Option (Grid 12) := box18909_12_gram85_rightRows.map Grid.ofRows
private theorem box18909_12_gram85_right_eq : splitChild? row18909Orientation.signs box18909_12_gram85_run0 0 0 3 9 (-82729904972449) true = box18909_12_gram85_right := by decide +kernel

private def box18909_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram85_left.bind (run row18909Orientation.signs 23 0x92612130321021966195619492636453653263913210639561946453925321536152653263976593539143916390))).map Grid.toRows)
private def box18909_12_gram86_run0 : Option (Grid 12) := box18909_12_gram86_run0Rows.map Grid.ofRows
private theorem box18909_12_gram86_run0_eq : (box18909_12_gram85_left.bind (run row18909Orientation.signs 23 0x92612130321021966195619492636453653263913210639561946453925321536152653263976593539143916390)) = box18909_12_gram86_run0 := by decide +kernel

private theorem box18909_12_gram86_run : box18909_12_gram85_left.bind (run row18909Orientation.signs 23 0x92612130321021966195619492636453653263913210639561946453925321536152653263976593539143916390) = box18909_12_gram86_run0 :=
  box18909_12_gram86_run0_eq

def box18909_12_gram86 : Tree 12 := .close 23 0x92612130321021966195619492636453653263913210639561946453925321536152653263976593539143916390
private theorem box18909_12_gram86_checked : box18909_12_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram86_run (by decide +kernel)

private def box18909_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram85_right.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_12_gram87_run0 : Option (Grid 12) := box18909_12_gram87_run0Rows.map Grid.ofRows
private theorem box18909_12_gram87_run0_eq : (box18909_12_gram85_right.bind (run row18909Orientation.signs 1 0x4391)) = box18909_12_gram87_run0 := by decide +kernel

private theorem box18909_12_gram87_run : box18909_12_gram85_right.bind (run row18909Orientation.signs 1 0x4391) = box18909_12_gram87_run0 :=
  box18909_12_gram87_run0_eq

private def box18909_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram87_run0 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram87_left : Option (Grid 12) := box18909_12_gram87_leftRows.map Grid.ofRows
private theorem box18909_12_gram87_left_eq : splitChild? row18909Orientation.signs box18909_12_gram87_run0 0 0 5 9 (50899934969851) false = box18909_12_gram87_left := by decide +kernel

private def box18909_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram87_run0 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram87_right : Option (Grid 12) := box18909_12_gram87_rightRows.map Grid.ofRows
private theorem box18909_12_gram87_right_eq : splitChild? row18909Orientation.signs box18909_12_gram87_run0 0 0 5 9 (50899934969851) true = box18909_12_gram87_right := by decide +kernel

private def box18909_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram87_left.bind (run row18909Orientation.signs 20 0x31202196619561946453925363926152653263913210619465936493639263902153609292535391))).map Grid.toRows)
private def box18909_12_gram88_run0 : Option (Grid 12) := box18909_12_gram88_run0Rows.map Grid.ofRows
private theorem box18909_12_gram88_run0_eq : (box18909_12_gram87_left.bind (run row18909Orientation.signs 20 0x31202196619561946453925363926152653263913210619465936493639263902153609292535391)) = box18909_12_gram88_run0 := by decide +kernel

private theorem box18909_12_gram88_run : box18909_12_gram87_left.bind (run row18909Orientation.signs 20 0x31202196619561946453925363926152653263913210619465936493639263902153609292535391) = box18909_12_gram88_run0 :=
  box18909_12_gram88_run0_eq

def box18909_12_gram88 : Tree 12 := .close 20 0x31202196619561946453925363926152653263913210619465936493639263902153609292535391
private theorem box18909_12_gram88_checked : box18909_12_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram88_run (by decide +kernel)

private def box18909_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram87_right.bind (run row18909Orientation.signs 2 0x63909051))).map Grid.toRows)
private def box18909_12_gram89_run0 : Option (Grid 12) := box18909_12_gram89_run0Rows.map Grid.ofRows
private theorem box18909_12_gram89_run0_eq : (box18909_12_gram87_right.bind (run row18909Orientation.signs 2 0x63909051)) = box18909_12_gram89_run0 := by decide +kernel

private theorem box18909_12_gram89_run : box18909_12_gram87_right.bind (run row18909Orientation.signs 2 0x63909051) = box18909_12_gram89_run0 :=
  box18909_12_gram89_run0_eq

private def box18909_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram89_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram89_left : Option (Grid 12) := box18909_12_gram89_leftRows.map Grid.ofRows
private theorem box18909_12_gram89_left_eq : splitChild? row18909Orientation.signs box18909_12_gram89_run0 0 0 1 9 (70450766768023) false = box18909_12_gram89_left := by decide +kernel

private def box18909_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram89_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram89_right : Option (Grid 12) := box18909_12_gram89_rightRows.map Grid.ofRows
private theorem box18909_12_gram89_right_eq : splitChild? row18909Orientation.signs box18909_12_gram89_run0 0 0 1 9 (70450766768023) true = box18909_12_gram89_right := by decide +kernel

private def box18909_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram89_left.bind (run row18909Orientation.signs 27 0x219661956194645365326391925121303210219663956194645392536152653263916390213032106194659364932153539143919031))).map Grid.toRows)
private def box18909_12_gram90_run0 : Option (Grid 12) := box18909_12_gram90_run0Rows.map Grid.ofRows
private theorem box18909_12_gram90_run0_eq : (box18909_12_gram89_left.bind (run row18909Orientation.signs 27 0x219661956194645365326391925121303210219663956194645392536152653263916390213032106194659364932153539143919031)) = box18909_12_gram90_run0 := by decide +kernel

private theorem box18909_12_gram90_run : box18909_12_gram89_left.bind (run row18909Orientation.signs 27 0x219661956194645365326391925121303210219663956194645392536152653263916390213032106194659364932153539143919031) = box18909_12_gram90_run0 :=
  box18909_12_gram90_run0_eq

def box18909_12_gram90 : Tree 12 := .close 27 0x219661956194645365326391925121303210219663956194645392536152653263916390213032106194659364932153539143919031
private theorem box18909_12_gram90_checked : box18909_12_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram90_run (by decide +kernel)

private def box18909_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram89_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536392615265326391639061946593649392535491539143919051))).map Grid.toRows)
private def box18909_12_gram91_run0 : Option (Grid 12) := box18909_12_gram91_run0Rows.map Grid.ofRows
private theorem box18909_12_gram91_run0_eq : (box18909_12_gram89_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536392615265326391639061946593649392535491539143919051)) = box18909_12_gram91_run0 := by decide +kernel

private theorem box18909_12_gram91_run : box18909_12_gram89_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536392615265326391639061946593649392535491539143919051) = box18909_12_gram91_run0 :=
  box18909_12_gram91_run0_eq

def box18909_12_gram91 : Tree 12 := .close 19 0x3120219661956594619464536392615265326391639061946593649392535491539143919051
private theorem box18909_12_gram91_checked : box18909_12_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram91_run (by decide +kernel)

def box18909_12_gram89 : Tree 12 := .split 2 0x63909051 1 9 (70450766768023) box18909_12_gram90 box18909_12_gram91
private theorem box18909_12_gram89_checked : box18909_12_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram89_run box18909_12_gram89_left_eq box18909_12_gram89_right_eq box18909_12_gram90_checked box18909_12_gram91_checked

def box18909_12_gram87 : Tree 12 := .split 1 0x4391 5 9 (50899934969851) box18909_12_gram88 box18909_12_gram89
private theorem box18909_12_gram87_checked : box18909_12_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram87_run box18909_12_gram87_left_eq box18909_12_gram87_right_eq box18909_12_gram88_checked box18909_12_gram89_checked

def box18909_12_gram85 : Tree 12 := .split 3 0x435154919051 3 9 (-82729904972449) box18909_12_gram86 box18909_12_gram87
private theorem box18909_12_gram85_checked : box18909_12_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram85_run box18909_12_gram85_left_eq box18909_12_gram85_right_eq box18909_12_gram86_checked box18909_12_gram87_checked

def box18909_12_gram67 : Tree 12 := .split 0 0x0 1 9 (55829898340168) box18909_12_gram68 box18909_12_gram85
theorem box18909_12_gram67_checked : box18909_12_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram67_run box18909_12_gram67_left_eq box18909_12_gram67_right_eq box18909_12_gram68_checked box18909_12_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
