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
private def box18909_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram42_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_7_gram43_run0 : Option (Grid 12) := box18909_7_gram43_run0Rows.map Grid.ofRows
private theorem box18909_7_gram43_run0_eq : (box18909_7_gram42_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_7_gram43_run0 := by decide +kernel

private theorem box18909_7_gram43_run : box18909_7_gram42_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_7_gram43_run0 :=
  box18909_7_gram43_run0_eq

private def box18909_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram43_run0 0 0 5 9 (27445641140480) false).map Grid.toRows)
private def box18909_7_gram43_left : Option (Grid 12) := box18909_7_gram43_leftRows.map Grid.ofRows
private theorem box18909_7_gram43_left_eq : splitChild? row18909Orientation.signs box18909_7_gram43_run0 0 0 5 9 (27445641140480) false = box18909_7_gram43_left := by decide +kernel

private def box18909_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram43_run0 0 0 5 9 (27445641140480) true).map Grid.toRows)
private def box18909_7_gram43_right : Option (Grid 12) := box18909_7_gram43_rightRows.map Grid.ofRows
private theorem box18909_7_gram43_right_eq : splitChild? row18909Orientation.signs box18909_7_gram43_run0 0 0 5 9 (27445641140480) true = box18909_7_gram43_right := by decide +kernel

private theorem box18909_7_gram44_run : box18909_7_gram43_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram43_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram43_left

private def box18909_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram43_left 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram44_left : Option (Grid 12) := box18909_7_gram44_leftRows.map Grid.ofRows
private theorem box18909_7_gram44_left_eq : splitChild? row18909Orientation.signs box18909_7_gram43_left 0 0 1 9 (51736125059987) false = box18909_7_gram44_left := by decide +kernel

private def box18909_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram43_left 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram44_right : Option (Grid 12) := box18909_7_gram44_rightRows.map Grid.ofRows
private theorem box18909_7_gram44_right_eq : splitChild? row18909Orientation.signs box18909_7_gram43_left 0 0 1 9 (51736125059987) true = box18909_7_gram44_right := by decide +kernel

private def box18909_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram44_left.bind (run row18909Orientation.signs 2 0x61945491))).map Grid.toRows)
private def box18909_7_gram45_run0 : Option (Grid 12) := box18909_7_gram45_run0Rows.map Grid.ofRows
private theorem box18909_7_gram45_run0_eq : (box18909_7_gram44_left.bind (run row18909Orientation.signs 2 0x61945491)) = box18909_7_gram45_run0 := by decide +kernel

private theorem box18909_7_gram45_run : box18909_7_gram44_left.bind (run row18909Orientation.signs 2 0x61945491) = box18909_7_gram45_run0 :=
  box18909_7_gram45_run0_eq

private def box18909_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram45_run0 0 0 3 9 (-79494596250138) false).map Grid.toRows)
private def box18909_7_gram45_left : Option (Grid 12) := box18909_7_gram45_leftRows.map Grid.ofRows
private theorem box18909_7_gram45_left_eq : splitChild? row18909Orientation.signs box18909_7_gram45_run0 0 0 3 9 (-79494596250138) false = box18909_7_gram45_left := by decide +kernel

private def box18909_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram45_run0 0 0 3 9 (-79494596250138) true).map Grid.toRows)
private def box18909_7_gram45_right : Option (Grid 12) := box18909_7_gram45_rightRows.map Grid.ofRows
private theorem box18909_7_gram45_right_eq : splitChild? row18909Orientation.signs box18909_7_gram45_run0 0 0 3 9 (-79494596250138) true = box18909_7_gram45_right := by decide +kernel

private def box18909_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram45_left.bind (run row18909Orientation.signs 14 0x7253215360528541503121303210a397639775937193215353914391))).map Grid.toRows)
private def box18909_7_gram46_run0 : Option (Grid 12) := box18909_7_gram46_run0Rows.map Grid.ofRows
private theorem box18909_7_gram46_run0_eq : (box18909_7_gram45_left.bind (run row18909Orientation.signs 14 0x7253215360528541503121303210a397639775937193215353914391)) = box18909_7_gram46_run0 := by decide +kernel

private theorem box18909_7_gram46_run : box18909_7_gram45_left.bind (run row18909Orientation.signs 14 0x7253215360528541503121303210a397639775937193215353914391) = box18909_7_gram46_run0 :=
  box18909_7_gram46_run0_eq

private def box18909_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram46_run0 0 0 5 9 (11547251292103) false).map Grid.toRows)
private def box18909_7_gram46_left : Option (Grid 12) := box18909_7_gram46_leftRows.map Grid.ofRows
private theorem box18909_7_gram46_left_eq : splitChild? row18909Orientation.signs box18909_7_gram46_run0 0 0 5 9 (11547251292103) false = box18909_7_gram46_left := by decide +kernel

private def box18909_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram46_run0 0 0 5 9 (11547251292103) true).map Grid.toRows)
private def box18909_7_gram46_right : Option (Grid 12) := box18909_7_gram46_rightRows.map Grid.ofRows
private theorem box18909_7_gram46_right_eq : splitChild? row18909Orientation.signs box18909_7_gram46_run0 0 0 5 9 (11547251292103) true = box18909_7_gram46_right := by decide +kernel

private def box18909_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram46_left.bind (run row18909Orientation.signs 32 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a5649563956195819492639853645365328591659163926372617276916120321072968194769398532153609290515031639021303210925321535491539190513210))).map Grid.toRows)
private def box18909_7_gram47_run0 : Option (Grid 12) := box18909_7_gram47_run0Rows.map Grid.ofRows
private theorem box18909_7_gram47_run0_eq : (box18909_7_gram46_left.bind (run row18909Orientation.signs 32 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a5649563956195819492639853645365328591659163926372617276916120321072968194769398532153609290515031639021303210925321535491539190513210)) = box18909_7_gram47_run0 := by decide +kernel

private def box18909_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram47_run0.bind (run row18909Orientation.signs 23 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a56495))).map Grid.toRows)
private def box18909_7_gram47_run32 : Option (Grid 12) := box18909_7_gram47_run32Rows.map Grid.ofRows
private theorem box18909_7_gram47_run32_eq : (box18909_7_gram47_run0.bind (run row18909Orientation.signs 23 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a56495)) = box18909_7_gram47_run32 := by decide +kernel

private theorem box18909_7_gram47_run : box18909_7_gram46_left.bind (run row18909Orientation.signs 55 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a5649563956195819492639853645365328591659163926372617276916120321072968194769398532153609290515031639021303210925321535491539190513210) = box18909_7_gram47_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a5649563956195819492639853645365328591659163926372617276916120321072968194769398532153609290515031639021303210925321535491539190513210 box18909_7_gram47_run0_eq (box18909_7_gram47_run32_eq)

def box18909_7_gram47 : Tree 12 := .close 55 0x329898b682b6b2968695b9659865b2658594b56392639253b562653285418631823132105496b2962196b9a5649563956195819492639853645365328591659163926372617276916120321072968194769398532153609290515031639021303210925321535491539190513210
private theorem box18909_7_gram47_checked : box18909_7_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram47_run (by decide +kernel)

private def box18909_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram46_right.bind (run row18909Orientation.signs 29 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957693a971639061207296a175759372939253905121303210))).map Grid.toRows)
private def box18909_7_gram48_run0 : Option (Grid 12) := box18909_7_gram48_run0Rows.map Grid.ofRows
private theorem box18909_7_gram48_run0_eq : (box18909_7_gram46_right.bind (run row18909Orientation.signs 29 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957693a971639061207296a175759372939253905121303210)) = box18909_7_gram48_run0 := by decide +kernel

private theorem box18909_7_gram48_run : box18909_7_gram46_right.bind (run row18909Orientation.signs 29 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957693a971639061207296a175759372939253905121303210) = box18909_7_gram48_run0 :=
  box18909_7_gram48_run0_eq

private def box18909_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram48_run0 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram48_left : Option (Grid 12) := box18909_7_gram48_leftRows.map Grid.ofRows
private theorem box18909_7_gram48_left_eq : splitChild? row18909Orientation.signs box18909_7_gram48_run0 0 0 1 9 (36441363266383) false = box18909_7_gram48_left := by decide +kernel

private def box18909_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram48_run0 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram48_right : Option (Grid 12) := box18909_7_gram48_rightRows.map Grid.ofRows
private theorem box18909_7_gram48_right_eq : splitChild? row18909Orientation.signs box18909_7_gram48_run0 0 0 1 9 (36441363266383) true = box18909_7_gram48_right := by decide +kernel

private def box18909_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram48_left.bind (run row18909Orientation.signs 32 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a05260526532a691759165916391a971a251905140518541503163909840213032102196a395a1956194719370939253814361727691549153914391a97190519031))).map Grid.toRows)
private def box18909_7_gram49_run0 : Option (Grid 12) := box18909_7_gram49_run0Rows.map Grid.ofRows
private theorem box18909_7_gram49_run0_eq : (box18909_7_gram48_left.bind (run row18909Orientation.signs 32 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a05260526532a691759165916391a971a251905140518541503163909840213032102196a395a1956194719370939253814361727691549153914391a97190519031)) = box18909_7_gram49_run0 := by decide +kernel

private def box18909_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram49_run0.bind (run row18909Orientation.signs 18 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a052))).map Grid.toRows)
private def box18909_7_gram49_run32 : Option (Grid 12) := box18909_7_gram49_run32Rows.map Grid.ofRows
private theorem box18909_7_gram49_run32_eq : (box18909_7_gram49_run0.bind (run row18909Orientation.signs 18 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a052)) = box18909_7_gram49_run32 := by decide +kernel

private theorem box18909_7_gram49_run : box18909_7_gram48_left.bind (run row18909Orientation.signs 50 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a05260526532a691759165916391a971a251905140518541503163909840213032102196a395a1956194719370939253814361727691549153914391a97190519031) = box18909_7_gram49_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a05260526532a691759165916391a971a251905140518541503163909840213032102196a395a1956194719370939253814361727691549153914391a97190519031 box18909_7_gram49_run0_eq (box18909_7_gram49_run32_eq)

def box18909_7_gram49 : Tree 12 := .close 50 0xa680a860864086baa6b86097a8b6a895a69586957695649585947093a07398536453a05260526532a691759165916391a971a251905140518541503163909840213032102196a395a1956194719370939253814361727691549153914391a97190519031
private theorem box18909_7_gram49_checked : box18909_7_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram49_run (by decide +kernel)

private def box18909_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram48_right.bind (run row18909Orientation.signs 16 0x3120219661946493639261727691439143516120719392536092549153919051))).map Grid.toRows)
private def box18909_7_gram50_run0 : Option (Grid 12) := box18909_7_gram50_run0Rows.map Grid.ofRows
private theorem box18909_7_gram50_run0_eq : (box18909_7_gram48_right.bind (run row18909Orientation.signs 16 0x3120219661946493639261727691439143516120719392536092549153919051)) = box18909_7_gram50_run0 := by decide +kernel

private theorem box18909_7_gram50_run : box18909_7_gram48_right.bind (run row18909Orientation.signs 16 0x3120219661946493639261727691439143516120719392536092549153919051) = box18909_7_gram50_run0 :=
  box18909_7_gram50_run0_eq

def box18909_7_gram50 : Tree 12 := .close 16 0x3120219661946493639261727691439143516120719392536092549153919051
private theorem box18909_7_gram50_checked : box18909_7_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram50_run (by decide +kernel)

def box18909_7_gram48 : Tree 12 := .split 29 0xa195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957693a971639061207296a175759372939253905121303210 1 9 (36441363266383) box18909_7_gram49 box18909_7_gram50
private theorem box18909_7_gram48_checked : box18909_7_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram48_run box18909_7_gram48_left_eq box18909_7_gram48_right_eq box18909_7_gram49_checked box18909_7_gram50_checked

def box18909_7_gram46 : Tree 12 := .split 14 0x7253215360528541503121303210a397639775937193215353914391 5 9 (11547251292103) box18909_7_gram47 box18909_7_gram48
private theorem box18909_7_gram46_checked : box18909_7_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram46_run box18909_7_gram46_left_eq box18909_7_gram46_right_eq box18909_7_gram47_checked box18909_7_gram48_checked

private def box18909_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram45_right.bind (run row18909Orientation.signs 3 0x925353919031))).map Grid.toRows)
private def box18909_7_gram51_run0 : Option (Grid 12) := box18909_7_gram51_run0Rows.map Grid.ofRows
private theorem box18909_7_gram51_run0_eq : (box18909_7_gram45_right.bind (run row18909Orientation.signs 3 0x925353919031)) = box18909_7_gram51_run0 := by decide +kernel

private theorem box18909_7_gram51_run : box18909_7_gram45_right.bind (run row18909Orientation.signs 3 0x925353919031) = box18909_7_gram51_run0 :=
  box18909_7_gram51_run0_eq

private def box18909_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram51_run0 0 0 5 9 (11547251292103) false).map Grid.toRows)
private def box18909_7_gram51_left : Option (Grid 12) := box18909_7_gram51_leftRows.map Grid.ofRows
private theorem box18909_7_gram51_left_eq : splitChild? row18909Orientation.signs box18909_7_gram51_run0 0 0 5 9 (11547251292103) false = box18909_7_gram51_left := by decide +kernel

private def box18909_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram51_run0 0 0 5 9 (11547251292103) true).map Grid.toRows)
private def box18909_7_gram51_right : Option (Grid 12) := box18909_7_gram51_rightRows.map Grid.ofRows
private theorem box18909_7_gram51_right_eq : splitChild? row18909Orientation.signs box18909_7_gram51_run0 0 0 5 9 (11547251292103) true = box18909_7_gram51_right := by decide +kernel

private def box18909_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram51_left.bind (run row18909Orientation.signs 32 0x5496219664956195653232102196619565322130321021966195649365322130321021966172213032102196639561957293925365327691321021966195653265913210215361727691321072969253725321536172769121303210725321536172769121303210729676936193215363926390213060924351854175939253725354915391))).map Grid.toRows)
private def box18909_7_gram52_run0 : Option (Grid 12) := box18909_7_gram52_run0Rows.map Grid.ofRows
private theorem box18909_7_gram52_run0_eq : (box18909_7_gram51_left.bind (run row18909Orientation.signs 32 0x5496219664956195653232102196619565322130321021966195649365322130321021966172213032102196639561957293925365327691321021966195653265913210215361727691321072969253725321536172769121303210725321536172769121303210729676936193215363926390213060924351854175939253725354915391)) = box18909_7_gram52_run0 := by decide +kernel

private def box18909_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram52_run0.bind (run row18909Orientation.signs 32 0x54962196649561956532321021966195653221303210219661956493653221303210219661722130321021966395619572939253653276913210219661956532659132102153))).map Grid.toRows)
private def box18909_7_gram52_run32 : Option (Grid 12) := box18909_7_gram52_run32Rows.map Grid.ofRows
private theorem box18909_7_gram52_run32_eq : (box18909_7_gram52_run0.bind (run row18909Orientation.signs 32 0x54962196649561956532321021966195653221303210219661956493653221303210219661722130321021966395619572939253653276913210219661956532659132102153)) = box18909_7_gram52_run32 := by decide +kernel

private def box18909_7_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram52_run32.bind (run row18909Orientation.signs 3 0x549621966495))).map Grid.toRows)
private def box18909_7_gram52_run64 : Option (Grid 12) := box18909_7_gram52_run64Rows.map Grid.ofRows
private theorem box18909_7_gram52_run64_eq : (box18909_7_gram52_run32.bind (run row18909Orientation.signs 3 0x549621966495)) = box18909_7_gram52_run64 := by decide +kernel

private theorem box18909_7_gram52_run : box18909_7_gram51_left.bind (run row18909Orientation.signs 67 0x5496219664956195653232102196619565322130321021966195649365322130321021966172213032102196639561957293925365327691321021966195653265913210215361727691321072969253725321536172769121303210725321536172769121303210729676936193215363926390213060924351854175939253725354915391) = box18909_7_gram52_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x5496219664956195653232102196619565322130321021966195649365322130321021966172213032102196639561957293925365327691321021966195653265913210215361727691321072969253725321536172769121303210725321536172769121303210729676936193215363926390213060924351854175939253725354915391 box18909_7_gram52_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x54962196649561956532321021966195653221303210219661956493653221303210219661722130321021966395619572939253653276913210219661956532659132102153 box18909_7_gram52_run32_eq (box18909_7_gram52_run64_eq))

private def box18909_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram52_run64 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram52_left : Option (Grid 12) := box18909_7_gram52_leftRows.map Grid.ofRows
private theorem box18909_7_gram52_left_eq : splitChild? row18909Orientation.signs box18909_7_gram52_run64 0 0 1 9 (36441363266383) false = box18909_7_gram52_left := by decide +kernel

private def box18909_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram52_run64 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram52_right : Option (Grid 12) := box18909_7_gram52_rightRows.map Grid.ofRows
private theorem box18909_7_gram52_right_eq : splitChild? row18909Orientation.signs box18909_7_gram52_run64 0 0 1 9 (36441363266383) true = box18909_7_gram52_right := by decide +kernel

private def box18909_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram52_left.bind (run row18909Orientation.signs 32 0x329882b6b296b9869865b265b5639253b5626532659185418631823198403210b2962196b9a5639561958694859481946194985392536532549153919031854021303210))).map Grid.toRows)
private def box18909_7_gram53_run0 : Option (Grid 12) := box18909_7_gram53_run0Rows.map Grid.ofRows
private theorem box18909_7_gram53_run0_eq : (box18909_7_gram52_left.bind (run row18909Orientation.signs 32 0x329882b6b296b9869865b265b5639253b5626532659185418631823198403210b2962196b9a5639561958694859481946194985392536532549153919031854021303210)) = box18909_7_gram53_run0 := by decide +kernel

private def box18909_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram53_run0.bind (run row18909Orientation.signs 2 0x329882b6))).map Grid.toRows)
private def box18909_7_gram53_run32 : Option (Grid 12) := box18909_7_gram53_run32Rows.map Grid.ofRows
private theorem box18909_7_gram53_run32_eq : (box18909_7_gram53_run0.bind (run row18909Orientation.signs 2 0x329882b6)) = box18909_7_gram53_run32 := by decide +kernel

private theorem box18909_7_gram53_run : box18909_7_gram52_left.bind (run row18909Orientation.signs 34 0x329882b6b296b9869865b265b5639253b5626532659185418631823198403210b2962196b9a5639561958694859481946194985392536532549153919031854021303210) = box18909_7_gram53_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x329882b6b296b9869865b265b5639253b5626532659185418631823198403210b2962196b9a5639561958694859481946194985392536532549153919031854021303210 box18909_7_gram53_run0_eq (box18909_7_gram53_run32_eq)

def box18909_7_gram53 : Tree 12 := .close 34 0x329882b6b296b9869865b265b5639253b5626532659185418631823198403210b2962196b9a5639561958694859481946194985392536532549153919031854021303210
private theorem box18909_7_gram53_checked : box18909_7_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram53_run (by decide +kernel)

private def box18909_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram52_right.bind (run row18909Orientation.signs 4 0x2165659461945491))).map Grid.toRows)
private def box18909_7_gram54_run0 : Option (Grid 12) := box18909_7_gram54_run0Rows.map Grid.ofRows
private theorem box18909_7_gram54_run0_eq : (box18909_7_gram52_right.bind (run row18909Orientation.signs 4 0x2165659461945491)) = box18909_7_gram54_run0 := by decide +kernel

private theorem box18909_7_gram54_run : box18909_7_gram52_right.bind (run row18909Orientation.signs 4 0x2165659461945491) = box18909_7_gram54_run0 :=
  box18909_7_gram54_run0_eq

def box18909_7_gram54 : Tree 12 := .close 4 0x2165659461945491
private theorem box18909_7_gram54_checked : box18909_7_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram54_run (by decide +kernel)

def box18909_7_gram52 : Tree 12 := .split 67 0x5496219664956195653232102196619565322130321021966195649365322130321021966172213032102196639561957293925365327691321021966195653265913210215361727691321072969253725321536172769121303210725321536172769121303210729676936193215363926390213060924351854175939253725354915391 1 9 (36441363266383) box18909_7_gram53 box18909_7_gram54
private theorem box18909_7_gram52_checked : box18909_7_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram52_run box18909_7_gram52_left_eq box18909_7_gram52_right_eq box18909_7_gram53_checked box18909_7_gram54_checked

private def box18909_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram51_right.bind (run row18909Orientation.signs 32 0x54968143653243212130321042962196649543956493925361726532769121303210549672962196639543956493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219692536172769121303210729661727691769365937293619392537253215363926390213032107296759392532153609253919051))).map Grid.toRows)
private def box18909_7_gram55_run0 : Option (Grid 12) := box18909_7_gram55_run0Rows.map Grid.ofRows
private theorem box18909_7_gram55_run0_eq : (box18909_7_gram51_right.bind (run row18909Orientation.signs 32 0x54968143653243212130321042962196649543956493925361726532769121303210549672962196639543956493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219692536172769121303210729661727691769365937293619392537253215363926390213032107296759392532153609253919051)) = box18909_7_gram55_run0 := by decide +kernel

private def box18909_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram55_run0.bind (run row18909Orientation.signs 32 0x549681436532432121303210429621966495439564939253617265327691213032105496729621966395439564937293925361726532769121303210729621966395729392536172653276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253))).map Grid.toRows)
private def box18909_7_gram55_run32 : Option (Grid 12) := box18909_7_gram55_run32Rows.map Grid.ofRows
private theorem box18909_7_gram55_run32_eq : (box18909_7_gram55_run0.bind (run row18909Orientation.signs 32 0x549681436532432121303210429621966495439564939253617265327691213032105496729621966395439564937293925361726532769121303210729621966395729392536172653276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253)) = box18909_7_gram55_run32 := by decide +kernel

private def box18909_7_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram55_run32.bind (run row18909Orientation.signs 28 0x5496814365324321213032104296219664954395649392536172653276912130321054967296219663954395649372939253617265327691))).map Grid.toRows)
private def box18909_7_gram55_run64 : Option (Grid 12) := box18909_7_gram55_run64Rows.map Grid.ofRows
private theorem box18909_7_gram55_run64_eq : (box18909_7_gram55_run32.bind (run row18909Orientation.signs 28 0x5496814365324321213032104296219664954395649392536172653276912130321054967296219663954395649372939253617265327691)) = box18909_7_gram55_run64 := by decide +kernel

private theorem box18909_7_gram55_run : box18909_7_gram51_right.bind (run row18909Orientation.signs 92 0x54968143653243212130321042962196649543956493925361726532769121303210549672962196639543956493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219692536172769121303210729661727691769365937293619392537253215363926390213032107296759392532153609253919051) = box18909_7_gram55_run64 :=
  run_from_eq row18909Orientation.signs 32 60 0x54968143653243212130321042962196649543956493925361726532769121303210549672962196639543956493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219692536172769121303210729661727691769365937293619392537253215363926390213032107296759392532153609253919051 box18909_7_gram55_run0_eq (run_from_eq row18909Orientation.signs 32 28 0x549681436532432121303210429621966495439564939253617265327691213032105496729621966395439564937293925361726532769121303210729621966395729392536172653276912130321072962196729392536172769121303210729621967293925361727691213032107296219672939253 box18909_7_gram55_run32_eq (box18909_7_gram55_run64_eq))

private def box18909_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram55_run64 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram55_left : Option (Grid 12) := box18909_7_gram55_leftRows.map Grid.ofRows
private theorem box18909_7_gram55_left_eq : splitChild? row18909Orientation.signs box18909_7_gram55_run64 0 0 1 9 (36441363266383) false = box18909_7_gram55_left := by decide +kernel

private def box18909_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram55_run64 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram55_right : Option (Grid 12) := box18909_7_gram55_rightRows.map Grid.ofRows
private theorem box18909_7_gram55_right_eq : splitChild? row18909Orientation.signs box18909_7_gram55_run64 0 0 1 9 (36441363266383) true = box18909_7_gram55_right := by decide +kernel

private def box18909_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram55_left.bind (run row18909Orientation.signs 22 0x9853986285328231213032108296219686958694859461949853925361726532769154915391854198313210))).map Grid.toRows)
private def box18909_7_gram56_run0 : Option (Grid 12) := box18909_7_gram56_run0Rows.map Grid.ofRows
private theorem box18909_7_gram56_run0_eq : (box18909_7_gram55_left.bind (run row18909Orientation.signs 22 0x9853986285328231213032108296219686958694859461949853925361726532769154915391854198313210)) = box18909_7_gram56_run0 := by decide +kernel

private theorem box18909_7_gram56_run : box18909_7_gram55_left.bind (run row18909Orientation.signs 22 0x9853986285328231213032108296219686958694859461949853925361726532769154915391854198313210) = box18909_7_gram56_run0 :=
  box18909_7_gram56_run0_eq

def box18909_7_gram56 : Tree 12 := .close 22 0x9853986285328231213032108296219686958694859461949853925361726532769154915391854198313210
private theorem box18909_7_gram56_checked : box18909_7_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram56_run (by decide +kernel)

private def box18909_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram55_right.bind (run row18909Orientation.signs 4 0x2165659461945491))).map Grid.toRows)
private def box18909_7_gram57_run0 : Option (Grid 12) := box18909_7_gram57_run0Rows.map Grid.ofRows
private theorem box18909_7_gram57_run0_eq : (box18909_7_gram55_right.bind (run row18909Orientation.signs 4 0x2165659461945491)) = box18909_7_gram57_run0 := by decide +kernel

private theorem box18909_7_gram57_run : box18909_7_gram55_right.bind (run row18909Orientation.signs 4 0x2165659461945491) = box18909_7_gram57_run0 :=
  box18909_7_gram57_run0_eq

def box18909_7_gram57 : Tree 12 := .close 4 0x2165659461945491
private theorem box18909_7_gram57_checked : box18909_7_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram57_run (by decide +kernel)

def box18909_7_gram55 : Tree 12 := .split 92 0x54968143653243212130321042962196649543956493925361726532769121303210549672962196639543956493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276912130321072962196729392536172769121303210729621967293925361727691213032107296219692536172769121303210729661727691769365937293619392537253215363926390213032107296759392532153609253919051 1 9 (36441363266383) box18909_7_gram56 box18909_7_gram57
private theorem box18909_7_gram55_checked : box18909_7_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram55_run box18909_7_gram55_left_eq box18909_7_gram55_right_eq box18909_7_gram56_checked box18909_7_gram57_checked

def box18909_7_gram51 : Tree 12 := .split 3 0x925353919031 5 9 (11547251292103) box18909_7_gram52 box18909_7_gram55
private theorem box18909_7_gram51_checked : box18909_7_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram51_run box18909_7_gram51_left_eq box18909_7_gram51_right_eq box18909_7_gram52_checked box18909_7_gram55_checked

def box18909_7_gram45 : Tree 12 := .split 2 0x61945491 3 9 (-79494596250138) box18909_7_gram46 box18909_7_gram51
private theorem box18909_7_gram45_checked : box18909_7_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram45_run box18909_7_gram45_left_eq box18909_7_gram45_right_eq box18909_7_gram46_checked box18909_7_gram51_checked

private def box18909_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram44_right.bind (run row18909Orientation.signs 7 0x9253543150312153549153914391))).map Grid.toRows)
private def box18909_7_gram58_run0 : Option (Grid 12) := box18909_7_gram58_run0Rows.map Grid.ofRows
private theorem box18909_7_gram58_run0_eq : (box18909_7_gram44_right.bind (run row18909Orientation.signs 7 0x9253543150312153549153914391)) = box18909_7_gram58_run0 := by decide +kernel

private theorem box18909_7_gram58_run : box18909_7_gram44_right.bind (run row18909Orientation.signs 7 0x9253543150312153549153914391) = box18909_7_gram58_run0 :=
  box18909_7_gram58_run0_eq

private def box18909_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram58_run0 0 0 3 9 (-79494596250138) false).map Grid.toRows)
private def box18909_7_gram58_left : Option (Grid 12) := box18909_7_gram58_leftRows.map Grid.ofRows
private theorem box18909_7_gram58_left_eq : splitChild? row18909Orientation.signs box18909_7_gram58_run0 0 0 3 9 (-79494596250138) false = box18909_7_gram58_left := by decide +kernel

private def box18909_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram58_run0 0 0 3 9 (-79494596250138) true).map Grid.toRows)
private def box18909_7_gram58_right : Option (Grid 12) := box18909_7_gram58_rightRows.map Grid.ofRows
private theorem box18909_7_gram58_right_eq : splitChild? row18909Orientation.signs box18909_7_gram58_run0 0 0 3 9 (-79494596250138) true = box18909_7_gram58_right := by decide +kernel

private def box18909_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram58_left.bind (run row18909Orientation.signs 20 0x65326391659461946493639254914351543163903210925391532153609253914391905195319031))).map Grid.toRows)
private def box18909_7_gram59_run0 : Option (Grid 12) := box18909_7_gram59_run0Rows.map Grid.ofRows
private theorem box18909_7_gram59_run0_eq : (box18909_7_gram58_left.bind (run row18909Orientation.signs 20 0x65326391659461946493639254914351543163903210925391532153609253914391905195319031)) = box18909_7_gram59_run0 := by decide +kernel

private theorem box18909_7_gram59_run : box18909_7_gram58_left.bind (run row18909Orientation.signs 20 0x65326391659461946493639254914351543163903210925391532153609253914391905195319031) = box18909_7_gram59_run0 :=
  box18909_7_gram59_run0_eq

def box18909_7_gram59 : Tree 12 := .close 20 0x65326391659461946493639254914351543163903210925391532153609253914391905195319031
private theorem box18909_7_gram59_checked : box18909_7_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram59_run (by decide +kernel)

private def box18909_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram58_right.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946593649361936392639032104395925321536092903121303210))).map Grid.toRows)
private def box18909_7_gram60_run0 : Option (Grid 12) := box18909_7_gram60_run0Rows.map Grid.ofRows
private theorem box18909_7_gram60_run0_eq : (box18909_7_gram58_right.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946593649361936392639032104395925321536092903121303210)) = box18909_7_gram60_run0 := by decide +kernel

private theorem box18909_7_gram60_run : box18909_7_gram58_right.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946593649361936392639032104395925321536092903121303210) = box18909_7_gram60_run0 :=
  box18909_7_gram60_run0_eq

def box18909_7_gram60 : Tree 12 := .close 21 0x106363526152605265326591639161946593649361936392639032104395925321536092903121303210
private theorem box18909_7_gram60_checked : box18909_7_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram60_run (by decide +kernel)

def box18909_7_gram58 : Tree 12 := .split 7 0x9253543150312153549153914391 3 9 (-79494596250138) box18909_7_gram59 box18909_7_gram60
private theorem box18909_7_gram58_checked : box18909_7_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram58_run box18909_7_gram58_left_eq box18909_7_gram58_right_eq box18909_7_gram59_checked box18909_7_gram60_checked

def box18909_7_gram44 : Tree 12 := .split 0 0x0 1 9 (51736125059987) box18909_7_gram45 box18909_7_gram58
private theorem box18909_7_gram44_checked : box18909_7_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram44_run box18909_7_gram44_left_eq box18909_7_gram44_right_eq box18909_7_gram45_checked box18909_7_gram58_checked

private theorem box18909_7_gram61_run : box18909_7_gram43_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram43_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram43_right

private def box18909_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram43_right 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram61_left : Option (Grid 12) := box18909_7_gram61_leftRows.map Grid.ofRows
private theorem box18909_7_gram61_left_eq : splitChild? row18909Orientation.signs box18909_7_gram43_right 0 0 1 9 (51736125059987) false = box18909_7_gram61_left := by decide +kernel

private def box18909_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram43_right 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram61_right : Option (Grid 12) := box18909_7_gram61_rightRows.map Grid.ofRows
private theorem box18909_7_gram61_right_eq : splitChild? row18909Orientation.signs box18909_7_gram43_right 0 0 1 9 (51736125059987) true = box18909_7_gram61_right := by decide +kernel

private def box18909_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram61_left.bind (run row18909Orientation.signs 3 0x619474914391))).map Grid.toRows)
private def box18909_7_gram62_run0 : Option (Grid 12) := box18909_7_gram62_run0Rows.map Grid.ofRows
private theorem box18909_7_gram62_run0_eq : (box18909_7_gram61_left.bind (run row18909Orientation.signs 3 0x619474914391)) = box18909_7_gram62_run0 := by decide +kernel

private theorem box18909_7_gram62_run : box18909_7_gram61_left.bind (run row18909Orientation.signs 3 0x619474914391) = box18909_7_gram62_run0 :=
  box18909_7_gram62_run0_eq

private def box18909_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram62_run0 0 0 3 9 (-79494596250138) false).map Grid.toRows)
private def box18909_7_gram62_left : Option (Grid 12) := box18909_7_gram62_leftRows.map Grid.ofRows
private theorem box18909_7_gram62_left_eq : splitChild? row18909Orientation.signs box18909_7_gram62_run0 0 0 3 9 (-79494596250138) false = box18909_7_gram62_left := by decide +kernel

private def box18909_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram62_run0 0 0 3 9 (-79494596250138) true).map Grid.toRows)
private def box18909_7_gram62_right : Option (Grid 12) := box18909_7_gram62_rightRows.map Grid.ofRows
private theorem box18909_7_gram62_right_eq : splitChild? row18909Orientation.signs box18909_7_gram62_run0 0 0 3 9 (-79494596250138) true = box18909_7_gram62_right := by decide +kernel

private def box18909_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram62_left.bind (run row18909Orientation.signs 6 0xa17563906397759371939031))).map Grid.toRows)
private def box18909_7_gram63_run0 : Option (Grid 12) := box18909_7_gram63_run0Rows.map Grid.ofRows
private theorem box18909_7_gram63_run0_eq : (box18909_7_gram62_left.bind (run row18909Orientation.signs 6 0xa17563906397759371939031)) = box18909_7_gram63_run0 := by decide +kernel

private theorem box18909_7_gram63_run : box18909_7_gram62_left.bind (run row18909Orientation.signs 6 0xa17563906397759371939031) = box18909_7_gram63_run0 :=
  box18909_7_gram63_run0_eq

private def box18909_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram63_run0 0 0 5 9 (43344030988856) false).map Grid.toRows)
private def box18909_7_gram63_left : Option (Grid 12) := box18909_7_gram63_leftRows.map Grid.ofRows
private theorem box18909_7_gram63_left_eq : splitChild? row18909Orientation.signs box18909_7_gram63_run0 0 0 5 9 (43344030988856) false = box18909_7_gram63_left := by decide +kernel

private def box18909_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram63_run0 0 0 5 9 (43344030988856) true).map Grid.toRows)
private def box18909_7_gram63_right : Option (Grid 12) := box18909_7_gram63_rightRows.map Grid.ofRows
private theorem box18909_7_gram63_right_eq : splitChild? row18909Orientation.signs box18909_7_gram63_run0 0 0 5 9 (43344030988856) true = box18909_7_gram63_right := by decide +kernel

private def box18909_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram63_left.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a1956593a97163909051))).map Grid.toRows)
private def box18909_7_gram64_run0 : Option (Grid 12) := box18909_7_gram64_run0Rows.map Grid.ofRows
private theorem box18909_7_gram64_run0_eq : (box18909_7_gram63_left.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a1956593a97163909051)) = box18909_7_gram64_run0 := by decide +kernel

private theorem box18909_7_gram64_run : box18909_7_gram63_left.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a1956593a97163909051) = box18909_7_gram64_run0 :=
  box18909_7_gram64_run0_eq

private def box18909_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram64_run0 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram64_left : Option (Grid 12) := box18909_7_gram64_leftRows.map Grid.ofRows
private theorem box18909_7_gram64_left_eq : splitChild? row18909Orientation.signs box18909_7_gram64_run0 0 0 1 9 (36441363266383) false = box18909_7_gram64_left := by decide +kernel

private def box18909_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram64_run0 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram64_right : Option (Grid 12) := box18909_7_gram64_rightRows.map Grid.ofRows
private theorem box18909_7_gram64_right_eq : splitChild? row18909Orientation.signs box18909_7_gram64_run0 0 0 1 9 (36441363266383) true = box18909_7_gram64_right := by decide +kernel

private def box18909_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram64_left.bind (run row18909Orientation.signs 31 0x91a8a8b6a8958695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031))).map Grid.toRows)
private def box18909_7_gram65_run0 : Option (Grid 12) := box18909_7_gram65_run0Rows.map Grid.ofRows
private theorem box18909_7_gram65_run0_eq : (box18909_7_gram64_left.bind (run row18909Orientation.signs 31 0x91a8a8b6a8958695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031)) = box18909_7_gram65_run0 := by decide +kernel

private theorem box18909_7_gram65_run : box18909_7_gram64_left.bind (run row18909Orientation.signs 31 0x91a8a8b6a8958695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031) = box18909_7_gram65_run0 :=
  box18909_7_gram65_run0_eq

def box18909_7_gram65 : Tree 12 := .close 31 0x91a8a8b6a8958695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031
private theorem box18909_7_gram65_checked : box18909_7_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram65_run (by decide +kernel)

private def box18909_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram64_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265324391659354915391))).map Grid.toRows)
private def box18909_7_gram66_run0 : Option (Grid 12) := box18909_7_gram66_run0Rows.map Grid.ofRows
private theorem box18909_7_gram66_run0_eq : (box18909_7_gram64_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265324391659354915391)) = box18909_7_gram66_run0 := by decide +kernel

private theorem box18909_7_gram66_run : box18909_7_gram64_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265324391659354915391) = box18909_7_gram66_run0 :=
  box18909_7_gram66_run0_eq

def box18909_7_gram66 : Tree 12 := .close 11 0x21966195619464539253615265324391659354915391
private theorem box18909_7_gram66_checked : box18909_7_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram66_run (by decide +kernel)

def box18909_7_gram64 : Tree 12 := .split 11 0xa195a971a195a971a195a971a1956593a97163909051 1 9 (36441363266383) box18909_7_gram65 box18909_7_gram66
private theorem box18909_7_gram64_checked : box18909_7_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram64_run box18909_7_gram64_left_eq box18909_7_gram64_right_eq box18909_7_gram65_checked box18909_7_gram66_checked

private def box18909_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram63_right.bind (run row18909Orientation.signs 16 0x9253213032106395a195a971a195619561526532a971a195659321535391a971))).map Grid.toRows)
private def box18909_7_gram67_run0 : Option (Grid 12) := box18909_7_gram67_run0Rows.map Grid.ofRows
private theorem box18909_7_gram67_run0_eq : (box18909_7_gram63_right.bind (run row18909Orientation.signs 16 0x9253213032106395a195a971a195619561526532a971a195659321535391a971)) = box18909_7_gram67_run0 := by decide +kernel

private theorem box18909_7_gram67_run : box18909_7_gram63_right.bind (run row18909Orientation.signs 16 0x9253213032106395a195a971a195619561526532a971a195659321535391a971) = box18909_7_gram67_run0 :=
  box18909_7_gram67_run0_eq

private def box18909_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram67_run0 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram67_left : Option (Grid 12) := box18909_7_gram67_leftRows.map Grid.ofRows
private theorem box18909_7_gram67_left_eq : splitChild? row18909Orientation.signs box18909_7_gram67_run0 0 0 1 9 (36441363266383) false = box18909_7_gram67_left := by decide +kernel

private def box18909_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram67_run0 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram67_right : Option (Grid 12) := box18909_7_gram67_rightRows.map Grid.ofRows
private theorem box18909_7_gram67_right_eq : splitChild? row18909Orientation.signs box18909_7_gram67_run0 0 0 1 9 (36441363266383) true = box18909_7_gram67_right := by decide +kernel

private def box18909_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram67_left.bind (run row18909Orientation.signs 32 0x856086ba85a9a6b8a8b6a89585949853865365326032a691a9718541503132106395a195859461947193215381436172653272a17691549153914391a2917291a9719251983121303210))).map Grid.toRows)
private def box18909_7_gram68_run0 : Option (Grid 12) := box18909_7_gram68_run0Rows.map Grid.ofRows
private theorem box18909_7_gram68_run0_eq : (box18909_7_gram67_left.bind (run row18909Orientation.signs 32 0x856086ba85a9a6b8a8b6a89585949853865365326032a691a9718541503132106395a195859461947193215381436172653272a17691549153914391a2917291a9719251983121303210)) = box18909_7_gram68_run0 := by decide +kernel

private def box18909_7_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram68_run0.bind (run row18909Orientation.signs 5 0x856086ba85a9a6b8a8b6))).map Grid.toRows)
private def box18909_7_gram68_run32 : Option (Grid 12) := box18909_7_gram68_run32Rows.map Grid.ofRows
private theorem box18909_7_gram68_run32_eq : (box18909_7_gram68_run0.bind (run row18909Orientation.signs 5 0x856086ba85a9a6b8a8b6)) = box18909_7_gram68_run32 := by decide +kernel

private theorem box18909_7_gram68_run : box18909_7_gram67_left.bind (run row18909Orientation.signs 37 0x856086ba85a9a6b8a8b6a89585949853865365326032a691a9718541503132106395a195859461947193215381436172653272a17691549153914391a2917291a9719251983121303210) = box18909_7_gram68_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x856086ba85a9a6b8a8b6a89585949853865365326032a691a9718541503132106395a195859461947193215381436172653272a17691549153914391a2917291a9719251983121303210 box18909_7_gram68_run0_eq (box18909_7_gram68_run32_eq)

def box18909_7_gram68 : Tree 12 := .close 37 0x856086ba85a9a6b8a8b6a89585949853865365326032a691a9718541503132106395a195859461947193215381436172653272a17691549153914391a2917291a9719251983121303210
private theorem box18909_7_gram68_checked : box18909_7_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram68_run (by decide +kernel)

private def box18909_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram67_right.bind (run row18909Orientation.signs 5 0x21966195619464535491))).map Grid.toRows)
private def box18909_7_gram69_run0 : Option (Grid 12) := box18909_7_gram69_run0Rows.map Grid.ofRows
private theorem box18909_7_gram69_run0_eq : (box18909_7_gram67_right.bind (run row18909Orientation.signs 5 0x21966195619464535491)) = box18909_7_gram69_run0 := by decide +kernel

private theorem box18909_7_gram69_run : box18909_7_gram67_right.bind (run row18909Orientation.signs 5 0x21966195619464535491) = box18909_7_gram69_run0 :=
  box18909_7_gram69_run0_eq

def box18909_7_gram69 : Tree 12 := .close 5 0x21966195619464535491
private theorem box18909_7_gram69_checked : box18909_7_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram67_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram69_run (by decide +kernel)

def box18909_7_gram67 : Tree 12 := .split 16 0x9253213032106395a195a971a195619561526532a971a195659321535391a971 1 9 (36441363266383) box18909_7_gram68 box18909_7_gram69
private theorem box18909_7_gram67_checked : box18909_7_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram63_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram67_run box18909_7_gram67_left_eq box18909_7_gram67_right_eq box18909_7_gram68_checked box18909_7_gram69_checked

def box18909_7_gram63 : Tree 12 := .split 6 0xa17563906397759371939031 5 9 (43344030988856) box18909_7_gram64 box18909_7_gram67
private theorem box18909_7_gram63_checked : box18909_7_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram63_run box18909_7_gram63_left_eq box18909_7_gram63_right_eq box18909_7_gram64_checked box18909_7_gram67_checked

private def box18909_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram62_right.bind (run row18909Orientation.signs 22 0x6395619572932153615265323210769365936392639092536052729190515031502121303210925321535391))).map Grid.toRows)
private def box18909_7_gram70_run0 : Option (Grid 12) := box18909_7_gram70_run0Rows.map Grid.ofRows
private theorem box18909_7_gram70_run0_eq : (box18909_7_gram62_right.bind (run row18909Orientation.signs 22 0x6395619572932153615265323210769365936392639092536052729190515031502121303210925321535391)) = box18909_7_gram70_run0 := by decide +kernel

private theorem box18909_7_gram70_run : box18909_7_gram62_right.bind (run row18909Orientation.signs 22 0x6395619572932153615265323210769365936392639092536052729190515031502121303210925321535391) = box18909_7_gram70_run0 :=
  box18909_7_gram70_run0_eq

private def box18909_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram70_run0 0 0 5 9 (43344030988856) false).map Grid.toRows)
private def box18909_7_gram70_left : Option (Grid 12) := box18909_7_gram70_leftRows.map Grid.ofRows
private theorem box18909_7_gram70_left_eq : splitChild? row18909Orientation.signs box18909_7_gram70_run0 0 0 5 9 (43344030988856) false = box18909_7_gram70_left := by decide +kernel

private def box18909_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram70_run0 0 0 5 9 (43344030988856) true).map Grid.toRows)
private def box18909_7_gram70_right : Option (Grid 12) := box18909_7_gram70_rightRows.map Grid.ofRows
private theorem box18909_7_gram70_right_eq : splitChild? row18909Orientation.signs box18909_7_gram70_run0 0 0 5 9 (43344030988856) true = box18909_7_gram70_right := by decide +kernel

private def box18909_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram70_left.bind (run row18909Orientation.signs 32 0x985398628532823182969853854186318143617254324321729642962196649563957293925364726532769142512130321042962196729392536472617276914251213032107296429621967293925321303210219661956493925365325491539121303210))).map Grid.toRows)
private def box18909_7_gram71_run0 : Option (Grid 12) := box18909_7_gram71_run0Rows.map Grid.ofRows
private theorem box18909_7_gram71_run0_eq : (box18909_7_gram70_left.bind (run row18909Orientation.signs 32 0x985398628532823182969853854186318143617254324321729642962196649563957293925364726532769142512130321042962196729392536472617276914251213032107296429621967293925321303210219661956493925365325491539121303210)) = box18909_7_gram71_run0 := by decide +kernel

private def box18909_7_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram71_run0.bind (run row18909Orientation.signs 19 0x9853986285328231829698538541863181436172543243217296429621966495639572939253))).map Grid.toRows)
private def box18909_7_gram71_run32 : Option (Grid 12) := box18909_7_gram71_run32Rows.map Grid.ofRows
private theorem box18909_7_gram71_run32_eq : (box18909_7_gram71_run0.bind (run row18909Orientation.signs 19 0x9853986285328231829698538541863181436172543243217296429621966495639572939253)) = box18909_7_gram71_run32 := by decide +kernel

private theorem box18909_7_gram71_run : box18909_7_gram70_left.bind (run row18909Orientation.signs 51 0x985398628532823182969853854186318143617254324321729642962196649563957293925364726532769142512130321042962196729392536472617276914251213032107296429621967293925321303210219661956493925365325491539121303210) = box18909_7_gram71_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x985398628532823182969853854186318143617254324321729642962196649563957293925364726532769142512130321042962196729392536472617276914251213032107296429621967293925321303210219661956493925365325491539121303210 box18909_7_gram71_run0_eq (box18909_7_gram71_run32_eq)

def box18909_7_gram71 : Tree 12 := .close 51 0x985398628532823182969853854186318143617254324321729642962196649563957293925364726532769142512130321042962196729392536472617276914251213032107296429621967293925321303210219661956493925365325491539121303210
private theorem box18909_7_gram71_checked : box18909_7_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram71_run (by decide +kernel)

private def box18909_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram70_right.bind (run row18909Orientation.signs 32 0x91839853986285328132823182969853865385418143653254324321213032104296925321536472769142314380213032104296639572939253215364726172653276914051423150312130321042966493729392532153617276915491539121303210))).map Grid.toRows)
private def box18909_7_gram72_run0 : Option (Grid 12) := box18909_7_gram72_run0Rows.map Grid.ofRows
private theorem box18909_7_gram72_run0_eq : (box18909_7_gram70_right.bind (run row18909Orientation.signs 32 0x91839853986285328132823182969853865385418143653254324321213032104296925321536472769142314380213032104296639572939253215364726172653276914051423150312130321042966493729392532153617276915491539121303210)) = box18909_7_gram72_run0 := by decide +kernel

private def box18909_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram72_run0.bind (run row18909Orientation.signs 18 0x918398539862853281328231829698538653854181436532543243212130321042969253))).map Grid.toRows)
private def box18909_7_gram72_run32 : Option (Grid 12) := box18909_7_gram72_run32Rows.map Grid.ofRows
private theorem box18909_7_gram72_run32_eq : (box18909_7_gram72_run0.bind (run row18909Orientation.signs 18 0x918398539862853281328231829698538653854181436532543243212130321042969253)) = box18909_7_gram72_run32 := by decide +kernel

private theorem box18909_7_gram72_run : box18909_7_gram70_right.bind (run row18909Orientation.signs 50 0x91839853986285328132823182969853865385418143653254324321213032104296925321536472769142314380213032104296639572939253215364726172653276914051423150312130321042966493729392532153617276915491539121303210) = box18909_7_gram72_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x91839853986285328132823182969853865385418143653254324321213032104296925321536472769142314380213032104296639572939253215364726172653276914051423150312130321042966493729392532153617276915491539121303210 box18909_7_gram72_run0_eq (box18909_7_gram72_run32_eq)

def box18909_7_gram72 : Tree 12 := .close 50 0x91839853986285328132823182969853865385418143653254324321213032104296925321536472769142314380213032104296639572939253215364726172653276914051423150312130321042966493729392532153617276915491539121303210
private theorem box18909_7_gram72_checked : box18909_7_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram72_run (by decide +kernel)

def box18909_7_gram70 : Tree 12 := .split 22 0x6395619572932153615265323210769365936392639092536052729190515031502121303210925321535391 5 9 (43344030988856) box18909_7_gram71 box18909_7_gram72
private theorem box18909_7_gram70_checked : box18909_7_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram70_run box18909_7_gram70_left_eq box18909_7_gram70_right_eq box18909_7_gram71_checked box18909_7_gram72_checked

def box18909_7_gram62 : Tree 12 := .split 3 0x619474914391 3 9 (-79494596250138) box18909_7_gram63 box18909_7_gram70
private theorem box18909_7_gram62_checked : box18909_7_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram62_run box18909_7_gram62_left_eq box18909_7_gram62_right_eq box18909_7_gram63_checked box18909_7_gram70_checked

private def box18909_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram61_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_7_gram73_run0 : Option (Grid 12) := box18909_7_gram73_run0Rows.map Grid.ofRows
private theorem box18909_7_gram73_run0_eq : (box18909_7_gram61_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_7_gram73_run0 := by decide +kernel

private theorem box18909_7_gram73_run : box18909_7_gram61_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_7_gram73_run0 :=
  box18909_7_gram73_run0_eq

private def box18909_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram73_run0 0 0 3 9 (-79494596250138) false).map Grid.toRows)
private def box18909_7_gram73_left : Option (Grid 12) := box18909_7_gram73_leftRows.map Grid.ofRows
private theorem box18909_7_gram73_left_eq : splitChild? row18909Orientation.signs box18909_7_gram73_run0 0 0 3 9 (-79494596250138) false = box18909_7_gram73_left := by decide +kernel

private def box18909_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram73_run0 0 0 3 9 (-79494596250138) true).map Grid.toRows)
private def box18909_7_gram73_right : Option (Grid 12) := box18909_7_gram73_rightRows.map Grid.ofRows
private theorem box18909_7_gram73_right_eq : splitChild? row18909Orientation.signs box18909_7_gram73_run0 0 0 3 9 (-79494596250138) true = box18909_7_gram73_right := by decide +kernel

private def box18909_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram73_left.bind (run row18909Orientation.signs 16 0x9261925192313210219661956194645392536152653263976593539143916390))).map Grid.toRows)
private def box18909_7_gram74_run0 : Option (Grid 12) := box18909_7_gram74_run0Rows.map Grid.ofRows
private theorem box18909_7_gram74_run0_eq : (box18909_7_gram73_left.bind (run row18909Orientation.signs 16 0x9261925192313210219661956194645392536152653263976593539143916390)) = box18909_7_gram74_run0 := by decide +kernel

private theorem box18909_7_gram74_run : box18909_7_gram73_left.bind (run row18909Orientation.signs 16 0x9261925192313210219661956194645392536152653263976593539143916390) = box18909_7_gram74_run0 :=
  box18909_7_gram74_run0_eq

def box18909_7_gram74 : Tree 12 := .close 16 0x9261925192313210219661956194645392536152653263976593539143916390
private theorem box18909_7_gram74_checked : box18909_7_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram74_run (by decide +kernel)

private def box18909_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram73_right.bind (run row18909Orientation.signs 7 0x6052502121303210215353914391))).map Grid.toRows)
private def box18909_7_gram75_run0 : Option (Grid 12) := box18909_7_gram75_run0Rows.map Grid.ofRows
private theorem box18909_7_gram75_run0_eq : (box18909_7_gram73_right.bind (run row18909Orientation.signs 7 0x6052502121303210215353914391)) = box18909_7_gram75_run0 := by decide +kernel

private theorem box18909_7_gram75_run : box18909_7_gram73_right.bind (run row18909Orientation.signs 7 0x6052502121303210215353914391) = box18909_7_gram75_run0 :=
  box18909_7_gram75_run0_eq

private def box18909_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram75_run0 0 0 5 9 (43344030988856) false).map Grid.toRows)
private def box18909_7_gram75_left : Option (Grid 12) := box18909_7_gram75_leftRows.map Grid.ofRows
private theorem box18909_7_gram75_left_eq : splitChild? row18909Orientation.signs box18909_7_gram75_run0 0 0 5 9 (43344030988856) false = box18909_7_gram75_left := by decide +kernel

private def box18909_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram75_run0 0 0 5 9 (43344030988856) true).map Grid.toRows)
private def box18909_7_gram75_right : Option (Grid 12) := box18909_7_gram75_rightRows.map Grid.ofRows
private theorem box18909_7_gram75_right_eq : splitChild? row18909Orientation.signs box18909_7_gram75_run0 0 0 5 9 (43344030988856) true = box18909_7_gram75_right := by decide +kernel

private def box18909_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram75_left.bind (run row18909Orientation.signs 16 0x9165619464536152653263916194659364936392639032109253215353919051))).map Grid.toRows)
private def box18909_7_gram76_run0 : Option (Grid 12) := box18909_7_gram76_run0Rows.map Grid.ofRows
private theorem box18909_7_gram76_run0_eq : (box18909_7_gram75_left.bind (run row18909Orientation.signs 16 0x9165619464536152653263916194659364936392639032109253215353919051)) = box18909_7_gram76_run0 := by decide +kernel

private theorem box18909_7_gram76_run : box18909_7_gram75_left.bind (run row18909Orientation.signs 16 0x9165619464536152653263916194659364936392639032109253215353919051) = box18909_7_gram76_run0 :=
  box18909_7_gram76_run0_eq

def box18909_7_gram76 : Tree 12 := .close 16 0x9165619464536152653263916194659364936392639032109253215353919051
private theorem box18909_7_gram76_checked : box18909_7_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram76_run (by decide +kernel)

private def box18909_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram75_right.bind (run row18909Orientation.signs 13 0x3120219661956152653263916194659364936392639060929253))).map Grid.toRows)
private def box18909_7_gram77_run0 : Option (Grid 12) := box18909_7_gram77_run0Rows.map Grid.ofRows
private theorem box18909_7_gram77_run0_eq : (box18909_7_gram75_right.bind (run row18909Orientation.signs 13 0x3120219661956152653263916194659364936392639060929253)) = box18909_7_gram77_run0 := by decide +kernel

private theorem box18909_7_gram77_run : box18909_7_gram75_right.bind (run row18909Orientation.signs 13 0x3120219661956152653263916194659364936392639060929253) = box18909_7_gram77_run0 :=
  box18909_7_gram77_run0_eq

def box18909_7_gram77 : Tree 12 := .close 13 0x3120219661956152653263916194659364936392639060929253
private theorem box18909_7_gram77_checked : box18909_7_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram77_run (by decide +kernel)

def box18909_7_gram75 : Tree 12 := .split 7 0x6052502121303210215353914391 5 9 (43344030988856) box18909_7_gram76 box18909_7_gram77
private theorem box18909_7_gram75_checked : box18909_7_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram75_run box18909_7_gram75_left_eq box18909_7_gram75_right_eq box18909_7_gram76_checked box18909_7_gram77_checked

def box18909_7_gram73 : Tree 12 := .split 3 0x435154919051 3 9 (-79494596250138) box18909_7_gram74 box18909_7_gram75
private theorem box18909_7_gram73_checked : box18909_7_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram73_run box18909_7_gram73_left_eq box18909_7_gram73_right_eq box18909_7_gram74_checked box18909_7_gram75_checked

def box18909_7_gram61 : Tree 12 := .split 0 0x0 1 9 (51736125059987) box18909_7_gram62 box18909_7_gram73
private theorem box18909_7_gram61_checked : box18909_7_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram61_run box18909_7_gram61_left_eq box18909_7_gram61_right_eq box18909_7_gram62_checked box18909_7_gram73_checked

def box18909_7_gram43 : Tree 12 := .split 1 0x6397 5 9 (27445641140480) box18909_7_gram44 box18909_7_gram61
theorem box18909_7_gram43_checked : box18909_7_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram43_run box18909_7_gram43_left_eq box18909_7_gram43_right_eq box18909_7_gram44_checked box18909_7_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
