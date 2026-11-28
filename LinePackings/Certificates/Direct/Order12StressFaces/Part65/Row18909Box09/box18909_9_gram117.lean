module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram49_right.bind (run row18909Orientation.signs 1 0x4251))).map Grid.toRows)
private def box18909_9_gram117_run0 : Option (Grid 12) := box18909_9_gram117_run0Rows.map Grid.ofRows
private theorem box18909_9_gram117_run0_eq : (box18909_9_gram49_right.bind (run row18909Orientation.signs 1 0x4251)) = box18909_9_gram117_run0 := by decide +kernel

private theorem box18909_9_gram117_run : box18909_9_gram49_right.bind (run row18909Orientation.signs 1 0x4251) = box18909_9_gram117_run0 :=
  box18909_9_gram117_run0_eq

private def box18909_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram117_run0 0 0 5 9 (29479273548005) false).map Grid.toRows)
private def box18909_9_gram117_left : Option (Grid 12) := box18909_9_gram117_leftRows.map Grid.ofRows
private theorem box18909_9_gram117_left_eq : splitChild? row18909Orientation.signs box18909_9_gram117_run0 0 0 5 9 (29479273548005) false = box18909_9_gram117_left := by decide +kernel

private def box18909_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram117_run0 0 0 5 9 (29479273548005) true).map Grid.toRows)
private def box18909_9_gram117_right : Option (Grid 12) := box18909_9_gram117_rightRows.map Grid.ofRows
private theorem box18909_9_gram117_right_eq : splitChild? row18909Orientation.signs box18909_9_gram117_run0 0 0 5 9 (29479273548005) true = box18909_9_gram117_right := by decide +kernel

private def box18909_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram117_left.bind (run row18909Orientation.signs 5 0x50319253539191539351))).map Grid.toRows)
private def box18909_9_gram118_run0 : Option (Grid 12) := box18909_9_gram118_run0Rows.map Grid.ofRows
private theorem box18909_9_gram118_run0_eq : (box18909_9_gram117_left.bind (run row18909Orientation.signs 5 0x50319253539191539351)) = box18909_9_gram118_run0 := by decide +kernel

private theorem box18909_9_gram118_run : box18909_9_gram117_left.bind (run row18909Orientation.signs 5 0x50319253539191539351) = box18909_9_gram118_run0 :=
  box18909_9_gram118_run0_eq

private def box18909_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram118_run0 0 0 1 9 (105327607183096) false).map Grid.toRows)
private def box18909_9_gram118_left : Option (Grid 12) := box18909_9_gram118_leftRows.map Grid.ofRows
private theorem box18909_9_gram118_left_eq : splitChild? row18909Orientation.signs box18909_9_gram118_run0 0 0 1 9 (105327607183096) false = box18909_9_gram118_left := by decide +kernel

private def box18909_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram118_run0 0 0 1 9 (105327607183096) true).map Grid.toRows)
private def box18909_9_gram118_right : Option (Grid 12) := box18909_9_gram118_rightRows.map Grid.ofRows
private theorem box18909_9_gram118_right_eq : splitChild? row18909Orientation.signs box18909_9_gram118_run0 0 0 1 9 (105327607183096) true = box18909_9_gram118_right := by decide +kernel

private def box18909_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram118_left.bind (run row18909Orientation.signs 24 0x219661946493619392636352659163916594619465936493619363924351639021303210925321536092549153919051))).map Grid.toRows)
private def box18909_9_gram119_run0 : Option (Grid 12) := box18909_9_gram119_run0Rows.map Grid.ofRows
private theorem box18909_9_gram119_run0_eq : (box18909_9_gram118_left.bind (run row18909Orientation.signs 24 0x219661946493619392636352659163916594619465936493619363924351639021303210925321536092549153919051)) = box18909_9_gram119_run0 := by decide +kernel

private theorem box18909_9_gram119_run : box18909_9_gram118_left.bind (run row18909Orientation.signs 24 0x219661946493619392636352659163916594619465936493619363924351639021303210925321536092549153919051) = box18909_9_gram119_run0 :=
  box18909_9_gram119_run0_eq

def box18909_9_gram119 : Tree 12 := .close 24 0x219661946493619392636352659163916594619465936493619363924351639021303210925321536092549153919051
private theorem box18909_9_gram119_checked : box18909_9_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram118_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram119_run (by decide +kernel)

private def box18909_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram118_right.bind (run row18909Orientation.signs 2 0x95739351))).map Grid.toRows)
private def box18909_9_gram120_run0 : Option (Grid 12) := box18909_9_gram120_run0Rows.map Grid.ofRows
private theorem box18909_9_gram120_run0_eq : (box18909_9_gram118_right.bind (run row18909Orientation.signs 2 0x95739351)) = box18909_9_gram120_run0 := by decide +kernel

private theorem box18909_9_gram120_run : box18909_9_gram118_right.bind (run row18909Orientation.signs 2 0x95739351) = box18909_9_gram120_run0 :=
  box18909_9_gram120_run0_eq

def box18909_9_gram120 : Tree 12 := .close 2 0x95739351
private theorem box18909_9_gram120_checked : box18909_9_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram118_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram120_run (by decide +kernel)

def box18909_9_gram118 : Tree 12 := .split 5 0x50319253539191539351 1 9 (105327607183096) box18909_9_gram119 box18909_9_gram120
private theorem box18909_9_gram118_checked : box18909_9_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram118_run box18909_9_gram118_left_eq box18909_9_gram118_right_eq box18909_9_gram119_checked box18909_9_gram120_checked

private def box18909_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram117_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_9_gram121_run0 : Option (Grid 12) := box18909_9_gram121_run0Rows.map Grid.ofRows
private theorem box18909_9_gram121_run0_eq : (box18909_9_gram117_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_9_gram121_run0 := by decide +kernel

private theorem box18909_9_gram121_run : box18909_9_gram117_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_9_gram121_run0 :=
  box18909_9_gram121_run0_eq

private def box18909_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram121_run0 0 0 3 9 (-52565585357459) false).map Grid.toRows)
private def box18909_9_gram121_left : Option (Grid 12) := box18909_9_gram121_leftRows.map Grid.ofRows
private theorem box18909_9_gram121_left_eq : splitChild? row18909Orientation.signs box18909_9_gram121_run0 0 0 3 9 (-52565585357459) false = box18909_9_gram121_left := by decide +kernel

private def box18909_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram121_run0 0 0 3 9 (-52565585357459) true).map Grid.toRows)
private def box18909_9_gram121_right : Option (Grid 12) := box18909_9_gram121_rightRows.map Grid.ofRows
private theorem box18909_9_gram121_right_eq : splitChild? row18909Orientation.signs box18909_9_gram121_run0 0 0 3 9 (-52565585357459) true = box18909_9_gram121_right := by decide +kernel

private def box18909_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram121_left.bind (run row18909Orientation.signs 4 0x2153539191539351))).map Grid.toRows)
private def box18909_9_gram122_run0 : Option (Grid 12) := box18909_9_gram122_run0Rows.map Grid.ofRows
private theorem box18909_9_gram122_run0_eq : (box18909_9_gram121_left.bind (run row18909Orientation.signs 4 0x2153539191539351)) = box18909_9_gram122_run0 := by decide +kernel

private theorem box18909_9_gram122_run : box18909_9_gram121_left.bind (run row18909Orientation.signs 4 0x2153539191539351) = box18909_9_gram122_run0 :=
  box18909_9_gram122_run0_eq

private def box18909_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram122_run0 0 0 1 9 (107344350871495) false).map Grid.toRows)
private def box18909_9_gram122_left : Option (Grid 12) := box18909_9_gram122_leftRows.map Grid.ofRows
private theorem box18909_9_gram122_left_eq : splitChild? row18909Orientation.signs box18909_9_gram122_run0 0 0 1 9 (107344350871495) false = box18909_9_gram122_left := by decide +kernel

private def box18909_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram122_run0 0 0 1 9 (107344350871495) true).map Grid.toRows)
private def box18909_9_gram122_right : Option (Grid 12) := box18909_9_gram122_rightRows.map Grid.ofRows
private theorem box18909_9_gram122_right_eq : splitChild? row18909Orientation.signs box18909_9_gram122_run0 0 0 1 9 (107344350871495) true = box18909_9_gram122_right := by decide +kernel

private def box18909_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram122_left.bind (run row18909Orientation.signs 32 0x10656594619464536052653265916391619464936193639263903210925321536092935143519051543150312130321092532153549153914391903121303210))).map Grid.toRows)
private def box18909_9_gram123_run0 : Option (Grid 12) := box18909_9_gram123_run0Rows.map Grid.ofRows
private theorem box18909_9_gram123_run0_eq : (box18909_9_gram122_left.bind (run row18909Orientation.signs 32 0x10656594619464536052653265916391619464936193639263903210925321536092935143519051543150312130321092532153549153914391903121303210)) = box18909_9_gram123_run0 := by decide +kernel

private theorem box18909_9_gram123_run : box18909_9_gram122_left.bind (run row18909Orientation.signs 32 0x10656594619464536052653265916391619464936193639263903210925321536092935143519051543150312130321092532153549153914391903121303210) = box18909_9_gram123_run0 :=
  box18909_9_gram123_run0_eq

def box18909_9_gram123 : Tree 12 := .close 32 0x10656594619464536052653265916391619464936193639263903210925321536092935143519051543150312130321092532153549153914391903121303210
private theorem box18909_9_gram123_checked : box18909_9_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram122_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram123_run (by decide +kernel)

private def box18909_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram122_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_9_gram124_run0 : Option (Grid 12) := box18909_9_gram124_run0Rows.map Grid.ofRows
private theorem box18909_9_gram124_run0_eq : (box18909_9_gram122_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_9_gram124_run0 := by decide +kernel

private theorem box18909_9_gram124_run : box18909_9_gram122_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_9_gram124_run0 :=
  box18909_9_gram124_run0_eq

def box18909_9_gram124 : Tree 12 := .close 1 0x9531
private theorem box18909_9_gram124_checked : box18909_9_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram122_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram124_run (by decide +kernel)

def box18909_9_gram122 : Tree 12 := .split 4 0x2153539191539351 1 9 (107344350871495) box18909_9_gram123 box18909_9_gram124
private theorem box18909_9_gram122_checked : box18909_9_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram121_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram122_run box18909_9_gram122_left_eq box18909_9_gram122_right_eq box18909_9_gram123_checked box18909_9_gram124_checked

private def box18909_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram121_right.bind (run row18909Orientation.signs 5 0x91747495925375915491))).map Grid.toRows)
private def box18909_9_gram125_run0 : Option (Grid 12) := box18909_9_gram125_run0Rows.map Grid.ofRows
private theorem box18909_9_gram125_run0_eq : (box18909_9_gram121_right.bind (run row18909Orientation.signs 5 0x91747495925375915491)) = box18909_9_gram125_run0 := by decide +kernel

private theorem box18909_9_gram125_run : box18909_9_gram121_right.bind (run row18909Orientation.signs 5 0x91747495925375915491) = box18909_9_gram125_run0 :=
  box18909_9_gram125_run0_eq

private def box18909_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram125_run0 0 0 1 9 (108764166800542) false).map Grid.toRows)
private def box18909_9_gram125_left : Option (Grid 12) := box18909_9_gram125_leftRows.map Grid.ofRows
private theorem box18909_9_gram125_left_eq : splitChild? row18909Orientation.signs box18909_9_gram125_run0 0 0 1 9 (108764166800542) false = box18909_9_gram125_left := by decide +kernel

private def box18909_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram125_run0 0 0 1 9 (108764166800542) true).map Grid.toRows)
private def box18909_9_gram125_right : Option (Grid 12) := box18909_9_gram125_rightRows.map Grid.ofRows
private theorem box18909_9_gram125_right_eq : splitChild? row18909Orientation.signs box18909_9_gram125_run0 0 0 1 9 (108764166800542) true = box18909_9_gram125_right := by decide +kernel

private def box18909_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram125_left.bind (run row18909Orientation.signs 5 0x21303210215353919051))).map Grid.toRows)
private def box18909_9_gram126_run0 : Option (Grid 12) := box18909_9_gram126_run0Rows.map Grid.ofRows
private theorem box18909_9_gram126_run0_eq : (box18909_9_gram125_left.bind (run row18909Orientation.signs 5 0x21303210215353919051)) = box18909_9_gram126_run0 := by decide +kernel

private theorem box18909_9_gram126_run : box18909_9_gram125_left.bind (run row18909Orientation.signs 5 0x21303210215353919051) = box18909_9_gram126_run0 :=
  box18909_9_gram126_run0_eq

private def box18909_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram126_run0 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram126_left : Option (Grid 12) := box18909_9_gram126_leftRows.map Grid.ofRows
private theorem box18909_9_gram126_left_eq : splitChild? row18909Orientation.signs box18909_9_gram126_run0 0 0 5 9 (46267380036250) false = box18909_9_gram126_left := by decide +kernel

private def box18909_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram126_run0 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram126_right : Option (Grid 12) := box18909_9_gram126_rightRows.map Grid.ofRows
private theorem box18909_9_gram126_right_eq : splitChild? row18909Orientation.signs box18909_9_gram126_run0 0 0 5 9 (46267380036250) true = box18909_9_gram126_right := by decide +kernel

private def box18909_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram126_left.bind (run row18909Orientation.signs 19 0x1063635261526052653265916391619465936493619363925031639043959253609254915391))).map Grid.toRows)
private def box18909_9_gram127_run0 : Option (Grid 12) := box18909_9_gram127_run0Rows.map Grid.ofRows
private theorem box18909_9_gram127_run0_eq : (box18909_9_gram126_left.bind (run row18909Orientation.signs 19 0x1063635261526052653265916391619465936493619363925031639043959253609254915391)) = box18909_9_gram127_run0 := by decide +kernel

private theorem box18909_9_gram127_run : box18909_9_gram126_left.bind (run row18909Orientation.signs 19 0x1063635261526052653265916391619465936493619363925031639043959253609254915391) = box18909_9_gram127_run0 :=
  box18909_9_gram127_run0_eq

def box18909_9_gram127 : Tree 12 := .close 19 0x1063635261526052653265916391619465936493619363925031639043959253609254915391
private theorem box18909_9_gram127_checked : box18909_9_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram126_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram127_run (by decide +kernel)

private def box18909_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram126_right.bind (run row18909Orientation.signs 23 0x21966195916565946194645361526532659163916194649361936392639043956593925360925491905163903210))).map Grid.toRows)
private def box18909_9_gram128_run0 : Option (Grid 12) := box18909_9_gram128_run0Rows.map Grid.ofRows
private theorem box18909_9_gram128_run0_eq : (box18909_9_gram126_right.bind (run row18909Orientation.signs 23 0x21966195916565946194645361526532659163916194649361936392639043956593925360925491905163903210)) = box18909_9_gram128_run0 := by decide +kernel

private theorem box18909_9_gram128_run : box18909_9_gram126_right.bind (run row18909Orientation.signs 23 0x21966195916565946194645361526532659163916194649361936392639043956593925360925491905163903210) = box18909_9_gram128_run0 :=
  box18909_9_gram128_run0_eq

def box18909_9_gram128 : Tree 12 := .close 23 0x21966195916565946194645361526532659163916194649361936392639043956593925360925491905163903210
private theorem box18909_9_gram128_checked : box18909_9_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram126_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram128_run (by decide +kernel)

def box18909_9_gram126 : Tree 12 := .split 5 0x21303210215353919051 5 9 (46267380036250) box18909_9_gram127 box18909_9_gram128
private theorem box18909_9_gram126_checked : box18909_9_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram125_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram126_run box18909_9_gram126_left_eq box18909_9_gram126_right_eq box18909_9_gram127_checked box18909_9_gram128_checked

private def box18909_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram125_right.bind (run row18909Orientation.signs 30 0x543254914321213032104296219661949174649361939253639242316390213032107495439592532153905360927591549153919351905195319031))).map Grid.toRows)
private def box18909_9_gram129_run0 : Option (Grid 12) := box18909_9_gram129_run0Rows.map Grid.ofRows
private theorem box18909_9_gram129_run0_eq : (box18909_9_gram125_right.bind (run row18909Orientation.signs 30 0x543254914321213032104296219661949174649361939253639242316390213032107495439592532153905360927591549153919351905195319031)) = box18909_9_gram129_run0 := by decide +kernel

private theorem box18909_9_gram129_run : box18909_9_gram125_right.bind (run row18909Orientation.signs 30 0x543254914321213032104296219661949174649361939253639242316390213032107495439592532153905360927591549153919351905195319031) = box18909_9_gram129_run0 :=
  box18909_9_gram129_run0_eq

def box18909_9_gram129 : Tree 12 := .close 30 0x543254914321213032104296219661949174649361939253639242316390213032107495439592532153905360927591549153919351905195319031
private theorem box18909_9_gram129_checked : box18909_9_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram129_run (by decide +kernel)

def box18909_9_gram125 : Tree 12 := .split 5 0x91747495925375915491 1 9 (108764166800542) box18909_9_gram126 box18909_9_gram129
private theorem box18909_9_gram125_checked : box18909_9_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram121_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram125_run box18909_9_gram125_left_eq box18909_9_gram125_right_eq box18909_9_gram126_checked box18909_9_gram129_checked

def box18909_9_gram121 : Tree 12 := .split 1 0x9174 3 9 (-52565585357459) box18909_9_gram122 box18909_9_gram125
private theorem box18909_9_gram121_checked : box18909_9_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram117_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram121_run box18909_9_gram121_left_eq box18909_9_gram121_right_eq box18909_9_gram122_checked box18909_9_gram125_checked

def box18909_9_gram117 : Tree 12 := .split 1 0x4251 5 9 (29479273548005) box18909_9_gram118 box18909_9_gram121
theorem box18909_9_gram117_checked : box18909_9_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram117_run box18909_9_gram117_left_eq box18909_9_gram117_right_eq box18909_9_gram118_checked box18909_9_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
