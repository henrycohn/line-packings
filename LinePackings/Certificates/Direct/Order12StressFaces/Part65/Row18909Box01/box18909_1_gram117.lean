module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram91_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971))).map Grid.toRows)
private def box18909_1_gram117_run0 : Option (Grid 12) := box18909_1_gram117_run0Rows.map Grid.ofRows
private theorem box18909_1_gram117_run0_eq : (box18909_1_gram91_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971)) = box18909_1_gram117_run0 := by decide +kernel

private theorem box18909_1_gram117_run : box18909_1_gram91_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971) = box18909_1_gram117_run0 :=
  box18909_1_gram117_run0_eq

private def box18909_1_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram117_run0 0 0 3 9 (-62142239410325) false).map Grid.toRows)
private def box18909_1_gram117_left : Option (Grid 12) := box18909_1_gram117_leftRows.map Grid.ofRows
private theorem box18909_1_gram117_left_eq : splitChild? row18909Orientation.signs box18909_1_gram117_run0 0 0 3 9 (-62142239410325) false = box18909_1_gram117_left := by decide +kernel

private def box18909_1_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram117_run0 0 0 3 9 (-62142239410325) true).map Grid.toRows)
private def box18909_1_gram117_right : Option (Grid 12) := box18909_1_gram117_rightRows.map Grid.ofRows
private theorem box18909_1_gram117_right_eq : splitChild? row18909Orientation.signs box18909_1_gram117_run0 0 0 3 9 (-62142239410325) true = box18909_1_gram117_right := by decide +kernel

private def box18909_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram117_left.bind (run row18909Orientation.signs 2 0xa3976397))).map Grid.toRows)
private def box18909_1_gram118_run0 : Option (Grid 12) := box18909_1_gram118_run0Rows.map Grid.ofRows
private theorem box18909_1_gram118_run0_eq : (box18909_1_gram117_left.bind (run row18909Orientation.signs 2 0xa3976397)) = box18909_1_gram118_run0 := by decide +kernel

private theorem box18909_1_gram118_run : box18909_1_gram117_left.bind (run row18909Orientation.signs 2 0xa3976397) = box18909_1_gram118_run0 :=
  box18909_1_gram118_run0_eq

private def box18909_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram118_run0 0 0 5 9 (87496844437333) false).map Grid.toRows)
private def box18909_1_gram118_left : Option (Grid 12) := box18909_1_gram118_leftRows.map Grid.ofRows
private theorem box18909_1_gram118_left_eq : splitChild? row18909Orientation.signs box18909_1_gram118_run0 0 0 5 9 (87496844437333) false = box18909_1_gram118_left := by decide +kernel

private def box18909_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram118_run0 0 0 5 9 (87496844437333) true).map Grid.toRows)
private def box18909_1_gram118_right : Option (Grid 12) := box18909_1_gram118_rightRows.map Grid.ofRows
private theorem box18909_1_gram118_right_eq : splitChild? row18909Orientation.signs box18909_1_gram118_run0 0 0 5 9 (87496844437333) true = box18909_1_gram118_right := by decide +kernel

private def box18909_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram118_left.bind (run row18909Orientation.signs 2 0x85415491))).map Grid.toRows)
private def box18909_1_gram119_run0 : Option (Grid 12) := box18909_1_gram119_run0Rows.map Grid.ofRows
private theorem box18909_1_gram119_run0_eq : (box18909_1_gram118_left.bind (run row18909Orientation.signs 2 0x85415491)) = box18909_1_gram119_run0 := by decide +kernel

private theorem box18909_1_gram119_run : box18909_1_gram118_left.bind (run row18909Orientation.signs 2 0x85415491) = box18909_1_gram119_run0 :=
  box18909_1_gram119_run0_eq

private def box18909_1_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram119_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram119_left : Option (Grid 12) := box18909_1_gram119_leftRows.map Grid.ofRows
private theorem box18909_1_gram119_left_eq : splitChild? row18909Orientation.signs box18909_1_gram119_run0 0 0 1 9 (109096918923943) false = box18909_1_gram119_left := by decide +kernel

private def box18909_1_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram119_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram119_right : Option (Grid 12) := box18909_1_gram119_rightRows.map Grid.ofRows
private theorem box18909_1_gram119_right_eq : splitChild? row18909Orientation.signs box18909_1_gram119_run0 0 0 1 9 (109096918923943) true = box18909_1_gram119_right := by decide +kernel

private def box18909_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram119_left.bind (run row18909Orientation.signs 2 0x43919051))).map Grid.toRows)
private def box18909_1_gram120_run0 : Option (Grid 12) := box18909_1_gram120_run0Rows.map Grid.ofRows
private theorem box18909_1_gram120_run0_eq : (box18909_1_gram119_left.bind (run row18909Orientation.signs 2 0x43919051)) = box18909_1_gram120_run0 := by decide +kernel

private theorem box18909_1_gram120_run : box18909_1_gram119_left.bind (run row18909Orientation.signs 2 0x43919051) = box18909_1_gram120_run0 :=
  box18909_1_gram120_run0_eq

private def box18909_1_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram120_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram120_left : Option (Grid 12) := box18909_1_gram120_leftRows.map Grid.ofRows
private theorem box18909_1_gram120_left_eq : splitChild? row18909Orientation.signs box18909_1_gram120_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram120_left := by decide +kernel

private def box18909_1_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram120_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram120_right : Option (Grid 12) := box18909_1_gram120_rightRows.map Grid.ofRows
private theorem box18909_1_gram120_right_eq : splitChild? row18909Orientation.signs box18909_1_gram120_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram120_right := by decide +kernel

private def box18909_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram120_left.bind (run row18909Orientation.signs 14 0x91656594619464536152653254316390321063972153549153914391))).map Grid.toRows)
private def box18909_1_gram121_run0 : Option (Grid 12) := box18909_1_gram121_run0Rows.map Grid.ofRows
private theorem box18909_1_gram121_run0_eq : (box18909_1_gram120_left.bind (run row18909Orientation.signs 14 0x91656594619464536152653254316390321063972153549153914391)) = box18909_1_gram121_run0 := by decide +kernel

private theorem box18909_1_gram121_run : box18909_1_gram120_left.bind (run row18909Orientation.signs 14 0x91656594619464536152653254316390321063972153549153914391) = box18909_1_gram121_run0 :=
  box18909_1_gram121_run0_eq

def box18909_1_gram121 : Tree 12 := .close 14 0x91656594619464536152653254316390321063972153549153914391
private theorem box18909_1_gram121_checked : box18909_1_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram120_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram121_run (by decide +kernel)

private def box18909_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram120_right.bind (run row18909Orientation.signs 2 0x53916390))).map Grid.toRows)
private def box18909_1_gram122_run0 : Option (Grid 12) := box18909_1_gram122_run0Rows.map Grid.ofRows
private theorem box18909_1_gram122_run0_eq : (box18909_1_gram120_right.bind (run row18909Orientation.signs 2 0x53916390)) = box18909_1_gram122_run0 := by decide +kernel

private theorem box18909_1_gram122_run : box18909_1_gram120_right.bind (run row18909Orientation.signs 2 0x53916390) = box18909_1_gram122_run0 :=
  box18909_1_gram122_run0_eq

private def box18909_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram122_run0 0 0 5 9 (67991859351492) false).map Grid.toRows)
private def box18909_1_gram122_left : Option (Grid 12) := box18909_1_gram122_leftRows.map Grid.ofRows
private theorem box18909_1_gram122_left_eq : splitChild? row18909Orientation.signs box18909_1_gram122_run0 0 0 5 9 (67991859351492) false = box18909_1_gram122_left := by decide +kernel

private def box18909_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram122_run0 0 0 5 9 (67991859351492) true).map Grid.toRows)
private def box18909_1_gram122_right : Option (Grid 12) := box18909_1_gram122_rightRows.map Grid.ofRows
private theorem box18909_1_gram122_right_eq : splitChild? row18909Orientation.signs box18909_1_gram122_run0 0 0 5 9 (67991859351492) true = box18909_1_gram122_right := by decide +kernel

private def box18909_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram122_left.bind (run row18909Orientation.signs 21 0x542121305420321042962196619464539253425361526532423150314031321043956593215354915391))).map Grid.toRows)
private def box18909_1_gram123_run0 : Option (Grid 12) := box18909_1_gram123_run0Rows.map Grid.ofRows
private theorem box18909_1_gram123_run0_eq : (box18909_1_gram122_left.bind (run row18909Orientation.signs 21 0x542121305420321042962196619464539253425361526532423150314031321043956593215354915391)) = box18909_1_gram123_run0 := by decide +kernel

private theorem box18909_1_gram123_run : box18909_1_gram122_left.bind (run row18909Orientation.signs 21 0x542121305420321042962196619464539253425361526532423150314031321043956593215354915391) = box18909_1_gram123_run0 :=
  box18909_1_gram123_run0_eq

def box18909_1_gram123 : Tree 12 := .close 21 0x542121305420321042962196619464539253425361526532423150314031321043956593215354915391
private theorem box18909_1_gram123_checked : box18909_1_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram122_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram123_run (by decide +kernel)

private def box18909_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram122_right.bind (run row18909Orientation.signs 18 0x615265326591639121303210219663956194645361526532435163906593925354919051))).map Grid.toRows)
private def box18909_1_gram124_run0 : Option (Grid 12) := box18909_1_gram124_run0Rows.map Grid.ofRows
private theorem box18909_1_gram124_run0_eq : (box18909_1_gram122_right.bind (run row18909Orientation.signs 18 0x615265326591639121303210219663956194645361526532435163906593925354919051)) = box18909_1_gram124_run0 := by decide +kernel

private theorem box18909_1_gram124_run : box18909_1_gram122_right.bind (run row18909Orientation.signs 18 0x615265326591639121303210219663956194645361526532435163906593925354919051) = box18909_1_gram124_run0 :=
  box18909_1_gram124_run0_eq

def box18909_1_gram124 : Tree 12 := .close 18 0x615265326591639121303210219663956194645361526532435163906593925354919051
private theorem box18909_1_gram124_checked : box18909_1_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram124_run (by decide +kernel)

def box18909_1_gram122 : Tree 12 := .split 2 0x53916390 5 9 (67991859351492) box18909_1_gram123 box18909_1_gram124
private theorem box18909_1_gram122_checked : box18909_1_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram120_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram122_run box18909_1_gram122_left_eq box18909_1_gram122_right_eq box18909_1_gram123_checked box18909_1_gram124_checked

def box18909_1_gram120 : Tree 12 := .split 2 0x43919051 3 9 (-85872992000668) box18909_1_gram121 box18909_1_gram122
private theorem box18909_1_gram120_checked : box18909_1_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram119_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram120_run box18909_1_gram120_left_eq box18909_1_gram120_right_eq box18909_1_gram121_checked box18909_1_gram122_checked

private def box18909_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram119_right.bind (run row18909Orientation.signs 19 0x9541543143a8a397a895a4954395a9758594985485937593759154915391a971935198319531))).map Grid.toRows)
private def box18909_1_gram125_run0 : Option (Grid 12) := box18909_1_gram125_run0Rows.map Grid.ofRows
private theorem box18909_1_gram125_run0_eq : (box18909_1_gram119_right.bind (run row18909Orientation.signs 19 0x9541543143a8a397a895a4954395a9758594985485937593759154915391a971935198319531)) = box18909_1_gram125_run0 := by decide +kernel

private theorem box18909_1_gram125_run : box18909_1_gram119_right.bind (run row18909Orientation.signs 19 0x9541543143a8a397a895a4954395a9758594985485937593759154915391a971935198319531) = box18909_1_gram125_run0 :=
  box18909_1_gram125_run0_eq

def box18909_1_gram125 : Tree 12 := .close 19 0x9541543143a8a397a895a4954395a9758594985485937593759154915391a971935198319531
private theorem box18909_1_gram125_checked : box18909_1_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram119_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram125_run (by decide +kernel)

def box18909_1_gram119 : Tree 12 := .split 2 0x85415491 1 9 (109096918923943) box18909_1_gram120 box18909_1_gram125
private theorem box18909_1_gram119_checked : box18909_1_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram118_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram119_run box18909_1_gram119_left_eq box18909_1_gram119_right_eq box18909_1_gram120_checked box18909_1_gram125_checked

private theorem box18909_1_gram126_run : box18909_1_gram118_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram118_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram118_right

private def box18909_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram118_right 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram126_left : Option (Grid 12) := box18909_1_gram126_leftRows.map Grid.ofRows
private theorem box18909_1_gram126_left_eq : splitChild? row18909Orientation.signs box18909_1_gram118_right 0 0 1 9 (109096918923943) false = box18909_1_gram126_left := by decide +kernel

private def box18909_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram118_right 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram126_right : Option (Grid 12) := box18909_1_gram126_rightRows.map Grid.ofRows
private theorem box18909_1_gram126_right_eq : splitChild? row18909Orientation.signs box18909_1_gram118_right 0 0 1 9 (109096918923943) true = box18909_1_gram126_right := by decide +kernel

private def box18909_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram126_left.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a1957491549143919051))).map Grid.toRows)
private def box18909_1_gram127_run0 : Option (Grid 12) := box18909_1_gram127_run0Rows.map Grid.ofRows
private theorem box18909_1_gram127_run0_eq : (box18909_1_gram126_left.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a1957491549143919051)) = box18909_1_gram127_run0 := by decide +kernel

private theorem box18909_1_gram127_run : box18909_1_gram126_left.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a1957491549143919051) = box18909_1_gram127_run0 :=
  box18909_1_gram127_run0_eq

private def box18909_1_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram127_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram127_left : Option (Grid 12) := box18909_1_gram127_leftRows.map Grid.ofRows
private theorem box18909_1_gram127_left_eq : splitChild? row18909Orientation.signs box18909_1_gram127_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram127_left := by decide +kernel

private def box18909_1_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram127_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram127_right : Option (Grid 12) := box18909_1_gram127_rightRows.map Grid.ofRows
private theorem box18909_1_gram127_right_eq : splitChild? row18909Orientation.signs box18909_1_gram127_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram127_right := by decide +kernel

private def box18909_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram127_left.bind (run row18909Orientation.signs 32 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a9736453a352a05260526391a2716051502172a5a1956194a2937293645392537253425321536152653275a1a9716390a3976397a395a195759370934391a9719031))).map Grid.toRows)
private def box18909_1_gram128_run0 : Option (Grid 12) := box18909_1_gram128_run0Rows.map Grid.ofRows
private theorem box18909_1_gram128_run0_eq : (box18909_1_gram127_left.bind (run row18909Orientation.signs 32 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a9736453a352a05260526391a2716051502172a5a1956194a2937293645392537253425321536152653275a1a9716390a3976397a395a195759370934391a9719031)) = box18909_1_gram128_run0 := by decide +kernel

private def box18909_1_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram128_run0.bind (run row18909Orientation.signs 32 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a973))).map Grid.toRows)
private def box18909_1_gram128_run32 : Option (Grid 12) := box18909_1_gram128_run32Rows.map Grid.ofRows
private theorem box18909_1_gram128_run32_eq : (box18909_1_gram128_run0.bind (run row18909Orientation.signs 32 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a973)) = box18909_1_gram128_run32 := by decide +kernel

private def box18909_1_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram128_run32.bind (run row18909Orientation.signs 32 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130))).map Grid.toRows)
private def box18909_1_gram128_run64 : Option (Grid 12) := box18909_1_gram128_run64Rows.map Grid.ofRows
private theorem box18909_1_gram128_run64_eq : (box18909_1_gram128_run32.bind (run row18909Orientation.signs 32 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130)) = box18909_1_gram128_run64 := by decide +kernel

private def box18909_1_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram128_run64.bind (run row18909Orientation.signs 7 0x9241213032104296219692a56194))).map Grid.toRows)
private def box18909_1_gram128_run96 : Option (Grid 12) := box18909_1_gram128_run96Rows.map Grid.ofRows
private theorem box18909_1_gram128_run96_eq : (box18909_1_gram128_run64.bind (run row18909Orientation.signs 7 0x9241213032104296219692a56194)) = box18909_1_gram128_run96 := by decide +kernel

private theorem box18909_1_gram128_run : box18909_1_gram127_left.bind (run row18909Orientation.signs 103 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a9736453a352a05260526391a2716051502172a5a1956194a2937293645392537253425321536152653275a1a9716390a3976397a395a195759370934391a9719031) = box18909_1_gram128_run96 :=
  run_from_eq row18909Orientation.signs 32 71 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a9736453a352a05260526391a2716051502172a5a1956194a2937293645392537253425321536152653275a1a9716390a3976397a395a195759370934391a9719031 box18909_1_gram128_run0_eq (run_from_eq row18909Orientation.signs 32 39 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a973 box18909_1_gram128_run32_eq (run_from_eq row18909Orientation.signs 32 7 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130 box18909_1_gram128_run64_eq (box18909_1_gram128_run96_eq)))

def box18909_1_gram128 : Tree 12 := .close 103 0x9241213032104296219692a561942194a9736152653264719261762163902130a3103210429692a572a5a19561947593a97321536152a0526052653275a176916471a271a0716071503163902130a3103210539772a5a19561947293a97364539253a3526152a0526052653275a170a176916391a271a0716051502163902130321072a5a19561947693a093a9736453a352a05260526391a2716051502172a5a1956194a2937293645392537253425321536152653275a1a9716390a3976397a395a195759370934391a9719031
private theorem box18909_1_gram128_checked : box18909_1_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram127_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram128_run (by decide +kernel)

private def box18909_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram127_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a19565937193a9716390))).map Grid.toRows)
private def box18909_1_gram129_run0 : Option (Grid 12) := box18909_1_gram129_run0Rows.map Grid.ofRows
private theorem box18909_1_gram129_run0_eq : (box18909_1_gram127_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a19565937193a9716390)) = box18909_1_gram129_run0 := by decide +kernel

private theorem box18909_1_gram129_run : box18909_1_gram127_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a19565937193a9716390) = box18909_1_gram129_run0 :=
  box18909_1_gram129_run0_eq

private def box18909_1_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram129_run0 0 0 5 9 (107001829523174) false).map Grid.toRows)
private def box18909_1_gram129_left : Option (Grid 12) := box18909_1_gram129_leftRows.map Grid.ofRows
private theorem box18909_1_gram129_left_eq : splitChild? row18909Orientation.signs box18909_1_gram129_run0 0 0 5 9 (107001829523174) false = box18909_1_gram129_left := by decide +kernel

private def box18909_1_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram129_run0 0 0 5 9 (107001829523174) true).map Grid.toRows)
private def box18909_1_gram129_right : Option (Grid 12) := box18909_1_gram129_rightRows.map Grid.ofRows
private theorem box18909_1_gram129_right_eq : splitChild? row18909Orientation.signs box18909_1_gram129_run0 0 0 5 9 (107001829523174) true = box18909_1_gram129_right := by decide +kernel

private def box18909_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram129_left.bind (run row18909Orientation.signs 22 0x5431542143212130321042962196619561946453615265326391619464536532423163904395925354919051))).map Grid.toRows)
private def box18909_1_gram130_run0 : Option (Grid 12) := box18909_1_gram130_run0Rows.map Grid.ofRows
private theorem box18909_1_gram130_run0_eq : (box18909_1_gram129_left.bind (run row18909Orientation.signs 22 0x5431542143212130321042962196619561946453615265326391619464536532423163904395925354919051)) = box18909_1_gram130_run0 := by decide +kernel

private theorem box18909_1_gram130_run : box18909_1_gram129_left.bind (run row18909Orientation.signs 22 0x5431542143212130321042962196619561946453615265326391619464536532423163904395925354919051) = box18909_1_gram130_run0 :=
  box18909_1_gram130_run0_eq

def box18909_1_gram130 : Tree 12 := .close 22 0x5431542143212130321042962196619561946453615265326391619464536532423163904395925354919051
private theorem box18909_1_gram130_checked : box18909_1_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram129_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram130_run (by decide +kernel)

private def box18909_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram129_right.bind (run row18909Orientation.signs 32 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a1956194729370936453925321536052653275a1a971a271a9519051503140315397a1957293a09375a14391a9717251a0516390a495a39563954395a195759392535491a9719051))).map Grid.toRows)
private def box18909_1_gram131_run0 : Option (Grid 12) := box18909_1_gram131_run0Rows.map Grid.ofRows
private theorem box18909_1_gram131_run0_eq : (box18909_1_gram129_right.bind (run row18909Orientation.signs 32 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a1956194729370936453925321536052653275a1a971a271a9519051503140315397a1957293a09375a14391a9717251a0516390a495a39563954395a195759392535491a9719051)) = box18909_1_gram131_run0 := by decide +kernel

private def box18909_1_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram131_run0.bind (run row18909Orientation.signs 32 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a195619472937093))).map Grid.toRows)
private def box18909_1_gram131_run32 : Option (Grid 12) := box18909_1_gram131_run32Rows.map Grid.ofRows
private theorem box18909_1_gram131_run32_eq : (box18909_1_gram131_run0.bind (run row18909Orientation.signs 32 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a195619472937093)) = box18909_1_gram131_run32 := by decide +kernel

private def box18909_1_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram131_run32.bind (run row18909Orientation.signs 25 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a4916391))).map Grid.toRows)
private def box18909_1_gram131_run64 : Option (Grid 12) := box18909_1_gram131_run64Rows.map Grid.ofRows
private theorem box18909_1_gram131_run64_eq : (box18909_1_gram131_run32.bind (run row18909Orientation.signs 25 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a4916391)) = box18909_1_gram131_run64 := by decide +kernel

private theorem box18909_1_gram131_run : box18909_1_gram129_right.bind (run row18909Orientation.signs 89 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a1956194729370936453925321536052653275a1a971a271a9519051503140315397a1957293a09375a14391a9717251a0516390a495a39563954395a195759392535491a9719051) = box18909_1_gram131_run64 :=
  run_from_eq row18909Orientation.signs 32 57 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a1956194729370936453925321536052653275a1a971a271a9519051503140315397a1957293a09375a14391a9717251a0516390a495a39563954395a195759392535491a9719051 box18909_1_gram131_run0_eq (run_from_eq row18909Orientation.signs 32 25 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a195619472937093 box18909_1_gram131_run32_eq (box18909_1_gram131_run64_eq))

def box18909_1_gram131 : Tree 12 := .close 89 0x60526042504254326591429192414231603140316321432150212130321042962196619492536152653264a1a691a49163916390a480a840213032105397a1956194645321536152a0526052653275a1a4916391a971a271a071a95190515031639021303210539772a5a1956194729370936453925321536052653275a1a971a271a9519051503140315397a1957293a09375a14391a9717251a0516390a495a39563954395a195759392535491a9719051
private theorem box18909_1_gram131_checked : box18909_1_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram129_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram131_run (by decide +kernel)

def box18909_1_gram129 : Tree 12 := .split 9 0xa195a971a195a971a19565937193a9716390 5 9 (107001829523174) box18909_1_gram130 box18909_1_gram131
private theorem box18909_1_gram129_checked : box18909_1_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram127_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram129_run box18909_1_gram129_left_eq box18909_1_gram129_right_eq box18909_1_gram130_checked box18909_1_gram131_checked

def box18909_1_gram127 : Tree 12 := .split 11 0xa195a971a195a971a195a971a1957491549143919051 3 9 (-85872992000668) box18909_1_gram128 box18909_1_gram129
private theorem box18909_1_gram127_checked : box18909_1_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram126_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram127_run box18909_1_gram127_left_eq box18909_1_gram127_right_eq box18909_1_gram128_checked box18909_1_gram129_checked

private def box18909_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram126_right.bind (run row18909Orientation.signs 32 0x9241213032104296219492639253425363916390213064203210429661942194609492536052647193519051605153415431903150314031213032104296619491747693645392534253215361526532769174915491639143919351435153416390321061949174645360526532749154916391439193519051534154319031502163902130321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031))).map Grid.toRows)
private def box18909_1_gram132_run0 : Option (Grid 12) := box18909_1_gram132_run0Rows.map Grid.ofRows
private theorem box18909_1_gram132_run0_eq : (box18909_1_gram126_right.bind (run row18909Orientation.signs 32 0x9241213032104296219492639253425363916390213064203210429661942194609492536052647193519051605153415431903150314031213032104296619491747693645392534253215361526532769174915491639143919351435153416390321061949174645360526532749154916391439193519051534154319031502163902130321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031)) = box18909_1_gram132_run0 := by decide +kernel

private def box18909_1_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram132_run0.bind (run row18909Orientation.signs 32 0x92412130321042962194926392534253639163902130642032104296619421946094925360526471935190516051534154319031503140312130321042966194917476936453925342532153615265327691749154916391439193514351534163903210619491746453605265327491549163914391935190515341))).map Grid.toRows)
private def box18909_1_gram132_run32 : Option (Grid 12) := box18909_1_gram132_run32Rows.map Grid.ofRows
private theorem box18909_1_gram132_run32_eq : (box18909_1_gram132_run0.bind (run row18909Orientation.signs 32 0x92412130321042962194926392534253639163902130642032104296619421946094925360526471935190516051534154319031503140312130321042966194917476936453925342532153615265327691749154916391439193514351534163903210619491746453605265327491549163914391935190515341)) = box18909_1_gram132_run32 := by decide +kernel

private def box18909_1_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram132_run32.bind (run row18909Orientation.signs 30 0x924121303210429621949263925342536391639021306420321042966194219460949253605264719351905160515341543190315031403121303210))).map Grid.toRows)
private def box18909_1_gram132_run64 : Option (Grid 12) := box18909_1_gram132_run64Rows.map Grid.ofRows
private theorem box18909_1_gram132_run64_eq : (box18909_1_gram132_run32.bind (run row18909Orientation.signs 30 0x924121303210429621949263925342536391639021306420321042966194219460949253605264719351905160515341543190315031403121303210)) = box18909_1_gram132_run64 := by decide +kernel

private theorem box18909_1_gram132_run : box18909_1_gram126_right.bind (run row18909Orientation.signs 94 0x9241213032104296219492639253425363916390213064203210429661942194609492536052647193519051605153415431903150314031213032104296619491747693645392534253215361526532769174915491639143919351435153416390321061949174645360526532749154916391439193519051534154319031502163902130321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031) = box18909_1_gram132_run64 :=
  run_from_eq row18909Orientation.signs 32 62 0x9241213032104296219492639253425363916390213064203210429661942194609492536052647193519051605153415431903150314031213032104296619491747693645392534253215361526532769174915491639143919351435153416390321061949174645360526532749154916391439193519051534154319031502163902130321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031 box18909_1_gram132_run0_eq (run_from_eq row18909Orientation.signs 32 30 0x92412130321042962194926392534253639163902130642032104296619421946094925360526471935190516051534154319031503140312130321042966194917476936453925342532153615265327691749154916391439193514351534163903210619491746453605265327491549163914391935190515341 box18909_1_gram132_run32_eq (box18909_1_gram132_run64_eq))

def box18909_1_gram132 : Tree 12 := .close 94 0x9241213032104296219492639253425363916390213064203210429661942194609492536052647193519051605153415431903150314031213032104296619491747693645392534253215361526532769174915491639143919351435153416390321061949174645360526532749154916391439193519051534154319031502163902130321061949174645321536532749154916391439193514351905153415431903163906594719461949174749154914391935190519031
private theorem box18909_1_gram132_checked : box18909_1_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram126_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram132_run (by decide +kernel)

def box18909_1_gram126 : Tree 12 := .split 0 0x0 1 9 (109096918923943) box18909_1_gram127 box18909_1_gram132
private theorem box18909_1_gram126_checked : box18909_1_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram118_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram126_run box18909_1_gram126_left_eq box18909_1_gram126_right_eq box18909_1_gram127_checked box18909_1_gram132_checked

def box18909_1_gram118 : Tree 12 := .split 2 0xa3976397 5 9 (87496844437333) box18909_1_gram119 box18909_1_gram126
private theorem box18909_1_gram118_checked : box18909_1_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram117_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram118_run box18909_1_gram118_left_eq box18909_1_gram118_right_eq box18909_1_gram119_checked box18909_1_gram126_checked

private theorem box18909_1_gram133_run : box18909_1_gram117_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram117_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram117_right

private def box18909_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram117_right 0 0 5 9 (87496844437333) false).map Grid.toRows)
private def box18909_1_gram133_left : Option (Grid 12) := box18909_1_gram133_leftRows.map Grid.ofRows
private theorem box18909_1_gram133_left_eq : splitChild? row18909Orientation.signs box18909_1_gram117_right 0 0 5 9 (87496844437333) false = box18909_1_gram133_left := by decide +kernel

private def box18909_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram117_right 0 0 5 9 (87496844437333) true).map Grid.toRows)
private def box18909_1_gram133_right : Option (Grid 12) := box18909_1_gram133_rightRows.map Grid.ofRows
private theorem box18909_1_gram133_right_eq : splitChild? row18909Orientation.signs box18909_1_gram117_right 0 0 5 9 (87496844437333) true = box18909_1_gram133_right := by decide +kernel

private def box18909_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram133_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_1_gram134_run0 : Option (Grid 12) := box18909_1_gram134_run0Rows.map Grid.ofRows
private theorem box18909_1_gram134_run0_eq : (box18909_1_gram133_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_1_gram134_run0 := by decide +kernel

private theorem box18909_1_gram134_run : box18909_1_gram133_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_1_gram134_run0 :=
  box18909_1_gram134_run0_eq

private def box18909_1_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram134_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram134_left : Option (Grid 12) := box18909_1_gram134_leftRows.map Grid.ofRows
private theorem box18909_1_gram134_left_eq : splitChild? row18909Orientation.signs box18909_1_gram134_run0 0 0 1 9 (109096918923943) false = box18909_1_gram134_left := by decide +kernel

private def box18909_1_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram134_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram134_right : Option (Grid 12) := box18909_1_gram134_rightRows.map Grid.ofRows
private theorem box18909_1_gram134_right_eq : splitChild? row18909Orientation.signs box18909_1_gram134_run0 0 0 1 9 (109096918923943) true = box18909_1_gram134_right := by decide +kernel

private def box18909_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram134_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_1_gram135_run0 : Option (Grid 12) := box18909_1_gram135_run0Rows.map Grid.ofRows
private theorem box18909_1_gram135_run0_eq : (box18909_1_gram134_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_1_gram135_run0 := by decide +kernel

private theorem box18909_1_gram135_run : box18909_1_gram134_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_1_gram135_run0 :=
  box18909_1_gram135_run0_eq

private def box18909_1_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram135_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram135_left : Option (Grid 12) := box18909_1_gram135_leftRows.map Grid.ofRows
private theorem box18909_1_gram135_left_eq : splitChild? row18909Orientation.signs box18909_1_gram135_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram135_left := by decide +kernel

private def box18909_1_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram135_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram135_right : Option (Grid 12) := box18909_1_gram135_rightRows.map Grid.ofRows
private theorem box18909_1_gram135_right_eq : splitChild? row18909Orientation.signs box18909_1_gram135_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram135_right := by decide +kernel

private def box18909_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram135_left.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_1_gram136_run0 : Option (Grid 12) := box18909_1_gram136_run0Rows.map Grid.ofRows
private theorem box18909_1_gram136_run0_eq : (box18909_1_gram135_left.bind (run row18909Orientation.signs 1 0x9253)) = box18909_1_gram136_run0 := by decide +kernel

private theorem box18909_1_gram136_run : box18909_1_gram135_left.bind (run row18909Orientation.signs 1 0x9253) = box18909_1_gram136_run0 :=
  box18909_1_gram136_run0_eq

private def box18909_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram136_run0 0 0 5 9 (67991859351492) false).map Grid.toRows)
private def box18909_1_gram136_left : Option (Grid 12) := box18909_1_gram136_leftRows.map Grid.ofRows
private theorem box18909_1_gram136_left_eq : splitChild? row18909Orientation.signs box18909_1_gram136_run0 0 0 5 9 (67991859351492) false = box18909_1_gram136_left := by decide +kernel

private def box18909_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram136_run0 0 0 5 9 (67991859351492) true).map Grid.toRows)
private def box18909_1_gram136_right : Option (Grid 12) := box18909_1_gram136_rightRows.map Grid.ofRows
private theorem box18909_1_gram136_right_eq : splitChild? row18909Orientation.signs box18909_1_gram136_run0 0 0 5 9 (67991859351492) true = box18909_1_gram136_right := by decide +kernel

private def box18909_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram136_left.bind (run row18909Orientation.signs 20 0x54315421432121303210429621966194649361939253639242316390321043959253215354915391))).map Grid.toRows)
private def box18909_1_gram137_run0 : Option (Grid 12) := box18909_1_gram137_run0Rows.map Grid.ofRows
private theorem box18909_1_gram137_run0_eq : (box18909_1_gram136_left.bind (run row18909Orientation.signs 20 0x54315421432121303210429621966194649361939253639242316390321043959253215354915391)) = box18909_1_gram137_run0 := by decide +kernel

private theorem box18909_1_gram137_run : box18909_1_gram136_left.bind (run row18909Orientation.signs 20 0x54315421432121303210429621966194649361939253639242316390321043959253215354915391) = box18909_1_gram137_run0 :=
  box18909_1_gram137_run0_eq

def box18909_1_gram137 : Tree 12 := .close 20 0x54315421432121303210429621966194649361939253639242316390321043959253215354915391
private theorem box18909_1_gram137_checked : box18909_1_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram136_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram137_run (by decide +kernel)

private def box18909_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram136_right.bind (run row18909Orientation.signs 18 0x543253413241432121303210429621966194649361936392423163904395925360925491))).map Grid.toRows)
private def box18909_1_gram138_run0 : Option (Grid 12) := box18909_1_gram138_run0Rows.map Grid.ofRows
private theorem box18909_1_gram138_run0_eq : (box18909_1_gram136_right.bind (run row18909Orientation.signs 18 0x543253413241432121303210429621966194649361936392423163904395925360925491)) = box18909_1_gram138_run0 := by decide +kernel

private theorem box18909_1_gram138_run : box18909_1_gram136_right.bind (run row18909Orientation.signs 18 0x543253413241432121303210429621966194649361936392423163904395925360925491) = box18909_1_gram138_run0 :=
  box18909_1_gram138_run0_eq

def box18909_1_gram138 : Tree 12 := .close 18 0x543253413241432121303210429621966194649361936392423163904395925360925491
private theorem box18909_1_gram138_checked : box18909_1_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram136_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram138_run (by decide +kernel)

def box18909_1_gram136 : Tree 12 := .split 1 0x9253 5 9 (67991859351492) box18909_1_gram137 box18909_1_gram138
private theorem box18909_1_gram136_checked : box18909_1_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram135_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram136_run box18909_1_gram136_left_eq box18909_1_gram136_right_eq box18909_1_gram137_checked box18909_1_gram138_checked

private def box18909_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram135_right.bind (run row18909Orientation.signs 19 0x4321213032104296219692636453615265326391619465936493639263906092423192534391))).map Grid.toRows)
private def box18909_1_gram139_run0 : Option (Grid 12) := box18909_1_gram139_run0Rows.map Grid.ofRows
private theorem box18909_1_gram139_run0_eq : (box18909_1_gram135_right.bind (run row18909Orientation.signs 19 0x4321213032104296219692636453615265326391619465936493639263906092423192534391)) = box18909_1_gram139_run0 := by decide +kernel

private theorem box18909_1_gram139_run : box18909_1_gram135_right.bind (run row18909Orientation.signs 19 0x4321213032104296219692636453615265326391619465936493639263906092423192534391) = box18909_1_gram139_run0 :=
  box18909_1_gram139_run0_eq

def box18909_1_gram139 : Tree 12 := .close 19 0x4321213032104296219692636453615265326391619465936493639263906092423192534391
private theorem box18909_1_gram139_checked : box18909_1_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram135_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram139_run (by decide +kernel)

def box18909_1_gram135 : Tree 12 := .split 1 0x9051 3 9 (-38411486819983) box18909_1_gram136 box18909_1_gram139
private theorem box18909_1_gram135_checked : box18909_1_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram134_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram135_run box18909_1_gram135_left_eq box18909_1_gram135_right_eq box18909_1_gram136_checked box18909_1_gram139_checked

private def box18909_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram134_right.bind (run row18909Orientation.signs 9 0x917492532153749154915391719491747491))).map Grid.toRows)
private def box18909_1_gram140_run0 : Option (Grid 12) := box18909_1_gram140_run0Rows.map Grid.ofRows
private theorem box18909_1_gram140_run0_eq : (box18909_1_gram134_right.bind (run row18909Orientation.signs 9 0x917492532153749154915391719491747491)) = box18909_1_gram140_run0 := by decide +kernel

private theorem box18909_1_gram140_run : box18909_1_gram134_right.bind (run row18909Orientation.signs 9 0x917492532153749154915391719491747491) = box18909_1_gram140_run0 :=
  box18909_1_gram140_run0_eq

private def box18909_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram140_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram140_left : Option (Grid 12) := box18909_1_gram140_leftRows.map Grid.ofRows
private theorem box18909_1_gram140_left_eq : splitChild? row18909Orientation.signs box18909_1_gram140_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram140_left := by decide +kernel

private def box18909_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram140_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram140_right : Option (Grid 12) := box18909_1_gram140_rightRows.map Grid.ofRows
private theorem box18909_1_gram140_right_eq : splitChild? row18909Orientation.signs box18909_1_gram140_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram140_right := by decide +kernel

private def box18909_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram140_left.bind (run row18909Orientation.signs 21 0x653265916391321021966194649361936392435163903210925321536092549153914391905195319031))).map Grid.toRows)
private def box18909_1_gram141_run0 : Option (Grid 12) := box18909_1_gram141_run0Rows.map Grid.ofRows
private theorem box18909_1_gram141_run0_eq : (box18909_1_gram140_left.bind (run row18909Orientation.signs 21 0x653265916391321021966194649361936392435163903210925321536092549153914391905195319031)) = box18909_1_gram141_run0 := by decide +kernel

private theorem box18909_1_gram141_run : box18909_1_gram140_left.bind (run row18909Orientation.signs 21 0x653265916391321021966194649361936392435163903210925321536092549153914391905195319031) = box18909_1_gram141_run0 :=
  box18909_1_gram141_run0_eq

def box18909_1_gram141 : Tree 12 := .close 21 0x653265916391321021966194649361936392435163903210925321536092549153914391905195319031
private theorem box18909_1_gram141_checked : box18909_1_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram140_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram141_run (by decide +kernel)

private def box18909_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram140_right.bind (run row18909Orientation.signs 30 0x619464536152653265916391213032102196619464936193925363926390213032109253215360929051213032104395925321535391439121303210))).map Grid.toRows)
private def box18909_1_gram142_run0 : Option (Grid 12) := box18909_1_gram142_run0Rows.map Grid.ofRows
private theorem box18909_1_gram142_run0_eq : (box18909_1_gram140_right.bind (run row18909Orientation.signs 30 0x619464536152653265916391213032102196619464936193925363926390213032109253215360929051213032104395925321535391439121303210)) = box18909_1_gram142_run0 := by decide +kernel

private theorem box18909_1_gram142_run : box18909_1_gram140_right.bind (run row18909Orientation.signs 30 0x619464536152653265916391213032102196619464936193925363926390213032109253215360929051213032104395925321535391439121303210) = box18909_1_gram142_run0 :=
  box18909_1_gram142_run0_eq

def box18909_1_gram142 : Tree 12 := .close 30 0x619464536152653265916391213032102196619464936193925363926390213032109253215360929051213032104395925321535391439121303210
private theorem box18909_1_gram142_checked : box18909_1_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram140_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram142_run (by decide +kernel)

def box18909_1_gram140 : Tree 12 := .split 9 0x917492532153749154915391719491747491 3 9 (-38411486819983) box18909_1_gram141 box18909_1_gram142
private theorem box18909_1_gram140_checked : box18909_1_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram134_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram140_run box18909_1_gram140_left_eq box18909_1_gram140_right_eq box18909_1_gram141_checked box18909_1_gram142_checked

def box18909_1_gram134 : Tree 12 := .split 2 0x43955491 1 9 (109096918923943) box18909_1_gram135 box18909_1_gram140
private theorem box18909_1_gram134_checked : box18909_1_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram133_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram134_run box18909_1_gram134_left_eq box18909_1_gram134_right_eq box18909_1_gram135_checked box18909_1_gram140_checked

private def box18909_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram133_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_1_gram143_run0 : Option (Grid 12) := box18909_1_gram143_run0Rows.map Grid.ofRows
private theorem box18909_1_gram143_run0_eq : (box18909_1_gram133_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_1_gram143_run0 := by decide +kernel

private theorem box18909_1_gram143_run : box18909_1_gram133_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_1_gram143_run0 :=
  box18909_1_gram143_run0_eq

private def box18909_1_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram143_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram143_left : Option (Grid 12) := box18909_1_gram143_leftRows.map Grid.ofRows
private theorem box18909_1_gram143_left_eq : splitChild? row18909Orientation.signs box18909_1_gram143_run0 0 0 1 9 (109096918923943) false = box18909_1_gram143_left := by decide +kernel

private def box18909_1_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram143_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram143_right : Option (Grid 12) := box18909_1_gram143_rightRows.map Grid.ofRows
private theorem box18909_1_gram143_right_eq : splitChild? row18909Orientation.signs box18909_1_gram143_run0 0 0 1 9 (109096918923943) true = box18909_1_gram143_right := by decide +kernel

private def box18909_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram143_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_1_gram144_run0 : Option (Grid 12) := box18909_1_gram144_run0Rows.map Grid.ofRows
private theorem box18909_1_gram144_run0_eq : (box18909_1_gram143_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_1_gram144_run0 := by decide +kernel

private theorem box18909_1_gram144_run : box18909_1_gram143_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_1_gram144_run0 :=
  box18909_1_gram144_run0_eq

private def box18909_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram144_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram144_left : Option (Grid 12) := box18909_1_gram144_leftRows.map Grid.ofRows
private theorem box18909_1_gram144_left_eq : splitChild? row18909Orientation.signs box18909_1_gram144_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram144_left := by decide +kernel

private def box18909_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram144_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram144_right : Option (Grid 12) := box18909_1_gram144_rightRows.map Grid.ofRows
private theorem box18909_1_gram144_right_eq : splitChild? row18909Orientation.signs box18909_1_gram144_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram144_right := by decide +kernel

private def box18909_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram144_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_1_gram145_run0 : Option (Grid 12) := box18909_1_gram145_run0Rows.map Grid.ofRows
private theorem box18909_1_gram145_run0_eq : (box18909_1_gram144_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_1_gram145_run0 := by decide +kernel

private theorem box18909_1_gram145_run : box18909_1_gram144_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_1_gram145_run0 :=
  box18909_1_gram145_run0_eq

private def box18909_1_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram145_run0 0 0 5 9 (107001829523174) false).map Grid.toRows)
private def box18909_1_gram145_left : Option (Grid 12) := box18909_1_gram145_leftRows.map Grid.ofRows
private theorem box18909_1_gram145_left_eq : splitChild? row18909Orientation.signs box18909_1_gram145_run0 0 0 5 9 (107001829523174) false = box18909_1_gram145_left := by decide +kernel

private def box18909_1_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram145_run0 0 0 5 9 (107001829523174) true).map Grid.toRows)
private def box18909_1_gram145_right : Option (Grid 12) := box18909_1_gram145_rightRows.map Grid.ofRows
private theorem box18909_1_gram145_right_eq : splitChild? row18909Orientation.signs box18909_1_gram145_run0 0 0 5 9 (107001829523174) true = box18909_1_gram145_right := by decide +kernel

private def box18909_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram145_left.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_1_gram146_run0 : Option (Grid 12) := box18909_1_gram146_run0Rows.map Grid.ofRows
private theorem box18909_1_gram146_run0_eq : (box18909_1_gram145_left.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_1_gram146_run0 := by decide +kernel

private theorem box18909_1_gram146_run : box18909_1_gram145_left.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_1_gram146_run0 :=
  box18909_1_gram146_run0_eq

private def box18909_1_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram146_run0 0 0 1 9 (94001405268690) false).map Grid.toRows)
private def box18909_1_gram146_left : Option (Grid 12) := box18909_1_gram146_leftRows.map Grid.ofRows
private theorem box18909_1_gram146_left_eq : splitChild? row18909Orientation.signs box18909_1_gram146_run0 0 0 1 9 (94001405268690) false = box18909_1_gram146_left := by decide +kernel

private def box18909_1_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram146_run0 0 0 1 9 (94001405268690) true).map Grid.toRows)
private def box18909_1_gram146_right : Option (Grid 12) := box18909_1_gram146_rightRows.map Grid.ofRows
private theorem box18909_1_gram146_right_eq : splitChild? row18909Orientation.signs box18909_1_gram146_run0 0 0 1 9 (94001405268690) true = box18909_1_gram146_right := by decide +kernel

private def box18909_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram146_left.bind (run row18909Orientation.signs 17 0x21966194645392536392615265326391213032106194659364939253215353914391))).map Grid.toRows)
private def box18909_1_gram147_run0 : Option (Grid 12) := box18909_1_gram147_run0Rows.map Grid.ofRows
private theorem box18909_1_gram147_run0_eq : (box18909_1_gram146_left.bind (run row18909Orientation.signs 17 0x21966194645392536392615265326391213032106194659364939253215353914391)) = box18909_1_gram147_run0 := by decide +kernel

private theorem box18909_1_gram147_run : box18909_1_gram146_left.bind (run row18909Orientation.signs 17 0x21966194645392536392615265326391213032106194659364939253215353914391) = box18909_1_gram147_run0 :=
  box18909_1_gram147_run0_eq

def box18909_1_gram147 : Tree 12 := .close 17 0x21966194645392536392615265326391213032106194659364939253215353914391
private theorem box18909_1_gram147_checked : box18909_1_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram146_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram147_run (by decide +kernel)

private def box18909_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram146_right.bind (run row18909Orientation.signs 12 0x432121303210429621966194649361936392639043919051))).map Grid.toRows)
private def box18909_1_gram148_run0 : Option (Grid 12) := box18909_1_gram148_run0Rows.map Grid.ofRows
private theorem box18909_1_gram148_run0_eq : (box18909_1_gram146_right.bind (run row18909Orientation.signs 12 0x432121303210429621966194649361936392639043919051)) = box18909_1_gram148_run0 := by decide +kernel

private theorem box18909_1_gram148_run : box18909_1_gram146_right.bind (run row18909Orientation.signs 12 0x432121303210429621966194649361936392639043919051) = box18909_1_gram148_run0 :=
  box18909_1_gram148_run0_eq

def box18909_1_gram148 : Tree 12 := .close 12 0x432121303210429621966194649361936392639043919051
private theorem box18909_1_gram148_checked : box18909_1_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram146_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram148_run (by decide +kernel)

def box18909_1_gram146 : Tree 12 := .split 4 0x6390609292539051 1 9 (94001405268690) box18909_1_gram147 box18909_1_gram148
private theorem box18909_1_gram146_checked : box18909_1_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram145_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram146_run box18909_1_gram146_left_eq box18909_1_gram146_right_eq box18909_1_gram147_checked box18909_1_gram148_checked

private def box18909_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram145_right.bind (run row18909Orientation.signs 3 0x659363906395))).map Grid.toRows)
private def box18909_1_gram149_run0 : Option (Grid 12) := box18909_1_gram149_run0Rows.map Grid.ofRows
private theorem box18909_1_gram149_run0_eq : (box18909_1_gram145_right.bind (run row18909Orientation.signs 3 0x659363906395)) = box18909_1_gram149_run0 := by decide +kernel

private theorem box18909_1_gram149_run : box18909_1_gram145_right.bind (run row18909Orientation.signs 3 0x659363906395) = box18909_1_gram149_run0 :=
  box18909_1_gram149_run0_eq

private def box18909_1_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram149_run0 0 0 1 9 (94001405268690) false).map Grid.toRows)
private def box18909_1_gram149_left : Option (Grid 12) := box18909_1_gram149_leftRows.map Grid.ofRows
private theorem box18909_1_gram149_left_eq : splitChild? row18909Orientation.signs box18909_1_gram149_run0 0 0 1 9 (94001405268690) false = box18909_1_gram149_left := by decide +kernel

private def box18909_1_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram149_run0 0 0 1 9 (94001405268690) true).map Grid.toRows)
private def box18909_1_gram149_right : Option (Grid 12) := box18909_1_gram149_rightRows.map Grid.ofRows
private theorem box18909_1_gram149_right_eq : splitChild? row18909Orientation.signs box18909_1_gram149_run0 0 0 1 9 (94001405268690) true = box18909_1_gram149_right := by decide +kernel

private def box18909_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram149_left.bind (run row18909Orientation.signs 13 0x2196619461936453925363926532923121303210219392535391))).map Grid.toRows)
private def box18909_1_gram150_run0 : Option (Grid 12) := box18909_1_gram150_run0Rows.map Grid.ofRows
private theorem box18909_1_gram150_run0_eq : (box18909_1_gram149_left.bind (run row18909Orientation.signs 13 0x2196619461936453925363926532923121303210219392535391)) = box18909_1_gram150_run0 := by decide +kernel

private theorem box18909_1_gram150_run : box18909_1_gram149_left.bind (run row18909Orientation.signs 13 0x2196619461936453925363926532923121303210219392535391) = box18909_1_gram150_run0 :=
  box18909_1_gram150_run0_eq

def box18909_1_gram150 : Tree 12 := .close 13 0x2196619461936453925363926532923121303210219392535391
private theorem box18909_1_gram150_checked : box18909_1_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram149_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram150_run (by decide +kernel)

private def box18909_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram149_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645392536152653263916194645363905491439190519031))).map Grid.toRows)
private def box18909_1_gram151_run0 : Option (Grid 12) := box18909_1_gram151_run0Rows.map Grid.ofRows
private theorem box18909_1_gram151_run0_eq : (box18909_1_gram149_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645392536152653263916194645363905491439190519031)) = box18909_1_gram151_run0 := by decide +kernel

private theorem box18909_1_gram151_run : box18909_1_gram149_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645392536152653263916194645363905491439190519031) = box18909_1_gram151_run0 :=
  box18909_1_gram151_run0_eq

def box18909_1_gram151 : Tree 12 := .close 18 0x432121303210429621966194645392536152653263916194645363905491439190519031
private theorem box18909_1_gram151_checked : box18909_1_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram149_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram151_run (by decide +kernel)

def box18909_1_gram149 : Tree 12 := .split 3 0x659363906395 1 9 (94001405268690) box18909_1_gram150 box18909_1_gram151
private theorem box18909_1_gram149_checked : box18909_1_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram145_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram149_run box18909_1_gram149_left_eq box18909_1_gram149_right_eq box18909_1_gram150_checked box18909_1_gram151_checked

def box18909_1_gram145 : Tree 12 := .split 1 0x9031 5 9 (107001829523174) box18909_1_gram146 box18909_1_gram149
private theorem box18909_1_gram145_checked : box18909_1_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram144_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram145_run box18909_1_gram145_left_eq box18909_1_gram145_right_eq box18909_1_gram146_checked box18909_1_gram149_checked

private def box18909_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram144_right.bind (run row18909Orientation.signs 13 0x4296649363929231423163902130321021939253539143919031))).map Grid.toRows)
private def box18909_1_gram152_run0 : Option (Grid 12) := box18909_1_gram152_run0Rows.map Grid.ofRows
private theorem box18909_1_gram152_run0_eq : (box18909_1_gram144_right.bind (run row18909Orientation.signs 13 0x4296649363929231423163902130321021939253539143919031)) = box18909_1_gram152_run0 := by decide +kernel

private theorem box18909_1_gram152_run : box18909_1_gram144_right.bind (run row18909Orientation.signs 13 0x4296649363929231423163902130321021939253539143919031) = box18909_1_gram152_run0 :=
  box18909_1_gram152_run0_eq

def box18909_1_gram152 : Tree 12 := .close 13 0x4296649363929231423163902130321021939253539143919031
private theorem box18909_1_gram152_checked : box18909_1_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram144_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram152_run (by decide +kernel)

def box18909_1_gram144 : Tree 12 := .split 2 0x43955491 3 9 (-38411486819983) box18909_1_gram145 box18909_1_gram152
private theorem box18909_1_gram144_checked : box18909_1_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram143_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram144_run box18909_1_gram144_left_eq box18909_1_gram144_right_eq box18909_1_gram145_checked box18909_1_gram152_checked

private def box18909_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram143_right.bind (run row18909Orientation.signs 8 0x91747491435161949174749154917194))).map Grid.toRows)
private def box18909_1_gram153_run0 : Option (Grid 12) := box18909_1_gram153_run0Rows.map Grid.ofRows
private theorem box18909_1_gram153_run0_eq : (box18909_1_gram143_right.bind (run row18909Orientation.signs 8 0x91747491435161949174749154917194)) = box18909_1_gram153_run0 := by decide +kernel

private theorem box18909_1_gram153_run : box18909_1_gram143_right.bind (run row18909Orientation.signs 8 0x91747491435161949174749154917194) = box18909_1_gram153_run0 :=
  box18909_1_gram153_run0_eq

private def box18909_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram153_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram153_left : Option (Grid 12) := box18909_1_gram153_leftRows.map Grid.ofRows
private theorem box18909_1_gram153_left_eq : splitChild? row18909Orientation.signs box18909_1_gram153_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram153_left := by decide +kernel

private def box18909_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram153_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram153_right : Option (Grid 12) := box18909_1_gram153_rightRows.map Grid.ofRows
private theorem box18909_1_gram153_right_eq : splitChild? row18909Orientation.signs box18909_1_gram153_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram153_right := by decide +kernel

private def box18909_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram153_left.bind (run row18909Orientation.signs 4 0x4031639143916390))).map Grid.toRows)
private def box18909_1_gram154_run0 : Option (Grid 12) := box18909_1_gram154_run0Rows.map Grid.ofRows
private theorem box18909_1_gram154_run0_eq : (box18909_1_gram153_left.bind (run row18909Orientation.signs 4 0x4031639143916390)) = box18909_1_gram154_run0 := by decide +kernel

private theorem box18909_1_gram154_run : box18909_1_gram153_left.bind (run row18909Orientation.signs 4 0x4031639143916390) = box18909_1_gram154_run0 :=
  box18909_1_gram154_run0_eq

private def box18909_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram154_run0 0 0 5 9 (107001829523174) false).map Grid.toRows)
private def box18909_1_gram154_left : Option (Grid 12) := box18909_1_gram154_leftRows.map Grid.ofRows
private theorem box18909_1_gram154_left_eq : splitChild? row18909Orientation.signs box18909_1_gram154_run0 0 0 5 9 (107001829523174) false = box18909_1_gram154_left := by decide +kernel

private def box18909_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram154_run0 0 0 5 9 (107001829523174) true).map Grid.toRows)
private def box18909_1_gram154_right : Option (Grid 12) := box18909_1_gram154_rightRows.map Grid.ofRows
private theorem box18909_1_gram154_right_eq : splitChild? row18909Orientation.signs box18909_1_gram154_run0 0 0 5 9 (107001829523174) true = box18909_1_gram154_right := by decide +kernel

private def box18909_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram154_left.bind (run row18909Orientation.signs 21 0x543253414321213032104296219661946193645363926390659360924351423163909253549153919051))).map Grid.toRows)
private def box18909_1_gram155_run0 : Option (Grid 12) := box18909_1_gram155_run0Rows.map Grid.ofRows
private theorem box18909_1_gram155_run0_eq : (box18909_1_gram154_left.bind (run row18909Orientation.signs 21 0x543253414321213032104296219661946193645363926390659360924351423163909253549153919051)) = box18909_1_gram155_run0 := by decide +kernel

private theorem box18909_1_gram155_run : box18909_1_gram154_left.bind (run row18909Orientation.signs 21 0x543253414321213032104296219661946193645363926390659360924351423163909253549153919051) = box18909_1_gram155_run0 :=
  box18909_1_gram155_run0_eq

def box18909_1_gram155 : Tree 12 := .close 21 0x543253414321213032104296219661946193645363926390659360924351423163909253549153919051
private theorem box18909_1_gram155_checked : box18909_1_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram154_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram155_run (by decide +kernel)

private def box18909_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram154_right.bind (run row18909Orientation.signs 4 0x6390659392539051))).map Grid.toRows)
private def box18909_1_gram156_run0 : Option (Grid 12) := box18909_1_gram156_run0Rows.map Grid.ofRows
private theorem box18909_1_gram156_run0_eq : (box18909_1_gram154_right.bind (run row18909Orientation.signs 4 0x6390659392539051)) = box18909_1_gram156_run0 := by decide +kernel

private theorem box18909_1_gram156_run : box18909_1_gram154_right.bind (run row18909Orientation.signs 4 0x6390659392539051) = box18909_1_gram156_run0 :=
  box18909_1_gram156_run0_eq

private def box18909_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram156_run0 0 0 1 9 (122086106181295) false).map Grid.toRows)
private def box18909_1_gram156_left : Option (Grid 12) := box18909_1_gram156_leftRows.map Grid.ofRows
private theorem box18909_1_gram156_left_eq : splitChild? row18909Orientation.signs box18909_1_gram156_run0 0 0 1 9 (122086106181295) false = box18909_1_gram156_left := by decide +kernel

private def box18909_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram156_run0 0 0 1 9 (122086106181295) true).map Grid.toRows)
private def box18909_1_gram156_right : Option (Grid 12) := box18909_1_gram156_rightRows.map Grid.ofRows
private theorem box18909_1_gram156_right_eq : splitChild? row18909Orientation.signs box18909_1_gram156_run0 0 0 1 9 (122086106181295) true = box18909_1_gram156_right := by decide +kernel

private def box18909_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram156_left.bind (run row18909Orientation.signs 17 0x91656194645361526532639161946453653263916390329061945491439190519031))).map Grid.toRows)
private def box18909_1_gram157_run0 : Option (Grid 12) := box18909_1_gram157_run0Rows.map Grid.ofRows
private theorem box18909_1_gram157_run0_eq : (box18909_1_gram156_left.bind (run row18909Orientation.signs 17 0x91656194645361526532639161946453653263916390329061945491439190519031)) = box18909_1_gram157_run0 := by decide +kernel

private theorem box18909_1_gram157_run : box18909_1_gram156_left.bind (run row18909Orientation.signs 17 0x91656194645361526532639161946453653263916390329061945491439190519031) = box18909_1_gram157_run0 :=
  box18909_1_gram157_run0_eq

def box18909_1_gram157 : Tree 12 := .close 17 0x91656194645361526532639161946453653263916390329061945491439190519031
private theorem box18909_1_gram157_checked : box18909_1_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram156_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram157_run (by decide +kernel)

private def box18909_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram156_right.bind (run row18909Orientation.signs 12 0x924192404296645392534253653254916391539143919031))).map Grid.toRows)
private def box18909_1_gram158_run0 : Option (Grid 12) := box18909_1_gram158_run0Rows.map Grid.ofRows
private theorem box18909_1_gram158_run0_eq : (box18909_1_gram156_right.bind (run row18909Orientation.signs 12 0x924192404296645392534253653254916391539143919031)) = box18909_1_gram158_run0 := by decide +kernel

private theorem box18909_1_gram158_run : box18909_1_gram156_right.bind (run row18909Orientation.signs 12 0x924192404296645392534253653254916391539143919031) = box18909_1_gram158_run0 :=
  box18909_1_gram158_run0_eq

def box18909_1_gram158 : Tree 12 := .close 12 0x924192404296645392534253653254916391539143919031
private theorem box18909_1_gram158_checked : box18909_1_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram156_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram158_run (by decide +kernel)

def box18909_1_gram156 : Tree 12 := .split 4 0x6390659392539051 1 9 (122086106181295) box18909_1_gram157 box18909_1_gram158
private theorem box18909_1_gram156_checked : box18909_1_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram154_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram156_run box18909_1_gram156_left_eq box18909_1_gram156_right_eq box18909_1_gram157_checked box18909_1_gram158_checked

def box18909_1_gram154 : Tree 12 := .split 4 0x4031639143916390 5 9 (107001829523174) box18909_1_gram155 box18909_1_gram156
private theorem box18909_1_gram154_checked : box18909_1_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram153_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram154_run box18909_1_gram154_left_eq box18909_1_gram154_right_eq box18909_1_gram155_checked box18909_1_gram156_checked

private def box18909_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram153_right.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_1_gram159_run0 : Option (Grid 12) := box18909_1_gram159_run0Rows.map Grid.ofRows
private theorem box18909_1_gram159_run0_eq : (box18909_1_gram153_right.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_1_gram159_run0 := by decide +kernel

private theorem box18909_1_gram159_run : box18909_1_gram153_right.bind (run row18909Orientation.signs 2 0x43919031) = box18909_1_gram159_run0 :=
  box18909_1_gram159_run0_eq

private def box18909_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram159_run0 0 0 5 9 (107001829523174) false).map Grid.toRows)
private def box18909_1_gram159_left : Option (Grid 12) := box18909_1_gram159_leftRows.map Grid.ofRows
private theorem box18909_1_gram159_left_eq : splitChild? row18909Orientation.signs box18909_1_gram159_run0 0 0 5 9 (107001829523174) false = box18909_1_gram159_left := by decide +kernel

private def box18909_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram159_run0 0 0 5 9 (107001829523174) true).map Grid.toRows)
private def box18909_1_gram159_right : Option (Grid 12) := box18909_1_gram159_rightRows.map Grid.ofRows
private theorem box18909_1_gram159_right_eq : splitChild? row18909Orientation.signs box18909_1_gram159_run0 0 0 5 9 (107001829523174) true = box18909_1_gram159_right := by decide +kernel

private def box18909_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram159_left.bind (run row18909Orientation.signs 12 0x432121303210429621966194649361936392639060929253))).map Grid.toRows)
private def box18909_1_gram160_run0 : Option (Grid 12) := box18909_1_gram160_run0Rows.map Grid.ofRows
private theorem box18909_1_gram160_run0_eq : (box18909_1_gram159_left.bind (run row18909Orientation.signs 12 0x432121303210429621966194649361936392639060929253)) = box18909_1_gram160_run0 := by decide +kernel

private theorem box18909_1_gram160_run : box18909_1_gram159_left.bind (run row18909Orientation.signs 12 0x432121303210429621966194649361936392639060929253) = box18909_1_gram160_run0 :=
  box18909_1_gram160_run0_eq

def box18909_1_gram160 : Tree 12 := .close 12 0x432121303210429621966194649361936392639060929253
private theorem box18909_1_gram160_checked : box18909_1_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram159_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram160_run (by decide +kernel)

private def box18909_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram159_right.bind (run row18909Orientation.signs 5 0x65936390609292539051))).map Grid.toRows)
private def box18909_1_gram161_run0 : Option (Grid 12) := box18909_1_gram161_run0Rows.map Grid.ofRows
private theorem box18909_1_gram161_run0_eq : (box18909_1_gram159_right.bind (run row18909Orientation.signs 5 0x65936390609292539051)) = box18909_1_gram161_run0 := by decide +kernel

private theorem box18909_1_gram161_run : box18909_1_gram159_right.bind (run row18909Orientation.signs 5 0x65936390609292539051) = box18909_1_gram161_run0 :=
  box18909_1_gram161_run0_eq

private def box18909_1_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram161_run0 0 0 1 9 (122086106181295) false).map Grid.toRows)
private def box18909_1_gram161_left : Option (Grid 12) := box18909_1_gram161_leftRows.map Grid.ofRows
private theorem box18909_1_gram161_left_eq : splitChild? row18909Orientation.signs box18909_1_gram161_run0 0 0 1 9 (122086106181295) false = box18909_1_gram161_left := by decide +kernel

private def box18909_1_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram161_run0 0 0 1 9 (122086106181295) true).map Grid.toRows)
private def box18909_1_gram161_right : Option (Grid 12) := box18909_1_gram161_rightRows.map Grid.ofRows
private theorem box18909_1_gram161_right_eq : splitChild? row18909Orientation.signs box18909_1_gram161_run0 0 0 1 9 (122086106181295) true = box18909_1_gram161_right := by decide +kernel

private def box18909_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram161_left.bind (run row18909Orientation.signs 10 0x4296645363926391423121303210219354914391))).map Grid.toRows)
private def box18909_1_gram162_run0 : Option (Grid 12) := box18909_1_gram162_run0Rows.map Grid.ofRows
private theorem box18909_1_gram162_run0_eq : (box18909_1_gram161_left.bind (run row18909Orientation.signs 10 0x4296645363926391423121303210219354914391)) = box18909_1_gram162_run0 := by decide +kernel

private theorem box18909_1_gram162_run : box18909_1_gram161_left.bind (run row18909Orientation.signs 10 0x4296645363926391423121303210219354914391) = box18909_1_gram162_run0 :=
  box18909_1_gram162_run0_eq

def box18909_1_gram162 : Tree 12 := .close 10 0x4296645363926391423121303210219354914391
private theorem box18909_1_gram162_checked : box18909_1_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram161_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram162_run (by decide +kernel)

private def box18909_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram161_right.bind (run row18909Orientation.signs 9 0x105250424231403142966453549163914391))).map Grid.toRows)
private def box18909_1_gram163_run0 : Option (Grid 12) := box18909_1_gram163_run0Rows.map Grid.ofRows
private theorem box18909_1_gram163_run0_eq : (box18909_1_gram161_right.bind (run row18909Orientation.signs 9 0x105250424231403142966453549163914391)) = box18909_1_gram163_run0 := by decide +kernel

private theorem box18909_1_gram163_run : box18909_1_gram161_right.bind (run row18909Orientation.signs 9 0x105250424231403142966453549163914391) = box18909_1_gram163_run0 :=
  box18909_1_gram163_run0_eq

def box18909_1_gram163 : Tree 12 := .close 9 0x105250424231403142966453549163914391
private theorem box18909_1_gram163_checked : box18909_1_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram161_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram163_run (by decide +kernel)

def box18909_1_gram161 : Tree 12 := .split 5 0x65936390609292539051 1 9 (122086106181295) box18909_1_gram162 box18909_1_gram163
private theorem box18909_1_gram161_checked : box18909_1_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram159_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram161_run box18909_1_gram161_left_eq box18909_1_gram161_right_eq box18909_1_gram162_checked box18909_1_gram163_checked

def box18909_1_gram159 : Tree 12 := .split 2 0x43919031 5 9 (107001829523174) box18909_1_gram160 box18909_1_gram161
private theorem box18909_1_gram159_checked : box18909_1_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram153_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram159_run box18909_1_gram159_left_eq box18909_1_gram159_right_eq box18909_1_gram160_checked box18909_1_gram161_checked

def box18909_1_gram153 : Tree 12 := .split 8 0x91747491435161949174749154917194 3 9 (-38411486819983) box18909_1_gram154 box18909_1_gram159
private theorem box18909_1_gram153_checked : box18909_1_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram143_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram153_run box18909_1_gram153_left_eq box18909_1_gram153_right_eq box18909_1_gram154_checked box18909_1_gram159_checked

def box18909_1_gram143 : Tree 12 := .split 1 0x9051 1 9 (109096918923943) box18909_1_gram144 box18909_1_gram153
private theorem box18909_1_gram143_checked : box18909_1_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram143_run box18909_1_gram143_left_eq box18909_1_gram143_right_eq box18909_1_gram144_checked box18909_1_gram153_checked

def box18909_1_gram133 : Tree 12 := .split 0 0x0 5 9 (87496844437333) box18909_1_gram134 box18909_1_gram143
private theorem box18909_1_gram133_checked : box18909_1_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram117_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram133_run box18909_1_gram133_left_eq box18909_1_gram133_right_eq box18909_1_gram134_checked box18909_1_gram143_checked

def box18909_1_gram117 : Tree 12 := .split 5 0x9174749142519174a971 3 9 (-62142239410325) box18909_1_gram118 box18909_1_gram133
theorem box18909_1_gram117_checked : box18909_1_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram91_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram117_run box18909_1_gram117_left_eq box18909_1_gram117_right_eq box18909_1_gram118_checked box18909_1_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
