module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram75_right.bind (run row18909Orientation.signs 6 0x917474915491917474919174))).map Grid.toRows)
private def box18909_0_gram101_run0 : Option (Grid 12) := box18909_0_gram101_run0Rows.map Grid.ofRows
private theorem box18909_0_gram101_run0_eq : (box18909_0_gram75_right.bind (run row18909Orientation.signs 6 0x917474915491917474919174)) = box18909_0_gram101_run0 := by decide +kernel

private theorem box18909_0_gram101_run : box18909_0_gram75_right.bind (run row18909Orientation.signs 6 0x917474915491917474919174) = box18909_0_gram101_run0 :=
  box18909_0_gram101_run0_eq

private def box18909_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram101_run0 0 0 3 9 (-61246738316794) false).map Grid.toRows)
private def box18909_0_gram101_left : Option (Grid 12) := box18909_0_gram101_leftRows.map Grid.ofRows
private theorem box18909_0_gram101_left_eq : splitChild? row18909Orientation.signs box18909_0_gram101_run0 0 0 3 9 (-61246738316794) false = box18909_0_gram101_left := by decide +kernel

private def box18909_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram101_run0 0 0 3 9 (-61246738316794) true).map Grid.toRows)
private def box18909_0_gram101_right : Option (Grid 12) := box18909_0_gram101_rightRows.map Grid.ofRows
private theorem box18909_0_gram101_right_eq : splitChild? row18909Orientation.signs box18909_0_gram101_run0 0 0 3 9 (-61246738316794) true = box18909_0_gram101_right := by decide +kernel

private def box18909_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram101_left.bind (run row18909Orientation.signs 2 0x63978193))).map Grid.toRows)
private def box18909_0_gram102_run0 : Option (Grid 12) := box18909_0_gram102_run0Rows.map Grid.ofRows
private theorem box18909_0_gram102_run0_eq : (box18909_0_gram101_left.bind (run row18909Orientation.signs 2 0x63978193)) = box18909_0_gram102_run0 := by decide +kernel

private theorem box18909_0_gram102_run : box18909_0_gram101_left.bind (run row18909Orientation.signs 2 0x63978193) = box18909_0_gram102_run0 :=
  box18909_0_gram102_run0_eq

private def box18909_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram102_run0 0 0 5 9 (86131158558049) false).map Grid.toRows)
private def box18909_0_gram102_left : Option (Grid 12) := box18909_0_gram102_leftRows.map Grid.ofRows
private theorem box18909_0_gram102_left_eq : splitChild? row18909Orientation.signs box18909_0_gram102_run0 0 0 5 9 (86131158558049) false = box18909_0_gram102_left := by decide +kernel

private def box18909_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram102_run0 0 0 5 9 (86131158558049) true).map Grid.toRows)
private def box18909_0_gram102_right : Option (Grid 12) := box18909_0_gram102_rightRows.map Grid.ofRows
private theorem box18909_0_gram102_right_eq : splitChild? row18909Orientation.signs box18909_0_gram102_run0 0 0 5 9 (86131158558049) true = box18909_0_gram102_right := by decide +kernel

private def box18909_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram102_left.bind (run row18909Orientation.signs 1 0x8541))).map Grid.toRows)
private def box18909_0_gram103_run0 : Option (Grid 12) := box18909_0_gram103_run0Rows.map Grid.ofRows
private theorem box18909_0_gram103_run0_eq : (box18909_0_gram102_left.bind (run row18909Orientation.signs 1 0x8541)) = box18909_0_gram103_run0 := by decide +kernel

private theorem box18909_0_gram103_run : box18909_0_gram102_left.bind (run row18909Orientation.signs 1 0x8541) = box18909_0_gram103_run0 :=
  box18909_0_gram103_run0_eq

private def box18909_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram103_run0 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram103_left : Option (Grid 12) := box18909_0_gram103_leftRows.map Grid.ofRows
private theorem box18909_0_gram103_left_eq : splitChild? row18909Orientation.signs box18909_0_gram103_run0 0 0 1 9 (108831982392899) false = box18909_0_gram103_left := by decide +kernel

private def box18909_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram103_run0 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram103_right : Option (Grid 12) := box18909_0_gram103_rightRows.map Grid.ofRows
private theorem box18909_0_gram103_right_eq : splitChild? row18909Orientation.signs box18909_0_gram103_run0 0 0 1 9 (108831982392899) true = box18909_0_gram103_right := by decide +kernel

private def box18909_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram103_left.bind (run row18909Orientation.signs 2 0x43919051))).map Grid.toRows)
private def box18909_0_gram104_run0 : Option (Grid 12) := box18909_0_gram104_run0Rows.map Grid.ofRows
private theorem box18909_0_gram104_run0_eq : (box18909_0_gram103_left.bind (run row18909Orientation.signs 2 0x43919051)) = box18909_0_gram104_run0 := by decide +kernel

private theorem box18909_0_gram104_run : box18909_0_gram103_left.bind (run row18909Orientation.signs 2 0x43919051) = box18909_0_gram104_run0 :=
  box18909_0_gram104_run0_eq

private def box18909_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram104_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram104_left : Option (Grid 12) := box18909_0_gram104_leftRows.map Grid.ofRows
private theorem box18909_0_gram104_left_eq : splitChild? row18909Orientation.signs box18909_0_gram104_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram104_left := by decide +kernel

private def box18909_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram104_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram104_right : Option (Grid 12) := box18909_0_gram104_rightRows.map Grid.ofRows
private theorem box18909_0_gram104_right_eq : splitChild? row18909Orientation.signs box18909_0_gram104_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram104_right := by decide +kernel

private def box18909_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram104_left.bind (run row18909Orientation.signs 11 0x91656594619464536152653254316390639754914391))).map Grid.toRows)
private def box18909_0_gram105_run0 : Option (Grid 12) := box18909_0_gram105_run0Rows.map Grid.ofRows
private theorem box18909_0_gram105_run0_eq : (box18909_0_gram104_left.bind (run row18909Orientation.signs 11 0x91656594619464536152653254316390639754914391)) = box18909_0_gram105_run0 := by decide +kernel

private theorem box18909_0_gram105_run : box18909_0_gram104_left.bind (run row18909Orientation.signs 11 0x91656594619464536152653254316390639754914391) = box18909_0_gram105_run0 :=
  box18909_0_gram105_run0_eq

def box18909_0_gram105 : Tree 12 := .close 11 0x91656594619464536152653254316390639754914391
private theorem box18909_0_gram105_checked : box18909_0_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram104_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram105_run (by decide +kernel)

private def box18909_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram104_right.bind (run row18909Orientation.signs 4 0x6390213032102153))).map Grid.toRows)
private def box18909_0_gram106_run0 : Option (Grid 12) := box18909_0_gram106_run0Rows.map Grid.ofRows
private theorem box18909_0_gram106_run0_eq : (box18909_0_gram104_right.bind (run row18909Orientation.signs 4 0x6390213032102153)) = box18909_0_gram106_run0 := by decide +kernel

private theorem box18909_0_gram106_run : box18909_0_gram104_right.bind (run row18909Orientation.signs 4 0x6390213032102153) = box18909_0_gram106_run0 :=
  box18909_0_gram106_run0_eq

private def box18909_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram106_run0 0 0 5 9 (66460131810150) false).map Grid.toRows)
private def box18909_0_gram106_left : Option (Grid 12) := box18909_0_gram106_leftRows.map Grid.ofRows
private theorem box18909_0_gram106_left_eq : splitChild? row18909Orientation.signs box18909_0_gram106_run0 0 0 5 9 (66460131810150) false = box18909_0_gram106_left := by decide +kernel

private def box18909_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram106_run0 0 0 5 9 (66460131810150) true).map Grid.toRows)
private def box18909_0_gram106_right : Option (Grid 12) := box18909_0_gram106_rightRows.map Grid.ofRows
private theorem box18909_0_gram106_right_eq : splitChild? row18909Orientation.signs box18909_0_gram106_run0 0 0 5 9 (66460131810150) true = box18909_0_gram106_right := by decide +kernel

private def box18909_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram106_left.bind (run row18909Orientation.signs 18 0x916565946194619364536392653263903210905150312130321065939253215354915391))).map Grid.toRows)
private def box18909_0_gram107_run0 : Option (Grid 12) := box18909_0_gram107_run0Rows.map Grid.ofRows
private theorem box18909_0_gram107_run0_eq : (box18909_0_gram106_left.bind (run row18909Orientation.signs 18 0x916565946194619364536392653263903210905150312130321065939253215354915391)) = box18909_0_gram107_run0 := by decide +kernel

private theorem box18909_0_gram107_run : box18909_0_gram106_left.bind (run row18909Orientation.signs 18 0x916565946194619364536392653263903210905150312130321065939253215354915391) = box18909_0_gram107_run0 :=
  box18909_0_gram107_run0_eq

def box18909_0_gram107 : Tree 12 := .close 18 0x916565946194619364536392653263903210905150312130321065939253215354915391
private theorem box18909_0_gram107_checked : box18909_0_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram106_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram107_run (by decide +kernel)

private def box18909_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram106_right.bind (run row18909Orientation.signs 20 0x95329261534192414231432121303210429621966194645361526532639043956593925354919051))).map Grid.toRows)
private def box18909_0_gram108_run0 : Option (Grid 12) := box18909_0_gram108_run0Rows.map Grid.ofRows
private theorem box18909_0_gram108_run0_eq : (box18909_0_gram106_right.bind (run row18909Orientation.signs 20 0x95329261534192414231432121303210429621966194645361526532639043956593925354919051)) = box18909_0_gram108_run0 := by decide +kernel

private theorem box18909_0_gram108_run : box18909_0_gram106_right.bind (run row18909Orientation.signs 20 0x95329261534192414231432121303210429621966194645361526532639043956593925354919051) = box18909_0_gram108_run0 :=
  box18909_0_gram108_run0_eq

def box18909_0_gram108 : Tree 12 := .close 20 0x95329261534192414231432121303210429621966194645361526532639043956593925354919051
private theorem box18909_0_gram108_checked : box18909_0_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram106_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram108_run (by decide +kernel)

def box18909_0_gram106 : Tree 12 := .split 4 0x6390213032102153 5 9 (66460131810150) box18909_0_gram107 box18909_0_gram108
private theorem box18909_0_gram106_checked : box18909_0_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram104_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram106_run box18909_0_gram106_left_eq box18909_0_gram106_right_eq box18909_0_gram107_checked box18909_0_gram108_checked

def box18909_0_gram104 : Tree 12 := .split 2 0x43919051 3 9 (-85065168438236) box18909_0_gram105 box18909_0_gram106
private theorem box18909_0_gram104_checked : box18909_0_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram103_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram104_run box18909_0_gram104_left_eq box18909_0_gram104_right_eq box18909_0_gram105_checked box18909_0_gram106_checked

private def box18909_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram103_right.bind (run row18909Orientation.signs 19 0x9541543143a8a397a895a4954395a9758594985485937593859154915391a971935198419531))).map Grid.toRows)
private def box18909_0_gram109_run0 : Option (Grid 12) := box18909_0_gram109_run0Rows.map Grid.ofRows
private theorem box18909_0_gram109_run0_eq : (box18909_0_gram103_right.bind (run row18909Orientation.signs 19 0x9541543143a8a397a895a4954395a9758594985485937593859154915391a971935198419531)) = box18909_0_gram109_run0 := by decide +kernel

private theorem box18909_0_gram109_run : box18909_0_gram103_right.bind (run row18909Orientation.signs 19 0x9541543143a8a397a895a4954395a9758594985485937593859154915391a971935198419531) = box18909_0_gram109_run0 :=
  box18909_0_gram109_run0_eq

def box18909_0_gram109 : Tree 12 := .close 19 0x9541543143a8a397a895a4954395a9758594985485937593859154915391a971935198419531
private theorem box18909_0_gram109_checked : box18909_0_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram109_run (by decide +kernel)

def box18909_0_gram103 : Tree 12 := .split 1 0x8541 1 9 (108831982392899) box18909_0_gram104 box18909_0_gram109
private theorem box18909_0_gram103_checked : box18909_0_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram103_run box18909_0_gram103_left_eq box18909_0_gram103_right_eq box18909_0_gram104_checked box18909_0_gram109_checked

private theorem box18909_0_gram110_run : box18909_0_gram102_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram102_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram102_right

private def box18909_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram102_right 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram110_left : Option (Grid 12) := box18909_0_gram110_leftRows.map Grid.ofRows
private theorem box18909_0_gram110_left_eq : splitChild? row18909Orientation.signs box18909_0_gram102_right 0 0 1 9 (108831982392899) false = box18909_0_gram110_left := by decide +kernel

private def box18909_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram102_right 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram110_right : Option (Grid 12) := box18909_0_gram110_rightRows.map Grid.ofRows
private theorem box18909_0_gram110_right_eq : splitChild? row18909Orientation.signs box18909_0_gram102_right 0 0 1 9 (108831982392899) true = box18909_0_gram110_right := by decide +kernel

private def box18909_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram110_left.bind (run row18909Orientation.signs 13 0xa195a971a195a97143516390a195659461947491549143919051))).map Grid.toRows)
private def box18909_0_gram111_run0 : Option (Grid 12) := box18909_0_gram111_run0Rows.map Grid.ofRows
private theorem box18909_0_gram111_run0_eq : (box18909_0_gram110_left.bind (run row18909Orientation.signs 13 0xa195a971a195a97143516390a195659461947491549143919051)) = box18909_0_gram111_run0 := by decide +kernel

private theorem box18909_0_gram111_run : box18909_0_gram110_left.bind (run row18909Orientation.signs 13 0xa195a971a195a97143516390a195659461947491549143919051) = box18909_0_gram111_run0 :=
  box18909_0_gram111_run0_eq

private def box18909_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram111_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram111_left : Option (Grid 12) := box18909_0_gram111_leftRows.map Grid.ofRows
private theorem box18909_0_gram111_left_eq : splitChild? row18909Orientation.signs box18909_0_gram111_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram111_left := by decide +kernel

private def box18909_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram111_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram111_right : Option (Grid 12) := box18909_0_gram111_rightRows.map Grid.ofRows
private theorem box18909_0_gram111_right_eq : splitChild? row18909Orientation.signs box18909_0_gram111_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram111_right := by decide +kernel

private def box18909_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram111_left.bind (run row18909Orientation.signs 32 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a271605150212130321072a5a195619476937593a29372936453925321536152653275a16391a971534163907290a397a395a1956194709364539253653263914391a9719031))).map Grid.toRows)
private def box18909_0_gram112_run0 : Option (Grid 12) := box18909_0_gram112_run0Rows.map Grid.ofRows
private theorem box18909_0_gram112_run0_eq : (box18909_0_gram111_left.bind (run row18909Orientation.signs 32 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a271605150212130321072a5a195619476937593a29372936453925321536152653275a16391a971534163907290a397a395a1956194709364539253653263914391a9719031)) = box18909_0_gram112_run0 := by decide +kernel

private def box18909_0_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram112_run0.bind (run row18909Orientation.signs 32 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a27160515021))).map Grid.toRows)
private def box18909_0_gram112_run32 : Option (Grid 12) := box18909_0_gram112_run32Rows.map Grid.ofRows
private theorem box18909_0_gram112_run32_eq : (box18909_0_gram112_run0.bind (run row18909Orientation.signs 32 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a27160515021)) = box18909_0_gram112_run32 := by decide +kernel

private def box18909_0_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram112_run32.bind (run row18909Orientation.signs 13 0x32103297219692a572a561947593a973615275a1659164719261))).map Grid.toRows)
private def box18909_0_gram112_run64 : Option (Grid 12) := box18909_0_gram112_run64Rows.map Grid.ofRows
private theorem box18909_0_gram112_run64_eq : (box18909_0_gram112_run32.bind (run row18909Orientation.signs 13 0x32103297219692a572a561947593a973615275a1659164719261)) = box18909_0_gram112_run64 := by decide +kernel

private theorem box18909_0_gram112_run : box18909_0_gram111_left.bind (run row18909Orientation.signs 77 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a271605150212130321072a5a195619476937593a29372936453925321536152653275a16391a971534163907290a397a395a1956194709364539253653263914391a9719031) = box18909_0_gram112_run64 :=
  run_from_eq row18909Orientation.signs 32 45 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a271605150212130321072a5a195619476937593a29372936453925321536152653275a16391a971534163907290a397a395a1956194709364539253653263914391a9719031 box18909_0_gram112_run0_eq (run_from_eq row18909Orientation.signs 32 13 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a27160515021 box18909_0_gram112_run32_eq (box18909_0_gram112_run64_eq))

def box18909_0_gram112 : Tree 12 := .close 77 0x32103297219692a572a561947593a973615275a16591647192612130a31032105397a1956194a9732153a3526152a052653275a16471a271a071639072a5a1957293a093a973a3526152a0526052653275a17691a271605150212130321072a5a195619476937593a29372936453925321536152653275a16391a971534163907290a397a395a1956194709364539253653263914391a9719031
private theorem box18909_0_gram112_checked : box18909_0_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram112_run (by decide +kernel)

private def box18909_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram111_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195653265937193a9716390))).map Grid.toRows)
private def box18909_0_gram113_run0 : Option (Grid 12) := box18909_0_gram113_run0Rows.map Grid.ofRows
private theorem box18909_0_gram113_run0_eq : (box18909_0_gram111_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195653265937193a9716390)) = box18909_0_gram113_run0 := by decide +kernel

private theorem box18909_0_gram113_run : box18909_0_gram111_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195653265937193a9716390) = box18909_0_gram113_run0 :=
  box18909_0_gram113_run0_eq

private def box18909_0_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram113_run0 0 0 5 9 (105802185305948) false).map Grid.toRows)
private def box18909_0_gram113_left : Option (Grid 12) := box18909_0_gram113_leftRows.map Grid.ofRows
private theorem box18909_0_gram113_left_eq : splitChild? row18909Orientation.signs box18909_0_gram113_run0 0 0 5 9 (105802185305948) false = box18909_0_gram113_left := by decide +kernel

private def box18909_0_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram113_run0 0 0 5 9 (105802185305948) true).map Grid.toRows)
private def box18909_0_gram113_right : Option (Grid 12) := box18909_0_gram113_rightRows.map Grid.ofRows
private theorem box18909_0_gram113_right_eq : splitChild? row18909Orientation.signs box18909_0_gram113_run0 0 0 5 9 (105802185305948) true = box18909_0_gram113_right := by decide +kernel

private def box18909_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram113_left.bind (run row18909Orientation.signs 32 0x21949264915464539253425391624352615253426532543263915341423143212130321042962196639561946453615265326391639061946453925354919051))).map Grid.toRows)
private def box18909_0_gram114_run0 : Option (Grid 12) := box18909_0_gram114_run0Rows.map Grid.ofRows
private theorem box18909_0_gram114_run0_eq : (box18909_0_gram113_left.bind (run row18909Orientation.signs 32 0x21949264915464539253425391624352615253426532543263915341423143212130321042962196639561946453615265326391639061946453925354919051)) = box18909_0_gram114_run0 := by decide +kernel

private theorem box18909_0_gram114_run : box18909_0_gram113_left.bind (run row18909Orientation.signs 32 0x21949264915464539253425391624352615253426532543263915341423143212130321042962196639561946453615265326391639061946453925354919051) = box18909_0_gram114_run0 :=
  box18909_0_gram114_run0_eq

def box18909_0_gram114 : Tree 12 := .close 32 0x21949264915464539253425391624352615253426532543263915341423143212130321042962196639561946453615265326391639061946453925354919051
private theorem box18909_0_gram114_checked : box18909_0_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram113_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram114_run (by decide +kernel)

private def box18909_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram113_right.bind (run row18909Orientation.signs 32 0x91626152914292414231213032104296219661946453925361526532639163902130321053976194645321536052653275a16391905150315397a19561946453653275a14391a971639063954395a1957593a9719051))).map Grid.toRows)
private def box18909_0_gram115_run0 : Option (Grid 12) := box18909_0_gram115_run0Rows.map Grid.ofRows
private theorem box18909_0_gram115_run0_eq : (box18909_0_gram113_right.bind (run row18909Orientation.signs 32 0x91626152914292414231213032104296219661946453925361526532639163902130321053976194645321536052653275a16391905150315397a19561946453653275a14391a971639063954395a1957593a9719051)) = box18909_0_gram115_run0 := by decide +kernel

private def box18909_0_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram115_run0.bind (run row18909Orientation.signs 11 0x91626152914292414231213032104296219661946453))).map Grid.toRows)
private def box18909_0_gram115_run32 : Option (Grid 12) := box18909_0_gram115_run32Rows.map Grid.ofRows
private theorem box18909_0_gram115_run32_eq : (box18909_0_gram115_run0.bind (run row18909Orientation.signs 11 0x91626152914292414231213032104296219661946453)) = box18909_0_gram115_run32 := by decide +kernel

private theorem box18909_0_gram115_run : box18909_0_gram113_right.bind (run row18909Orientation.signs 43 0x91626152914292414231213032104296219661946453925361526532639163902130321053976194645321536052653275a16391905150315397a19561946453653275a14391a971639063954395a1957593a9719051) = box18909_0_gram115_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x91626152914292414231213032104296219661946453925361526532639163902130321053976194645321536052653275a16391905150315397a19561946453653275a14391a971639063954395a1957593a9719051 box18909_0_gram115_run0_eq (box18909_0_gram115_run32_eq)

def box18909_0_gram115 : Tree 12 := .close 43 0x91626152914292414231213032104296219661946453925361526532639163902130321053976194645321536052653275a16391905150315397a19561946453653275a14391a971639063954395a1957593a9719051
private theorem box18909_0_gram115_checked : box18909_0_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram113_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram115_run (by decide +kernel)

def box18909_0_gram113 : Tree 12 := .split 10 0xa195a971a195a971a195653265937193a9716390 5 9 (105802185305948) box18909_0_gram114 box18909_0_gram115
private theorem box18909_0_gram113_checked : box18909_0_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram111_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram113_run box18909_0_gram113_left_eq box18909_0_gram113_right_eq box18909_0_gram114_checked box18909_0_gram115_checked

def box18909_0_gram111 : Tree 12 := .split 13 0xa195a971a195a97143516390a195659461947491549143919051 3 9 (-85065168438236) box18909_0_gram112 box18909_0_gram113
private theorem box18909_0_gram111_checked : box18909_0_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram110_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram111_run box18909_0_gram111_left_eq box18909_0_gram111_right_eq box18909_0_gram112_checked box18909_0_gram113_checked

private def box18909_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram110_right.bind (run row18909Orientation.signs 32 0x53626591534163214321639021306120321042966194219460949174926363916471905160514296619476939253425361526052653276917491639164719351534154319031403150216390213032106194917464532153615265327491549163914391935143519051534190316390619491746453653274915491639143919351435190515341543190316390659471946194917474915491439193519051))).map Grid.toRows)
private def box18909_0_gram116_run0 : Option (Grid 12) := box18909_0_gram116_run0Rows.map Grid.ofRows
private theorem box18909_0_gram116_run0_eq : (box18909_0_gram110_right.bind (run row18909Orientation.signs 32 0x53626591534163214321639021306120321042966194219460949174926363916471905160514296619476939253425361526052653276917491639164719351534154319031403150216390213032106194917464532153615265327491549163914391935143519051534190316390619491746453653274915491639143919351435190515341543190316390659471946194917474915491439193519051)) = box18909_0_gram116_run0 := by decide +kernel

private def box18909_0_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram116_run0.bind (run row18909Orientation.signs 32 0x536265915341632143216390213061203210429661942194609491749263639164719051605142966194769392534253615260526532769174916391647193515341543190314031502163902130321061949174645321536152653274915491))).map Grid.toRows)
private def box18909_0_gram116_run32 : Option (Grid 12) := box18909_0_gram116_run32Rows.map Grid.ofRows
private theorem box18909_0_gram116_run32_eq : (box18909_0_gram116_run0.bind (run row18909Orientation.signs 32 0x536265915341632143216390213061203210429661942194609491749263639164719051605142966194769392534253615260526532769174916391647193515341543190314031502163902130321061949174645321536152653274915491)) = box18909_0_gram116_run32 := by decide +kernel

private def box18909_0_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram116_run32.bind (run row18909Orientation.signs 16 0x5362659153416321432163902130612032104296619421946094917492636391))).map Grid.toRows)
private def box18909_0_gram116_run64 : Option (Grid 12) := box18909_0_gram116_run64Rows.map Grid.ofRows
private theorem box18909_0_gram116_run64_eq : (box18909_0_gram116_run32.bind (run row18909Orientation.signs 16 0x5362659153416321432163902130612032104296619421946094917492636391)) = box18909_0_gram116_run64 := by decide +kernel

private theorem box18909_0_gram116_run : box18909_0_gram110_right.bind (run row18909Orientation.signs 80 0x53626591534163214321639021306120321042966194219460949174926363916471905160514296619476939253425361526052653276917491639164719351534154319031403150216390213032106194917464532153615265327491549163914391935143519051534190316390619491746453653274915491639143919351435190515341543190316390659471946194917474915491439193519051) = box18909_0_gram116_run64 :=
  run_from_eq row18909Orientation.signs 32 48 0x53626591534163214321639021306120321042966194219460949174926363916471905160514296619476939253425361526052653276917491639164719351534154319031403150216390213032106194917464532153615265327491549163914391935143519051534190316390619491746453653274915491639143919351435190515341543190316390659471946194917474915491439193519051 box18909_0_gram116_run0_eq (run_from_eq row18909Orientation.signs 32 16 0x536265915341632143216390213061203210429661942194609491749263639164719051605142966194769392534253615260526532769174916391647193515341543190314031502163902130321061949174645321536152653274915491 box18909_0_gram116_run32_eq (box18909_0_gram116_run64_eq))

def box18909_0_gram116 : Tree 12 := .close 80 0x53626591534163214321639021306120321042966194219460949174926363916471905160514296619476939253425361526052653276917491639164719351534154319031403150216390213032106194917464532153615265327491549163914391935143519051534190316390619491746453653274915491639143919351435190515341543190316390659471946194917474915491439193519051
private theorem box18909_0_gram116_checked : box18909_0_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram116_run (by decide +kernel)

def box18909_0_gram110 : Tree 12 := .split 0 0x0 1 9 (108831982392899) box18909_0_gram111 box18909_0_gram116
private theorem box18909_0_gram110_checked : box18909_0_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram110_run box18909_0_gram110_left_eq box18909_0_gram110_right_eq box18909_0_gram111_checked box18909_0_gram116_checked

def box18909_0_gram102 : Tree 12 := .split 2 0x63978193 5 9 (86131158558049) box18909_0_gram103 box18909_0_gram110
private theorem box18909_0_gram102_checked : box18909_0_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram101_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram102_run box18909_0_gram102_left_eq box18909_0_gram102_right_eq box18909_0_gram103_checked box18909_0_gram110_checked

private theorem box18909_0_gram117_run : box18909_0_gram101_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram101_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram101_right

private def box18909_0_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram101_right 0 0 5 9 (86131158558049) false).map Grid.toRows)
private def box18909_0_gram117_left : Option (Grid 12) := box18909_0_gram117_leftRows.map Grid.ofRows
private theorem box18909_0_gram117_left_eq : splitChild? row18909Orientation.signs box18909_0_gram101_right 0 0 5 9 (86131158558049) false = box18909_0_gram117_left := by decide +kernel

private def box18909_0_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram101_right 0 0 5 9 (86131158558049) true).map Grid.toRows)
private def box18909_0_gram117_right : Option (Grid 12) := box18909_0_gram117_rightRows.map Grid.ofRows
private theorem box18909_0_gram117_right_eq : splitChild? row18909Orientation.signs box18909_0_gram101_right 0 0 5 9 (86131158558049) true = box18909_0_gram117_right := by decide +kernel

private def box18909_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram117_left.bind (run row18909Orientation.signs 1 0x4395))).map Grid.toRows)
private def box18909_0_gram118_run0 : Option (Grid 12) := box18909_0_gram118_run0Rows.map Grid.ofRows
private theorem box18909_0_gram118_run0_eq : (box18909_0_gram117_left.bind (run row18909Orientation.signs 1 0x4395)) = box18909_0_gram118_run0 := by decide +kernel

private theorem box18909_0_gram118_run : box18909_0_gram117_left.bind (run row18909Orientation.signs 1 0x4395) = box18909_0_gram118_run0 :=
  box18909_0_gram118_run0_eq

private def box18909_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram118_run0 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram118_left : Option (Grid 12) := box18909_0_gram118_leftRows.map Grid.ofRows
private theorem box18909_0_gram118_left_eq : splitChild? row18909Orientation.signs box18909_0_gram118_run0 0 0 1 9 (108831982392899) false = box18909_0_gram118_left := by decide +kernel

private def box18909_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram118_run0 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram118_right : Option (Grid 12) := box18909_0_gram118_rightRows.map Grid.ofRows
private theorem box18909_0_gram118_right_eq : splitChild? row18909Orientation.signs box18909_0_gram118_run0 0 0 1 9 (108831982392899) true = box18909_0_gram118_right := by decide +kernel

private def box18909_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram118_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_0_gram119_run0 : Option (Grid 12) := box18909_0_gram119_run0Rows.map Grid.ofRows
private theorem box18909_0_gram119_run0_eq : (box18909_0_gram118_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_0_gram119_run0 := by decide +kernel

private theorem box18909_0_gram119_run : box18909_0_gram118_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_0_gram119_run0 :=
  box18909_0_gram119_run0_eq

private def box18909_0_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram119_run0 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram119_left : Option (Grid 12) := box18909_0_gram119_leftRows.map Grid.ofRows
private theorem box18909_0_gram119_left_eq : splitChild? row18909Orientation.signs box18909_0_gram119_run0 0 0 3 9 (-37428308195352) false = box18909_0_gram119_left := by decide +kernel

private def box18909_0_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram119_run0 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram119_right : Option (Grid 12) := box18909_0_gram119_rightRows.map Grid.ofRows
private theorem box18909_0_gram119_right_eq : splitChild? row18909Orientation.signs box18909_0_gram119_run0 0 0 3 9 (-37428308195352) true = box18909_0_gram119_right := by decide +kernel

private theorem box18909_0_gram120_run : box18909_0_gram119_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram119_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram119_left

private def box18909_0_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram119_left 0 0 5 9 (66460131810150) false).map Grid.toRows)
private def box18909_0_gram120_left : Option (Grid 12) := box18909_0_gram120_leftRows.map Grid.ofRows
private theorem box18909_0_gram120_left_eq : splitChild? row18909Orientation.signs box18909_0_gram119_left 0 0 5 9 (66460131810150) false = box18909_0_gram120_left := by decide +kernel

private def box18909_0_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram119_left 0 0 5 9 (66460131810150) true).map Grid.toRows)
private def box18909_0_gram120_right : Option (Grid 12) := box18909_0_gram120_rightRows.map Grid.ofRows
private theorem box18909_0_gram120_right_eq : splitChild? row18909Orientation.signs box18909_0_gram119_left 0 0 5 9 (66460131810150) true = box18909_0_gram120_right := by decide +kernel

private def box18909_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram120_left.bind (run row18909Orientation.signs 17 0x42314321213032104296219661946493619363926390321043959253215354915391))).map Grid.toRows)
private def box18909_0_gram121_run0 : Option (Grid 12) := box18909_0_gram121_run0Rows.map Grid.ofRows
private theorem box18909_0_gram121_run0_eq : (box18909_0_gram120_left.bind (run row18909Orientation.signs 17 0x42314321213032104296219661946493619363926390321043959253215354915391)) = box18909_0_gram121_run0 := by decide +kernel

private theorem box18909_0_gram121_run : box18909_0_gram120_left.bind (run row18909Orientation.signs 17 0x42314321213032104296219661946493619363926390321043959253215354915391) = box18909_0_gram121_run0 :=
  box18909_0_gram121_run0_eq

def box18909_0_gram121 : Tree 12 := .close 17 0x42314321213032104296219661946493619363926390321043959253215354915391
private theorem box18909_0_gram121_checked : box18909_0_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram120_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram121_run (by decide +kernel)

private def box18909_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram120_right.bind (run row18909Orientation.signs 17 0x54315421432121303210429621966194649361936392423163904395925354919051))).map Grid.toRows)
private def box18909_0_gram122_run0 : Option (Grid 12) := box18909_0_gram122_run0Rows.map Grid.ofRows
private theorem box18909_0_gram122_run0_eq : (box18909_0_gram120_right.bind (run row18909Orientation.signs 17 0x54315421432121303210429621966194649361936392423163904395925354919051)) = box18909_0_gram122_run0 := by decide +kernel

private theorem box18909_0_gram122_run : box18909_0_gram120_right.bind (run row18909Orientation.signs 17 0x54315421432121303210429621966194649361936392423163904395925354919051) = box18909_0_gram122_run0 :=
  box18909_0_gram122_run0_eq

def box18909_0_gram122 : Tree 12 := .close 17 0x54315421432121303210429621966194649361936392423163904395925354919051
private theorem box18909_0_gram122_checked : box18909_0_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram120_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram122_run (by decide +kernel)

def box18909_0_gram120 : Tree 12 := .split 0 0x0 5 9 (66460131810150) box18909_0_gram121 box18909_0_gram122
private theorem box18909_0_gram120_checked : box18909_0_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram119_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram120_run box18909_0_gram120_left_eq box18909_0_gram120_right_eq box18909_0_gram121_checked box18909_0_gram122_checked

private def box18909_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram119_right.bind (run row18909Orientation.signs 21 0x219661956194659392636453615265326591639132102196619465936493619363926390609292534391))).map Grid.toRows)
private def box18909_0_gram123_run0 : Option (Grid 12) := box18909_0_gram123_run0Rows.map Grid.ofRows
private theorem box18909_0_gram123_run0_eq : (box18909_0_gram119_right.bind (run row18909Orientation.signs 21 0x219661956194659392636453615265326591639132102196619465936493619363926390609292534391)) = box18909_0_gram123_run0 := by decide +kernel

private theorem box18909_0_gram123_run : box18909_0_gram119_right.bind (run row18909Orientation.signs 21 0x219661956194659392636453615265326591639132102196619465936493619363926390609292534391) = box18909_0_gram123_run0 :=
  box18909_0_gram123_run0_eq

def box18909_0_gram123 : Tree 12 := .close 21 0x219661956194659392636453615265326591639132102196619465936493619363926390609292534391
private theorem box18909_0_gram123_checked : box18909_0_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram119_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram123_run (by decide +kernel)

def box18909_0_gram119 : Tree 12 := .split 2 0x54919051 3 9 (-37428308195352) box18909_0_gram120 box18909_0_gram123
private theorem box18909_0_gram119_checked : box18909_0_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram118_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram119_run box18909_0_gram119_left_eq box18909_0_gram119_right_eq box18909_0_gram120_checked box18909_0_gram123_checked

private def box18909_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram118_right.bind (run row18909Orientation.signs 8 0x90519174925374915491719491747491))).map Grid.toRows)
private def box18909_0_gram124_run0 : Option (Grid 12) := box18909_0_gram124_run0Rows.map Grid.ofRows
private theorem box18909_0_gram124_run0_eq : (box18909_0_gram118_right.bind (run row18909Orientation.signs 8 0x90519174925374915491719491747491)) = box18909_0_gram124_run0 := by decide +kernel

private theorem box18909_0_gram124_run : box18909_0_gram118_right.bind (run row18909Orientation.signs 8 0x90519174925374915491719491747491) = box18909_0_gram124_run0 :=
  box18909_0_gram124_run0_eq

private def box18909_0_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram124_run0 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram124_left : Option (Grid 12) := box18909_0_gram124_leftRows.map Grid.ofRows
private theorem box18909_0_gram124_left_eq : splitChild? row18909Orientation.signs box18909_0_gram124_run0 0 0 3 9 (-37428308195352) false = box18909_0_gram124_left := by decide +kernel

private def box18909_0_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram124_run0 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram124_right : Option (Grid 12) := box18909_0_gram124_rightRows.map Grid.ofRows
private theorem box18909_0_gram124_right_eq : splitChild? row18909Orientation.signs box18909_0_gram124_run0 0 0 3 9 (-37428308195352) true = box18909_0_gram124_right := by decide +kernel

private def box18909_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram124_left.bind (run row18909Orientation.signs 18 0x653265916391321021966194649361936392435163903210925321536092539195319031))).map Grid.toRows)
private def box18909_0_gram125_run0 : Option (Grid 12) := box18909_0_gram125_run0Rows.map Grid.ofRows
private theorem box18909_0_gram125_run0_eq : (box18909_0_gram124_left.bind (run row18909Orientation.signs 18 0x653265916391321021966194649361936392435163903210925321536092539195319031)) = box18909_0_gram125_run0 := by decide +kernel

private theorem box18909_0_gram125_run : box18909_0_gram124_left.bind (run row18909Orientation.signs 18 0x653265916391321021966194649361936392435163903210925321536092539195319031) = box18909_0_gram125_run0 :=
  box18909_0_gram125_run0_eq

def box18909_0_gram125 : Tree 12 := .close 18 0x653265916391321021966194649361936392435163903210925321536092539195319031
private theorem box18909_0_gram125_checked : box18909_0_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram124_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram125_run (by decide +kernel)

private def box18909_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram124_right.bind (run row18909Orientation.signs 24 0x106363526152605250426532659163914231502121303210429621966194649361936392639043959253609253919031))).map Grid.toRows)
private def box18909_0_gram126_run0 : Option (Grid 12) := box18909_0_gram126_run0Rows.map Grid.ofRows
private theorem box18909_0_gram126_run0_eq : (box18909_0_gram124_right.bind (run row18909Orientation.signs 24 0x106363526152605250426532659163914231502121303210429621966194649361936392639043959253609253919031)) = box18909_0_gram126_run0 := by decide +kernel

private theorem box18909_0_gram126_run : box18909_0_gram124_right.bind (run row18909Orientation.signs 24 0x106363526152605250426532659163914231502121303210429621966194649361936392639043959253609253919031) = box18909_0_gram126_run0 :=
  box18909_0_gram126_run0_eq

def box18909_0_gram126 : Tree 12 := .close 24 0x106363526152605250426532659163914231502121303210429621966194649361936392639043959253609253919031
private theorem box18909_0_gram126_checked : box18909_0_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram124_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram126_run (by decide +kernel)

def box18909_0_gram124 : Tree 12 := .split 8 0x90519174925374915491719491747491 3 9 (-37428308195352) box18909_0_gram125 box18909_0_gram126
private theorem box18909_0_gram124_checked : box18909_0_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram118_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram124_run box18909_0_gram124_left_eq box18909_0_gram124_right_eq box18909_0_gram125_checked box18909_0_gram126_checked

def box18909_0_gram118 : Tree 12 := .split 1 0x4395 1 9 (108831982392899) box18909_0_gram119 box18909_0_gram124
private theorem box18909_0_gram118_checked : box18909_0_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram117_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram118_run box18909_0_gram118_left_eq box18909_0_gram118_right_eq box18909_0_gram119_checked box18909_0_gram124_checked

private def box18909_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram117_right.bind (run row18909Orientation.signs 2 0x43959051))).map Grid.toRows)
private def box18909_0_gram127_run0 : Option (Grid 12) := box18909_0_gram127_run0Rows.map Grid.ofRows
private theorem box18909_0_gram127_run0_eq : (box18909_0_gram117_right.bind (run row18909Orientation.signs 2 0x43959051)) = box18909_0_gram127_run0 := by decide +kernel

private theorem box18909_0_gram127_run : box18909_0_gram117_right.bind (run row18909Orientation.signs 2 0x43959051) = box18909_0_gram127_run0 :=
  box18909_0_gram127_run0_eq

private def box18909_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram127_run0 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram127_left : Option (Grid 12) := box18909_0_gram127_leftRows.map Grid.ofRows
private theorem box18909_0_gram127_left_eq : splitChild? row18909Orientation.signs box18909_0_gram127_run0 0 0 1 9 (108831982392899) false = box18909_0_gram127_left := by decide +kernel

private def box18909_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram127_run0 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram127_right : Option (Grid 12) := box18909_0_gram127_rightRows.map Grid.ofRows
private theorem box18909_0_gram127_right_eq : splitChild? row18909Orientation.signs box18909_0_gram127_run0 0 0 1 9 (108831982392899) true = box18909_0_gram127_right := by decide +kernel

private theorem box18909_0_gram128_run : box18909_0_gram127_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram127_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram127_left

private def box18909_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram127_left 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram128_left : Option (Grid 12) := box18909_0_gram128_leftRows.map Grid.ofRows
private theorem box18909_0_gram128_left_eq : splitChild? row18909Orientation.signs box18909_0_gram127_left 0 0 3 9 (-37428308195352) false = box18909_0_gram128_left := by decide +kernel

private def box18909_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram127_left 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram128_right : Option (Grid 12) := box18909_0_gram128_rightRows.map Grid.ofRows
private theorem box18909_0_gram128_right_eq : splitChild? row18909Orientation.signs box18909_0_gram127_left 0 0 3 9 (-37428308195352) true = box18909_0_gram128_right := by decide +kernel

private def box18909_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram128_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_0_gram129_run0 : Option (Grid 12) := box18909_0_gram129_run0Rows.map Grid.ofRows
private theorem box18909_0_gram129_run0_eq : (box18909_0_gram128_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_0_gram129_run0 := by decide +kernel

private theorem box18909_0_gram129_run : box18909_0_gram128_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_0_gram129_run0 :=
  box18909_0_gram129_run0_eq

private def box18909_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram129_run0 0 0 5 9 (105802185305948) false).map Grid.toRows)
private def box18909_0_gram129_left : Option (Grid 12) := box18909_0_gram129_leftRows.map Grid.ofRows
private theorem box18909_0_gram129_left_eq : splitChild? row18909Orientation.signs box18909_0_gram129_run0 0 0 5 9 (105802185305948) false = box18909_0_gram129_left := by decide +kernel

private def box18909_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram129_run0 0 0 5 9 (105802185305948) true).map Grid.toRows)
private def box18909_0_gram129_right : Option (Grid 12) := box18909_0_gram129_rightRows.map Grid.ofRows
private theorem box18909_0_gram129_right_eq : splitChild? row18909Orientation.signs box18909_0_gram129_run0 0 0 5 9 (105802185305948) true = box18909_0_gram129_right := by decide +kernel

private def box18909_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram129_left.bind (run row18909Orientation.signs 14 0x92414231213032104296219661946493619363926390609292539051))).map Grid.toRows)
private def box18909_0_gram130_run0 : Option (Grid 12) := box18909_0_gram130_run0Rows.map Grid.ofRows
private theorem box18909_0_gram130_run0_eq : (box18909_0_gram129_left.bind (run row18909Orientation.signs 14 0x92414231213032104296219661946493619363926390609292539051)) = box18909_0_gram130_run0 := by decide +kernel

private theorem box18909_0_gram130_run : box18909_0_gram129_left.bind (run row18909Orientation.signs 14 0x92414231213032104296219661946493619363926390609292539051) = box18909_0_gram130_run0 :=
  box18909_0_gram130_run0_eq

def box18909_0_gram130 : Tree 12 := .close 14 0x92414231213032104296219661946493619363926390609292539051
private theorem box18909_0_gram130_checked : box18909_0_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram130_run (by decide +kernel)

private def box18909_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram129_right.bind (run row18909Orientation.signs 4 0x6593639063959253))).map Grid.toRows)
private def box18909_0_gram131_run0 : Option (Grid 12) := box18909_0_gram131_run0Rows.map Grid.ofRows
private theorem box18909_0_gram131_run0_eq : (box18909_0_gram129_right.bind (run row18909Orientation.signs 4 0x6593639063959253)) = box18909_0_gram131_run0 := by decide +kernel

private theorem box18909_0_gram131_run : box18909_0_gram129_right.bind (run row18909Orientation.signs 4 0x6593639063959253) = box18909_0_gram131_run0 :=
  box18909_0_gram131_run0_eq

private def box18909_0_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram131_run0 0 0 1 9 (93578343501645) false).map Grid.toRows)
private def box18909_0_gram131_left : Option (Grid 12) := box18909_0_gram131_leftRows.map Grid.ofRows
private theorem box18909_0_gram131_left_eq : splitChild? row18909Orientation.signs box18909_0_gram131_run0 0 0 1 9 (93578343501645) false = box18909_0_gram131_left := by decide +kernel

private def box18909_0_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram131_run0 0 0 1 9 (93578343501645) true).map Grid.toRows)
private def box18909_0_gram131_right : Option (Grid 12) := box18909_0_gram131_rightRows.map Grid.ofRows
private theorem box18909_0_gram131_right_eq : splitChild? row18909Orientation.signs box18909_0_gram131_run0 0 0 1 9 (93578343501645) true = box18909_0_gram131_right := by decide +kernel

private def box18909_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram131_left.bind (run row18909Orientation.signs 13 0x6194645363926192615265329231213032102193925354915391))).map Grid.toRows)
private def box18909_0_gram132_run0 : Option (Grid 12) := box18909_0_gram132_run0Rows.map Grid.ofRows
private theorem box18909_0_gram132_run0_eq : (box18909_0_gram131_left.bind (run row18909Orientation.signs 13 0x6194645363926192615265329231213032102193925354915391)) = box18909_0_gram132_run0 := by decide +kernel

private theorem box18909_0_gram132_run : box18909_0_gram131_left.bind (run row18909Orientation.signs 13 0x6194645363926192615265329231213032102193925354915391) = box18909_0_gram132_run0 :=
  box18909_0_gram132_run0_eq

def box18909_0_gram132 : Tree 12 := .close 13 0x6194645363926192615265329231213032102193925354915391
private theorem box18909_0_gram132_checked : box18909_0_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram131_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram132_run (by decide +kernel)

private def box18909_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram131_right.bind (run row18909Orientation.signs 15 0x429664539253653263914231213061946453639032905491439190519031))).map Grid.toRows)
private def box18909_0_gram133_run0 : Option (Grid 12) := box18909_0_gram133_run0Rows.map Grid.ofRows
private theorem box18909_0_gram133_run0_eq : (box18909_0_gram131_right.bind (run row18909Orientation.signs 15 0x429664539253653263914231213061946453639032905491439190519031)) = box18909_0_gram133_run0 := by decide +kernel

private theorem box18909_0_gram133_run : box18909_0_gram131_right.bind (run row18909Orientation.signs 15 0x429664539253653263914231213061946453639032905491439190519031) = box18909_0_gram133_run0 :=
  box18909_0_gram133_run0_eq

def box18909_0_gram133 : Tree 12 := .close 15 0x429664539253653263914231213061946453639032905491439190519031
private theorem box18909_0_gram133_checked : box18909_0_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram131_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram133_run (by decide +kernel)

def box18909_0_gram131 : Tree 12 := .split 4 0x6593639063959253 1 9 (93578343501645) box18909_0_gram132 box18909_0_gram133
private theorem box18909_0_gram131_checked : box18909_0_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram129_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram131_run box18909_0_gram131_left_eq box18909_0_gram131_right_eq box18909_0_gram132_checked box18909_0_gram133_checked

def box18909_0_gram129 : Tree 12 := .split 2 0x43919031 5 9 (105802185305948) box18909_0_gram130 box18909_0_gram131
private theorem box18909_0_gram129_checked : box18909_0_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram128_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram129_run box18909_0_gram129_left_eq box18909_0_gram129_right_eq box18909_0_gram130_checked box18909_0_gram131_checked

private def box18909_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram128_right.bind (run row18909Orientation.signs 12 0x429664936392923142316390213032102193925343919031))).map Grid.toRows)
private def box18909_0_gram134_run0 : Option (Grid 12) := box18909_0_gram134_run0Rows.map Grid.ofRows
private theorem box18909_0_gram134_run0_eq : (box18909_0_gram128_right.bind (run row18909Orientation.signs 12 0x429664936392923142316390213032102193925343919031)) = box18909_0_gram134_run0 := by decide +kernel

private theorem box18909_0_gram134_run : box18909_0_gram128_right.bind (run row18909Orientation.signs 12 0x429664936392923142316390213032102193925343919031) = box18909_0_gram134_run0 :=
  box18909_0_gram134_run0_eq

def box18909_0_gram134 : Tree 12 := .close 12 0x429664936392923142316390213032102193925343919031
private theorem box18909_0_gram134_checked : box18909_0_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram128_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram134_run (by decide +kernel)

def box18909_0_gram128 : Tree 12 := .split 0 0x0 3 9 (-37428308195352) box18909_0_gram129 box18909_0_gram134
private theorem box18909_0_gram128_checked : box18909_0_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram127_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram128_run box18909_0_gram128_left_eq box18909_0_gram128_right_eq box18909_0_gram129_checked box18909_0_gram134_checked

private def box18909_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram127_right.bind (run row18909Orientation.signs 7 0x6194917474914371719491747491))).map Grid.toRows)
private def box18909_0_gram135_run0 : Option (Grid 12) := box18909_0_gram135_run0Rows.map Grid.ofRows
private theorem box18909_0_gram135_run0_eq : (box18909_0_gram127_right.bind (run row18909Orientation.signs 7 0x6194917474914371719491747491)) = box18909_0_gram135_run0 := by decide +kernel

private theorem box18909_0_gram135_run : box18909_0_gram127_right.bind (run row18909Orientation.signs 7 0x6194917474914371719491747491) = box18909_0_gram135_run0 :=
  box18909_0_gram135_run0_eq

private def box18909_0_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram135_run0 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram135_left : Option (Grid 12) := box18909_0_gram135_leftRows.map Grid.ofRows
private theorem box18909_0_gram135_left_eq : splitChild? row18909Orientation.signs box18909_0_gram135_run0 0 0 3 9 (-37428308195352) false = box18909_0_gram135_left := by decide +kernel

private def box18909_0_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram135_run0 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram135_right : Option (Grid 12) := box18909_0_gram135_rightRows.map Grid.ofRows
private theorem box18909_0_gram135_right_eq : splitChild? row18909Orientation.signs box18909_0_gram135_run0 0 0 3 9 (-37428308195352) true = box18909_0_gram135_right := by decide +kernel

private theorem box18909_0_gram136_run : box18909_0_gram135_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram135_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram135_left

private def box18909_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram135_left 0 0 5 9 (105802185305948) false).map Grid.toRows)
private def box18909_0_gram136_left : Option (Grid 12) := box18909_0_gram136_leftRows.map Grid.ofRows
private theorem box18909_0_gram136_left_eq : splitChild? row18909Orientation.signs box18909_0_gram135_left 0 0 5 9 (105802185305948) false = box18909_0_gram136_left := by decide +kernel

private def box18909_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram135_left 0 0 5 9 (105802185305948) true).map Grid.toRows)
private def box18909_0_gram136_right : Option (Grid 12) := box18909_0_gram136_rightRows.map Grid.ofRows
private theorem box18909_0_gram136_right_eq : splitChild? row18909Orientation.signs box18909_0_gram135_left 0 0 5 9 (105802185305948) true = box18909_0_gram136_right := by decide +kernel

private def box18909_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram136_left.bind (run row18909Orientation.signs 18 0x543243212130321042962196619464936193639242316390609243519051925354915391))).map Grid.toRows)
private def box18909_0_gram137_run0 : Option (Grid 12) := box18909_0_gram137_run0Rows.map Grid.ofRows
private theorem box18909_0_gram137_run0_eq : (box18909_0_gram136_left.bind (run row18909Orientation.signs 18 0x543243212130321042962196619464936193639242316390609243519051925354915391)) = box18909_0_gram137_run0 := by decide +kernel

private theorem box18909_0_gram137_run : box18909_0_gram136_left.bind (run row18909Orientation.signs 18 0x543243212130321042962196619464936193639242316390609243519051925354915391) = box18909_0_gram137_run0 :=
  box18909_0_gram137_run0_eq

def box18909_0_gram137 : Tree 12 := .close 18 0x543243212130321042962196619464936193639242316390609243519051925354915391
private theorem box18909_0_gram137_checked : box18909_0_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram136_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram137_run (by decide +kernel)

private def box18909_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram136_right.bind (run row18909Orientation.signs 6 0x659363906092639592539051))).map Grid.toRows)
private def box18909_0_gram138_run0 : Option (Grid 12) := box18909_0_gram138_run0Rows.map Grid.ofRows
private theorem box18909_0_gram138_run0_eq : (box18909_0_gram136_right.bind (run row18909Orientation.signs 6 0x659363906092639592539051)) = box18909_0_gram138_run0 := by decide +kernel

private theorem box18909_0_gram138_run : box18909_0_gram136_right.bind (run row18909Orientation.signs 6 0x659363906092639592539051) = box18909_0_gram138_run0 :=
  box18909_0_gram138_run0_eq

private def box18909_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram138_run0 0 0 1 9 (122231588329511) false).map Grid.toRows)
private def box18909_0_gram138_left : Option (Grid 12) := box18909_0_gram138_leftRows.map Grid.ofRows
private theorem box18909_0_gram138_left_eq : splitChild? row18909Orientation.signs box18909_0_gram138_run0 0 0 1 9 (122231588329511) false = box18909_0_gram138_left := by decide +kernel

private def box18909_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram138_run0 0 0 1 9 (122231588329511) true).map Grid.toRows)
private def box18909_0_gram138_right : Option (Grid 12) := box18909_0_gram138_rightRows.map Grid.ofRows
private theorem box18909_0_gram138_right_eq : splitChild? row18909Orientation.signs box18909_0_gram138_run0 0 0 1 9 (122231588329511) true = box18909_0_gram138_right := by decide +kernel

private def box18909_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram138_left.bind (run row18909Orientation.signs 14 0x42966453653263914231639032906194645360925491439190519031))).map Grid.toRows)
private def box18909_0_gram139_run0 : Option (Grid 12) := box18909_0_gram139_run0Rows.map Grid.ofRows
private theorem box18909_0_gram139_run0_eq : (box18909_0_gram138_left.bind (run row18909Orientation.signs 14 0x42966453653263914231639032906194645360925491439190519031)) = box18909_0_gram139_run0 := by decide +kernel

private theorem box18909_0_gram139_run : box18909_0_gram138_left.bind (run row18909Orientation.signs 14 0x42966453653263914231639032906194645360925491439190519031) = box18909_0_gram139_run0 :=
  box18909_0_gram139_run0_eq

def box18909_0_gram139 : Tree 12 := .close 14 0x42966453653263914231639032906194645360925491439190519031
private theorem box18909_0_gram139_checked : box18909_0_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram139_run (by decide +kernel)

private def box18909_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram138_right.bind (run row18909Orientation.signs 11 0x92419240429664534253653254916391539143919051))).map Grid.toRows)
private def box18909_0_gram140_run0 : Option (Grid 12) := box18909_0_gram140_run0Rows.map Grid.ofRows
private theorem box18909_0_gram140_run0_eq : (box18909_0_gram138_right.bind (run row18909Orientation.signs 11 0x92419240429664534253653254916391539143919051)) = box18909_0_gram140_run0 := by decide +kernel

private theorem box18909_0_gram140_run : box18909_0_gram138_right.bind (run row18909Orientation.signs 11 0x92419240429664534253653254916391539143919051) = box18909_0_gram140_run0 :=
  box18909_0_gram140_run0_eq

def box18909_0_gram140 : Tree 12 := .close 11 0x92419240429664534253653254916391539143919051
private theorem box18909_0_gram140_checked : box18909_0_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram140_run (by decide +kernel)

def box18909_0_gram138 : Tree 12 := .split 6 0x659363906092639592539051 1 9 (122231588329511) box18909_0_gram139 box18909_0_gram140
private theorem box18909_0_gram138_checked : box18909_0_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram136_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram138_run box18909_0_gram138_left_eq box18909_0_gram138_right_eq box18909_0_gram139_checked box18909_0_gram140_checked

def box18909_0_gram136 : Tree 12 := .split 0 0x0 5 9 (105802185305948) box18909_0_gram137 box18909_0_gram138
private theorem box18909_0_gram136_checked : box18909_0_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram135_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram136_run box18909_0_gram136_left_eq box18909_0_gram136_right_eq box18909_0_gram137_checked box18909_0_gram138_checked

private def box18909_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram135_right.bind (run row18909Orientation.signs 3 0x423192534391))).map Grid.toRows)
private def box18909_0_gram141_run0 : Option (Grid 12) := box18909_0_gram141_run0Rows.map Grid.ofRows
private theorem box18909_0_gram141_run0_eq : (box18909_0_gram135_right.bind (run row18909Orientation.signs 3 0x423192534391)) = box18909_0_gram141_run0 := by decide +kernel

private theorem box18909_0_gram141_run : box18909_0_gram135_right.bind (run row18909Orientation.signs 3 0x423192534391) = box18909_0_gram141_run0 :=
  box18909_0_gram141_run0_eq

private def box18909_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram141_run0 0 0 5 9 (105802185305948) false).map Grid.toRows)
private def box18909_0_gram141_left : Option (Grid 12) := box18909_0_gram141_leftRows.map Grid.ofRows
private theorem box18909_0_gram141_left_eq : splitChild? row18909Orientation.signs box18909_0_gram141_run0 0 0 5 9 (105802185305948) false = box18909_0_gram141_left := by decide +kernel

private def box18909_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram141_run0 0 0 5 9 (105802185305948) true).map Grid.toRows)
private def box18909_0_gram141_right : Option (Grid 12) := box18909_0_gram141_rightRows.map Grid.ofRows
private theorem box18909_0_gram141_right_eq : splitChild? row18909Orientation.signs box18909_0_gram141_run0 0 0 5 9 (105802185305948) true = box18909_0_gram141_right := by decide +kernel

private def box18909_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram141_left.bind (run row18909Orientation.signs 11 0x43214296219661946493619363926390925360929051))).map Grid.toRows)
private def box18909_0_gram142_run0 : Option (Grid 12) := box18909_0_gram142_run0Rows.map Grid.ofRows
private theorem box18909_0_gram142_run0_eq : (box18909_0_gram141_left.bind (run row18909Orientation.signs 11 0x43214296219661946493619363926390925360929051)) = box18909_0_gram142_run0 := by decide +kernel

private theorem box18909_0_gram142_run : box18909_0_gram141_left.bind (run row18909Orientation.signs 11 0x43214296219661946493619363926390925360929051) = box18909_0_gram142_run0 :=
  box18909_0_gram142_run0_eq

def box18909_0_gram142 : Tree 12 := .close 11 0x43214296219661946493619363926390925360929051
private theorem box18909_0_gram142_checked : box18909_0_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram141_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram142_run (by decide +kernel)

private def box18909_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram141_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390609292539051))).map Grid.toRows)
private def box18909_0_gram143_run0 : Option (Grid 12) := box18909_0_gram143_run0Rows.map Grid.ofRows
private theorem box18909_0_gram143_run0_eq : (box18909_0_gram141_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390609292539051)) = box18909_0_gram143_run0 := by decide +kernel

private theorem box18909_0_gram143_run : box18909_0_gram141_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390609292539051) = box18909_0_gram143_run0 :=
  box18909_0_gram143_run0_eq

def box18909_0_gram143 : Tree 12 := .close 13 0x4321213032104296219661946493619363926390609292539051
private theorem box18909_0_gram143_checked : box18909_0_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram141_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram143_run (by decide +kernel)

def box18909_0_gram141 : Tree 12 := .split 3 0x423192534391 5 9 (105802185305948) box18909_0_gram142 box18909_0_gram143
private theorem box18909_0_gram141_checked : box18909_0_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram135_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram141_run box18909_0_gram141_left_eq box18909_0_gram141_right_eq box18909_0_gram142_checked box18909_0_gram143_checked

def box18909_0_gram135 : Tree 12 := .split 7 0x6194917474914371719491747491 3 9 (-37428308195352) box18909_0_gram136 box18909_0_gram141
private theorem box18909_0_gram135_checked : box18909_0_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram135_run box18909_0_gram135_left_eq box18909_0_gram135_right_eq box18909_0_gram136_checked box18909_0_gram141_checked

def box18909_0_gram127 : Tree 12 := .split 2 0x43959051 1 9 (108831982392899) box18909_0_gram128 box18909_0_gram135
private theorem box18909_0_gram127_checked : box18909_0_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram117_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram127_run box18909_0_gram127_left_eq box18909_0_gram127_right_eq box18909_0_gram128_checked box18909_0_gram135_checked

def box18909_0_gram117 : Tree 12 := .split 0 0x0 5 9 (86131158558049) box18909_0_gram118 box18909_0_gram127
private theorem box18909_0_gram117_checked : box18909_0_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram101_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram117_run box18909_0_gram117_left_eq box18909_0_gram117_right_eq box18909_0_gram118_checked box18909_0_gram127_checked

def box18909_0_gram101 : Tree 12 := .split 6 0x917474915491917474919174 3 9 (-61246738316794) box18909_0_gram102 box18909_0_gram117
theorem box18909_0_gram101_checked : box18909_0_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram75_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram101_run box18909_0_gram101_left_eq box18909_0_gram101_right_eq box18909_0_gram102_checked box18909_0_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
