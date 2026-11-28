module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_8_gram84_run : box18909_8_gram46_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram46_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram46_right

private def box18909_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram46_right 0 0 5 9 (28454588107406) false).map Grid.toRows)
private def box18909_8_gram84_left : Option (Grid 12) := box18909_8_gram84_leftRows.map Grid.ofRows
private theorem box18909_8_gram84_left_eq : splitChild? row18909Orientation.signs box18909_8_gram46_right 0 0 5 9 (28454588107406) false = box18909_8_gram84_left := by decide +kernel

private def box18909_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram46_right 0 0 5 9 (28454588107406) true).map Grid.toRows)
private def box18909_8_gram84_right : Option (Grid 12) := box18909_8_gram84_rightRows.map Grid.ofRows
private theorem box18909_8_gram84_right_eq : splitChild? row18909Orientation.signs box18909_8_gram46_right 0 0 5 9 (28454588107406) true = box18909_8_gram84_right := by decide +kernel

private theorem box18909_8_gram85_run : box18909_8_gram84_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram84_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram84_left

private def box18909_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram84_left 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram85_left : Option (Grid 12) := box18909_8_gram85_leftRows.map Grid.ofRows
private theorem box18909_8_gram85_left_eq : splitChild? row18909Orientation.signs box18909_8_gram84_left 0 0 1 9 (52557062044436) false = box18909_8_gram85_left := by decide +kernel

private def box18909_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram84_left 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram85_right : Option (Grid 12) := box18909_8_gram85_rightRows.map Grid.ofRows
private theorem box18909_8_gram85_right_eq : splitChild? row18909Orientation.signs box18909_8_gram84_left 0 0 1 9 (52557062044436) true = box18909_8_gram85_right := by decide +kernel

private def box18909_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram85_left.bind (run row18909Orientation.signs 15 0x925360929051502121303210925321533210503121303210619421535391))).map Grid.toRows)
private def box18909_8_gram86_run0 : Option (Grid 12) := box18909_8_gram86_run0Rows.map Grid.ofRows
private theorem box18909_8_gram86_run0_eq : (box18909_8_gram85_left.bind (run row18909Orientation.signs 15 0x925360929051502121303210925321533210503121303210619421535391)) = box18909_8_gram86_run0 := by decide +kernel

private theorem box18909_8_gram86_run : box18909_8_gram85_left.bind (run row18909Orientation.signs 15 0x925360929051502121303210925321533210503121303210619421535391) = box18909_8_gram86_run0 :=
  box18909_8_gram86_run0_eq

private def box18909_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram86_run0 0 0 3 9 (-41548165205665) false).map Grid.toRows)
private def box18909_8_gram86_left : Option (Grid 12) := box18909_8_gram86_leftRows.map Grid.ofRows
private theorem box18909_8_gram86_left_eq : splitChild? row18909Orientation.signs box18909_8_gram86_run0 0 0 3 9 (-41548165205665) false = box18909_8_gram86_left := by decide +kernel

private def box18909_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram86_run0 0 0 3 9 (-41548165205665) true).map Grid.toRows)
private def box18909_8_gram86_right : Option (Grid 12) := box18909_8_gram86_rightRows.map Grid.ofRows
private theorem box18909_8_gram86_right_eq : splitChild? row18909Orientation.signs box18909_8_gram86_run0 0 0 3 9 (-41548165205665) true = box18909_8_gram86_right := by decide +kernel

private def box18909_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram86_left.bind (run row18909Orientation.signs 6 0x639776936392639061203210))).map Grid.toRows)
private def box18909_8_gram87_run0 : Option (Grid 12) := box18909_8_gram87_run0Rows.map Grid.ofRows
private theorem box18909_8_gram87_run0_eq : (box18909_8_gram86_left.bind (run row18909Orientation.signs 6 0x639776936392639061203210)) = box18909_8_gram87_run0 := by decide +kernel

private theorem box18909_8_gram87_run : box18909_8_gram86_left.bind (run row18909Orientation.signs 6 0x639776936392639061203210) = box18909_8_gram87_run0 :=
  box18909_8_gram87_run0_eq

private def box18909_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram87_run0 0 0 5 9 (12114808718837) false).map Grid.toRows)
private def box18909_8_gram87_left : Option (Grid 12) := box18909_8_gram87_leftRows.map Grid.ofRows
private theorem box18909_8_gram87_left_eq : splitChild? row18909Orientation.signs box18909_8_gram87_run0 0 0 5 9 (12114808718837) false = box18909_8_gram87_left := by decide +kernel

private def box18909_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram87_run0 0 0 5 9 (12114808718837) true).map Grid.toRows)
private def box18909_8_gram87_right : Option (Grid 12) := box18909_8_gram87_rightRows.map Grid.ofRows
private theorem box18909_8_gram87_right_eq : splitChild? row18909Orientation.signs box18909_8_gram87_run0 0 0 5 9 (12114808718837) true = box18909_8_gram87_right := by decide +kernel

private def box18909_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram87_left.bind (run row18909Orientation.signs 10 0x6172769161727691439572939253725354915391))).map Grid.toRows)
private def box18909_8_gram88_run0 : Option (Grid 12) := box18909_8_gram88_run0Rows.map Grid.ofRows
private theorem box18909_8_gram88_run0_eq : (box18909_8_gram87_left.bind (run row18909Orientation.signs 10 0x6172769161727691439572939253725354915391)) = box18909_8_gram88_run0 := by decide +kernel

private theorem box18909_8_gram88_run : box18909_8_gram87_left.bind (run row18909Orientation.signs 10 0x6172769161727691439572939253725354915391) = box18909_8_gram88_run0 :=
  box18909_8_gram88_run0_eq

private def box18909_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram88_run0 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram88_left : Option (Grid 12) := box18909_8_gram88_leftRows.map Grid.ofRows
private theorem box18909_8_gram88_left_eq : splitChild? row18909Orientation.signs box18909_8_gram88_run0 0 0 1 9 (37394048221264) false = box18909_8_gram88_left := by decide +kernel

private def box18909_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram88_run0 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram88_right : Option (Grid 12) := box18909_8_gram88_rightRows.map Grid.ofRows
private theorem box18909_8_gram88_right_eq : splitChild? row18909Orientation.signs box18909_8_gram88_run0 0 0 1 9 (37394048221264) true = box18909_8_gram88_right := by decide +kernel

private def box18909_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram88_left.bind (run row18909Orientation.signs 32 0x5142543242515341542143214280213082964296869564959853925365328231865085408140321021536052653265916491405185415031502121303210619421536172549153917291))).map Grid.toRows)
private def box18909_8_gram89_run0 : Option (Grid 12) := box18909_8_gram89_run0Rows.map Grid.ofRows
private theorem box18909_8_gram89_run0_eq : (box18909_8_gram88_left.bind (run row18909Orientation.signs 32 0x5142543242515341542143214280213082964296869564959853925365328231865085408140321021536052653265916491405185415031502121303210619421536172549153917291)) = box18909_8_gram89_run0 := by decide +kernel

private def box18909_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram89_run0.bind (run row18909Orientation.signs 5 0x51425432425153415421))).map Grid.toRows)
private def box18909_8_gram89_run32 : Option (Grid 12) := box18909_8_gram89_run32Rows.map Grid.ofRows
private theorem box18909_8_gram89_run32_eq : (box18909_8_gram89_run0.bind (run row18909Orientation.signs 5 0x51425432425153415421)) = box18909_8_gram89_run32 := by decide +kernel

private theorem box18909_8_gram89_run : box18909_8_gram88_left.bind (run row18909Orientation.signs 37 0x5142543242515341542143214280213082964296869564959853925365328231865085408140321021536052653265916491405185415031502121303210619421536172549153917291) = box18909_8_gram89_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x5142543242515341542143214280213082964296869564959853925365328231865085408140321021536052653265916491405185415031502121303210619421536172549153917291 box18909_8_gram89_run0_eq (box18909_8_gram89_run32_eq)

def box18909_8_gram89 : Tree 12 := .close 37 0x5142543242515341542143214280213082964296869564959853925365328231865085408140321021536052653265916491405185415031502121303210619421536172549153917291
private theorem box18909_8_gram89_checked : box18909_8_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram89_run (by decide +kernel)

private def box18909_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram88_right.bind (run row18909Orientation.signs 11 0x72617231213032102196619464936352769165915391))).map Grid.toRows)
private def box18909_8_gram90_run0 : Option (Grid 12) := box18909_8_gram90_run0Rows.map Grid.ofRows
private theorem box18909_8_gram90_run0_eq : (box18909_8_gram88_right.bind (run row18909Orientation.signs 11 0x72617231213032102196619464936352769165915391)) = box18909_8_gram90_run0 := by decide +kernel

private theorem box18909_8_gram90_run : box18909_8_gram88_right.bind (run row18909Orientation.signs 11 0x72617231213032102196619464936352769165915391) = box18909_8_gram90_run0 :=
  box18909_8_gram90_run0_eq

def box18909_8_gram90 : Tree 12 := .close 11 0x72617231213032102196619464936352769165915391
private theorem box18909_8_gram90_checked : box18909_8_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram90_run (by decide +kernel)

def box18909_8_gram88 : Tree 12 := .split 10 0x6172769161727691439572939253725354915391 1 9 (37394048221264) box18909_8_gram89 box18909_8_gram90
private theorem box18909_8_gram88_checked : box18909_8_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram88_run box18909_8_gram88_left_eq box18909_8_gram88_right_eq box18909_8_gram89_checked box18909_8_gram90_checked

private def box18909_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram87_right.bind (run row18909Orientation.signs 22 0x4296617276917293925321536172769121303210215361727691729121303210439572939253215354915391))).map Grid.toRows)
private def box18909_8_gram91_run0 : Option (Grid 12) := box18909_8_gram91_run0Rows.map Grid.ofRows
private theorem box18909_8_gram91_run0_eq : (box18909_8_gram87_right.bind (run row18909Orientation.signs 22 0x4296617276917293925321536172769121303210215361727691729121303210439572939253215354915391)) = box18909_8_gram91_run0 := by decide +kernel

private theorem box18909_8_gram91_run : box18909_8_gram87_right.bind (run row18909Orientation.signs 22 0x4296617276917293925321536172769121303210215361727691729121303210439572939253215354915391) = box18909_8_gram91_run0 :=
  box18909_8_gram91_run0_eq

private def box18909_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram91_run0 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram91_left : Option (Grid 12) := box18909_8_gram91_leftRows.map Grid.ofRows
private theorem box18909_8_gram91_left_eq : splitChild? row18909Orientation.signs box18909_8_gram91_run0 0 0 1 9 (37394048221264) false = box18909_8_gram91_left := by decide +kernel

private def box18909_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram91_run0 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram91_right : Option (Grid 12) := box18909_8_gram91_rightRows.map Grid.ofRows
private theorem box18909_8_gram91_right_eq : splitChild? row18909Orientation.signs box18909_8_gram91_run0 0 0 1 9 (37394048221264) true = box18909_8_gram91_right := by decide +kernel

private def box18909_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram91_left.bind (run row18909Orientation.signs 32 0x824082964296649586949853925385436472653274327691659174916391729143519251405185415431423150315321432150212130321042966495439561947293719392532153617276916591649154915391729121303210))).map Grid.toRows)
private def box18909_8_gram92_run0 : Option (Grid 12) := box18909_8_gram92_run0Rows.map Grid.ofRows
private theorem box18909_8_gram92_run0_eq : (box18909_8_gram91_left.bind (run row18909Orientation.signs 32 0x824082964296649586949853925385436472653274327691659174916391729143519251405185415431423150315321432150212130321042966495439561947293719392532153617276916591649154915391729121303210)) = box18909_8_gram92_run0 := by decide +kernel

private def box18909_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram92_run0.bind (run row18909Orientation.signs 13 0x8240829642966495869498539253854364726532743276916591))).map Grid.toRows)
private def box18909_8_gram92_run32 : Option (Grid 12) := box18909_8_gram92_run32Rows.map Grid.ofRows
private theorem box18909_8_gram92_run32_eq : (box18909_8_gram92_run0.bind (run row18909Orientation.signs 13 0x8240829642966495869498539253854364726532743276916591)) = box18909_8_gram92_run32 := by decide +kernel

private theorem box18909_8_gram92_run : box18909_8_gram91_left.bind (run row18909Orientation.signs 45 0x824082964296649586949853925385436472653274327691659174916391729143519251405185415431423150315321432150212130321042966495439561947293719392532153617276916591649154915391729121303210) = box18909_8_gram92_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x824082964296649586949853925385436472653274327691659174916391729143519251405185415431423150315321432150212130321042966495439561947293719392532153617276916591649154915391729121303210 box18909_8_gram92_run0_eq (box18909_8_gram92_run32_eq)

def box18909_8_gram92 : Tree 12 := .close 45 0x824082964296649586949853925385436472653274327691659174916391729143519251405185415431423150315321432150212130321042966495439561947293719392532153617276916591649154915391729121303210
private theorem box18909_8_gram92_checked : box18909_8_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram92_run (by decide +kernel)

private def box18909_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram91_right.bind (run row18909Orientation.signs 6 0x219661946472769174914231))).map Grid.toRows)
private def box18909_8_gram93_run0 : Option (Grid 12) := box18909_8_gram93_run0Rows.map Grid.ofRows
private theorem box18909_8_gram93_run0_eq : (box18909_8_gram91_right.bind (run row18909Orientation.signs 6 0x219661946472769174914231)) = box18909_8_gram93_run0 := by decide +kernel

private theorem box18909_8_gram93_run : box18909_8_gram91_right.bind (run row18909Orientation.signs 6 0x219661946472769174914231) = box18909_8_gram93_run0 :=
  box18909_8_gram93_run0_eq

def box18909_8_gram93 : Tree 12 := .close 6 0x219661946472769174914231
private theorem box18909_8_gram93_checked : box18909_8_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram93_run (by decide +kernel)

def box18909_8_gram91 : Tree 12 := .split 22 0x4296617276917293925321536172769121303210215361727691729121303210439572939253215354915391 1 9 (37394048221264) box18909_8_gram92 box18909_8_gram93
private theorem box18909_8_gram91_checked : box18909_8_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram91_run box18909_8_gram91_left_eq box18909_8_gram91_right_eq box18909_8_gram92_checked box18909_8_gram93_checked

def box18909_8_gram87 : Tree 12 := .split 6 0x639776936392639061203210 5 9 (12114808718837) box18909_8_gram88 box18909_8_gram91
private theorem box18909_8_gram87_checked : box18909_8_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram87_run box18909_8_gram87_left_eq box18909_8_gram87_right_eq box18909_8_gram88_checked box18909_8_gram91_checked

private def box18909_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram86_right.bind (run row18909Orientation.signs 32 0x7621213032102196619492537253647261727691423121303210429621964395619464937293925372536392617276917491549172519231213032107293719361939173765321536392539192316390))).map Grid.toRows)
private def box18909_8_gram94_run0 : Option (Grid 12) := box18909_8_gram94_run0Rows.map Grid.ofRows
private theorem box18909_8_gram94_run0_eq : (box18909_8_gram86_right.bind (run row18909Orientation.signs 32 0x7621213032102196619492537253647261727691423121303210429621964395619464937293925372536392617276917491549172519231213032107293719361939173765321536392539192316390)) = box18909_8_gram94_run0 := by decide +kernel

private def box18909_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram94_run0.bind (run row18909Orientation.signs 8 0x76212130321021966194925372536472))).map Grid.toRows)
private def box18909_8_gram94_run32 : Option (Grid 12) := box18909_8_gram94_run32Rows.map Grid.ofRows
private theorem box18909_8_gram94_run32_eq : (box18909_8_gram94_run0.bind (run row18909Orientation.signs 8 0x76212130321021966194925372536472)) = box18909_8_gram94_run32 := by decide +kernel

private theorem box18909_8_gram94_run : box18909_8_gram86_right.bind (run row18909Orientation.signs 40 0x7621213032102196619492537253647261727691423121303210429621964395619464937293925372536392617276917491549172519231213032107293719361939173765321536392539192316390) = box18909_8_gram94_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x7621213032102196619492537253647261727691423121303210429621964395619464937293925372536392617276917491549172519231213032107293719361939173765321536392539192316390 box18909_8_gram94_run0_eq (box18909_8_gram94_run32_eq)

def box18909_8_gram94 : Tree 12 := .close 40 0x7621213032102196619492537253647261727691423121303210429621964395619464937293925372536392617276917491549172519231213032107293719361939173765321536392539192316390
private theorem box18909_8_gram94_checked : box18909_8_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram94_run (by decide +kernel)

def box18909_8_gram86 : Tree 12 := .split 15 0x925360929051502121303210925321533210503121303210619421535391 3 9 (-41548165205665) box18909_8_gram87 box18909_8_gram94
private theorem box18909_8_gram86_checked : box18909_8_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram86_run box18909_8_gram86_left_eq box18909_8_gram86_right_eq box18909_8_gram87_checked box18909_8_gram94_checked

private def box18909_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram85_right.bind (run row18909Orientation.signs 12 0x609232109253213032102153321043952153549153919031))).map Grid.toRows)
private def box18909_8_gram95_run0 : Option (Grid 12) := box18909_8_gram95_run0Rows.map Grid.ofRows
private theorem box18909_8_gram95_run0_eq : (box18909_8_gram85_right.bind (run row18909Orientation.signs 12 0x609232109253213032102153321043952153549153919031)) = box18909_8_gram95_run0 := by decide +kernel

private theorem box18909_8_gram95_run : box18909_8_gram85_right.bind (run row18909Orientation.signs 12 0x609232109253213032102153321043952153549153919031) = box18909_8_gram95_run0 :=
  box18909_8_gram95_run0_eq

private def box18909_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram95_run0 0 0 3 9 (-41548165205665) false).map Grid.toRows)
private def box18909_8_gram95_left : Option (Grid 12) := box18909_8_gram95_leftRows.map Grid.ofRows
private theorem box18909_8_gram95_left_eq : splitChild? row18909Orientation.signs box18909_8_gram95_run0 0 0 3 9 (-41548165205665) false = box18909_8_gram95_left := by decide +kernel

private def box18909_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram95_run0 0 0 3 9 (-41548165205665) true).map Grid.toRows)
private def box18909_8_gram95_right : Option (Grid 12) := box18909_8_gram95_rightRows.map Grid.ofRows
private theorem box18909_8_gram95_right_eq : splitChild? row18909Orientation.signs box18909_8_gram95_run0 0 0 3 9 (-41548165205665) true = box18909_8_gram95_right := by decide +kernel

private def box18909_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram95_left.bind (run row18909Orientation.signs 29 0x10636352615260526532659163912130321021966194659364936193635265915031213032106594619465936493619321536392539143916390))).map Grid.toRows)
private def box18909_8_gram96_run0 : Option (Grid 12) := box18909_8_gram96_run0Rows.map Grid.ofRows
private theorem box18909_8_gram96_run0_eq : (box18909_8_gram95_left.bind (run row18909Orientation.signs 29 0x10636352615260526532659163912130321021966194659364936193635265915031213032106594619465936493619321536392539143916390)) = box18909_8_gram96_run0 := by decide +kernel

private theorem box18909_8_gram96_run : box18909_8_gram95_left.bind (run row18909Orientation.signs 29 0x10636352615260526532659163912130321021966194659364936193635265915031213032106594619465936493619321536392539143916390) = box18909_8_gram96_run0 :=
  box18909_8_gram96_run0_eq

def box18909_8_gram96 : Tree 12 := .close 29 0x10636352615260526532659163912130321021966194659364936193635265915031213032106594619465936493619321536392539143916390
private theorem box18909_8_gram96_checked : box18909_8_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram95_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram96_run (by decide +kernel)

private def box18909_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram95_right.bind (run row18909Orientation.signs 32 0x31202196619392636352659163913210219661946593649361936352659161946493617263527691659165946194769365936493619363926390729392534391))).map Grid.toRows)
private def box18909_8_gram97_run0 : Option (Grid 12) := box18909_8_gram97_run0Rows.map Grid.ofRows
private theorem box18909_8_gram97_run0_eq : (box18909_8_gram95_right.bind (run row18909Orientation.signs 32 0x31202196619392636352659163913210219661946593649361936352659161946493617263527691659165946194769365936493619363926390729392534391)) = box18909_8_gram97_run0 := by decide +kernel

private theorem box18909_8_gram97_run : box18909_8_gram95_right.bind (run row18909Orientation.signs 32 0x31202196619392636352659163913210219661946593649361936352659161946493617263527691659165946194769365936493619363926390729392534391) = box18909_8_gram97_run0 :=
  box18909_8_gram97_run0_eq

def box18909_8_gram97 : Tree 12 := .close 32 0x31202196619392636352659163913210219661946593649361936352659161946493617263527691659165946194769365936493619363926390729392534391
private theorem box18909_8_gram97_checked : box18909_8_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram95_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram97_run (by decide +kernel)

def box18909_8_gram95 : Tree 12 := .split 12 0x609232109253213032102153321043952153549153919031 3 9 (-41548165205665) box18909_8_gram96 box18909_8_gram97
private theorem box18909_8_gram95_checked : box18909_8_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram95_run box18909_8_gram95_left_eq box18909_8_gram95_right_eq box18909_8_gram96_checked box18909_8_gram97_checked

def box18909_8_gram85 : Tree 12 := .split 0 0x0 1 9 (52557062044436) box18909_8_gram86 box18909_8_gram95
private theorem box18909_8_gram85_checked : box18909_8_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram85_run box18909_8_gram85_left_eq box18909_8_gram85_right_eq box18909_8_gram86_checked box18909_8_gram95_checked

private theorem box18909_8_gram98_run : box18909_8_gram84_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram84_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram84_right

private def box18909_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram84_right 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram98_left : Option (Grid 12) := box18909_8_gram98_leftRows.map Grid.ofRows
private theorem box18909_8_gram98_left_eq : splitChild? row18909Orientation.signs box18909_8_gram84_right 0 0 1 9 (52557062044436) false = box18909_8_gram98_left := by decide +kernel

private def box18909_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram84_right 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram98_right : Option (Grid 12) := box18909_8_gram98_rightRows.map Grid.ofRows
private theorem box18909_8_gram98_right_eq : splitChild? row18909Orientation.signs box18909_8_gram84_right 0 0 1 9 (52557062044436) true = box18909_8_gram98_right := by decide +kernel

private def box18909_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram98_left.bind (run row18909Orientation.signs 32 0x21536172769121303210729392536172769172919231213061203210769372939253215363926092925190519231503150216390213032106194215374915491539143919051))).map Grid.toRows)
private def box18909_8_gram99_run0 : Option (Grid 12) := box18909_8_gram99_run0Rows.map Grid.ofRows
private theorem box18909_8_gram99_run0_eq : (box18909_8_gram98_left.bind (run row18909Orientation.signs 32 0x21536172769121303210729392536172769172919231213061203210769372939253215363926092925190519231503150216390213032106194215374915491539143919051)) = box18909_8_gram99_run0 := by decide +kernel

private def box18909_8_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram99_run0.bind (run row18909Orientation.signs 3 0x215361727691))).map Grid.toRows)
private def box18909_8_gram99_run32 : Option (Grid 12) := box18909_8_gram99_run32Rows.map Grid.ofRows
private theorem box18909_8_gram99_run32_eq : (box18909_8_gram99_run0.bind (run row18909Orientation.signs 3 0x215361727691)) = box18909_8_gram99_run32 := by decide +kernel

private theorem box18909_8_gram99_run : box18909_8_gram98_left.bind (run row18909Orientation.signs 35 0x21536172769121303210729392536172769172919231213061203210769372939253215363926092925190519231503150216390213032106194215374915491539143919051) = box18909_8_gram99_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x21536172769121303210729392536172769172919231213061203210769372939253215363926092925190519231503150216390213032106194215374915491539143919051 box18909_8_gram99_run0_eq (box18909_8_gram99_run32_eq)

private def box18909_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram99_run32 0 0 3 9 (-41548165205665) false).map Grid.toRows)
private def box18909_8_gram99_left : Option (Grid 12) := box18909_8_gram99_leftRows.map Grid.ofRows
private theorem box18909_8_gram99_left_eq : splitChild? row18909Orientation.signs box18909_8_gram99_run32 0 0 3 9 (-41548165205665) false = box18909_8_gram99_left := by decide +kernel

private def box18909_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram99_run32 0 0 3 9 (-41548165205665) true).map Grid.toRows)
private def box18909_8_gram99_right : Option (Grid 12) := box18909_8_gram99_rightRows.map Grid.ofRows
private theorem box18909_8_gram99_right_eq : splitChild? row18909Orientation.signs box18909_8_gram99_run32 0 0 3 9 (-41548165205665) true = box18909_8_gram99_right := by decide +kernel

private def box18909_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram99_left.bind (run row18909Orientation.signs 32 0x934143214280829698318631865085405493985381436392617260327691659163917291405185419231823143215021213032104296729321939253814364726172543276917291923142314321438021303210639742967293219392536172649172914051923121303210))).map Grid.toRows)
private def box18909_8_gram100_run0 : Option (Grid 12) := box18909_8_gram100_run0Rows.map Grid.ofRows
private theorem box18909_8_gram100_run0_eq : (box18909_8_gram99_left.bind (run row18909Orientation.signs 32 0x934143214280829698318631865085405493985381436392617260327691659163917291405185419231823143215021213032104296729321939253814364726172543276917291923142314321438021303210639742967293219392536172649172914051923121303210)) = box18909_8_gram100_run0 := by decide +kernel

private def box18909_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram100_run0.bind (run row18909Orientation.signs 22 0x9341432142808296983186318650854054939853814363926172603276916591639172914051854192318231))).map Grid.toRows)
private def box18909_8_gram100_run32 : Option (Grid 12) := box18909_8_gram100_run32Rows.map Grid.ofRows
private theorem box18909_8_gram100_run32_eq : (box18909_8_gram100_run0.bind (run row18909Orientation.signs 22 0x9341432142808296983186318650854054939853814363926172603276916591639172914051854192318231)) = box18909_8_gram100_run32 := by decide +kernel

private theorem box18909_8_gram100_run : box18909_8_gram99_left.bind (run row18909Orientation.signs 54 0x934143214280829698318631865085405493985381436392617260327691659163917291405185419231823143215021213032104296729321939253814364726172543276917291923142314321438021303210639742967293219392536172649172914051923121303210) = box18909_8_gram100_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x934143214280829698318631865085405493985381436392617260327691659163917291405185419231823143215021213032104296729321939253814364726172543276917291923142314321438021303210639742967293219392536172649172914051923121303210 box18909_8_gram100_run0_eq (box18909_8_gram100_run32_eq)

def box18909_8_gram100 : Tree 12 := .close 54 0x934143214280829698318631865085405493985381436392617260327691659163917291405185419231823143215021213032104296729321939253814364726172543276917291923142314321438021303210639742967293219392536172649172914051923121303210
private theorem box18909_8_gram100_checked : box18909_8_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram100_run (by decide +kernel)

private def box18909_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram99_right.bind (run row18909Orientation.signs 7 0x6194619291526491923121303210))).map Grid.toRows)
private def box18909_8_gram101_run0 : Option (Grid 12) := box18909_8_gram101_run0Rows.map Grid.ofRows
private theorem box18909_8_gram101_run0_eq : (box18909_8_gram99_right.bind (run row18909Orientation.signs 7 0x6194619291526491923121303210)) = box18909_8_gram101_run0 := by decide +kernel

private theorem box18909_8_gram101_run : box18909_8_gram99_right.bind (run row18909Orientation.signs 7 0x6194619291526491923121303210) = box18909_8_gram101_run0 :=
  box18909_8_gram101_run0_eq

def box18909_8_gram101 : Tree 12 := .close 7 0x6194619291526491923121303210
private theorem box18909_8_gram101_checked : box18909_8_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram99_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram101_run (by decide +kernel)

def box18909_8_gram99 : Tree 12 := .split 35 0x21536172769121303210729392536172769172919231213061203210769372939253215363926092925190519231503150216390213032106194215374915491539143919051 3 9 (-41548165205665) box18909_8_gram100 box18909_8_gram101
private theorem box18909_8_gram99_checked : box18909_8_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram98_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram99_run box18909_8_gram99_left_eq box18909_8_gram99_right_eq box18909_8_gram100_checked box18909_8_gram101_checked

private def box18909_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram98_right.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_8_gram102_run0 : Option (Grid 12) := box18909_8_gram102_run0Rows.map Grid.ofRows
private theorem box18909_8_gram102_run0_eq : (box18909_8_gram98_right.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_8_gram102_run0 := by decide +kernel

private theorem box18909_8_gram102_run : box18909_8_gram98_right.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_8_gram102_run0 :=
  box18909_8_gram102_run0_eq

private def box18909_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram102_run0 0 0 3 9 (-41548165205665) false).map Grid.toRows)
private def box18909_8_gram102_left : Option (Grid 12) := box18909_8_gram102_leftRows.map Grid.ofRows
private theorem box18909_8_gram102_left_eq : splitChild? row18909Orientation.signs box18909_8_gram102_run0 0 0 3 9 (-41548165205665) false = box18909_8_gram102_left := by decide +kernel

private def box18909_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram102_run0 0 0 3 9 (-41548165205665) true).map Grid.toRows)
private def box18909_8_gram102_right : Option (Grid 12) := box18909_8_gram102_rightRows.map Grid.ofRows
private theorem box18909_8_gram102_right_eq : splitChild? row18909Orientation.signs box18909_8_gram102_run0 0 0 3 9 (-41548165205665) true = box18909_8_gram102_right := by decide +kernel

private def box18909_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram102_left.bind (run row18909Orientation.signs 3 0x639043919031))).map Grid.toRows)
private def box18909_8_gram103_run0 : Option (Grid 12) := box18909_8_gram103_run0Rows.map Grid.ofRows
private theorem box18909_8_gram103_run0_eq : (box18909_8_gram102_left.bind (run row18909Orientation.signs 3 0x639043919031)) = box18909_8_gram103_run0 := by decide +kernel

private theorem box18909_8_gram103_run : box18909_8_gram102_left.bind (run row18909Orientation.signs 3 0x639043919031) = box18909_8_gram103_run0 :=
  box18909_8_gram103_run0_eq

private def box18909_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram103_run0 0 0 5 9 (44794367495975) false).map Grid.toRows)
private def box18909_8_gram103_left : Option (Grid 12) := box18909_8_gram103_leftRows.map Grid.ofRows
private theorem box18909_8_gram103_left_eq : splitChild? row18909Orientation.signs box18909_8_gram103_run0 0 0 5 9 (44794367495975) false = box18909_8_gram103_left := by decide +kernel

private def box18909_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram103_run0 0 0 5 9 (44794367495975) true).map Grid.toRows)
private def box18909_8_gram103_right : Option (Grid 12) := box18909_8_gram103_rightRows.map Grid.ofRows
private theorem box18909_8_gram103_right_eq : splitChild? row18909Orientation.signs box18909_8_gram103_run0 0 0 5 9 (44794367495975) true = box18909_8_gram103_right := by decide +kernel

private def box18909_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram103_left.bind (run row18909Orientation.signs 18 0x312021966195619464536352615265326591639161946593649361936392925354915391))).map Grid.toRows)
private def box18909_8_gram104_run0 : Option (Grid 12) := box18909_8_gram104_run0Rows.map Grid.ofRows
private theorem box18909_8_gram104_run0_eq : (box18909_8_gram103_left.bind (run row18909Orientation.signs 18 0x312021966195619464536352615265326591639161946593649361936392925354915391)) = box18909_8_gram104_run0 := by decide +kernel

private theorem box18909_8_gram104_run : box18909_8_gram103_left.bind (run row18909Orientation.signs 18 0x312021966195619464536352615265326591639161946593649361936392925354915391) = box18909_8_gram104_run0 :=
  box18909_8_gram104_run0_eq

def box18909_8_gram104 : Tree 12 := .close 18 0x312021966195619464536352615265326591639161946593649361936392925354915391
private theorem box18909_8_gram104_checked : box18909_8_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram104_run (by decide +kernel)

private def box18909_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram103_right.bind (run row18909Orientation.signs 17 0x31202196619561946453615265323210219661526532639161946593649363929253))).map Grid.toRows)
private def box18909_8_gram105_run0 : Option (Grid 12) := box18909_8_gram105_run0Rows.map Grid.ofRows
private theorem box18909_8_gram105_run0_eq : (box18909_8_gram103_right.bind (run row18909Orientation.signs 17 0x31202196619561946453615265323210219661526532639161946593649363929253)) = box18909_8_gram105_run0 := by decide +kernel

private theorem box18909_8_gram105_run : box18909_8_gram103_right.bind (run row18909Orientation.signs 17 0x31202196619561946453615265323210219661526532639161946593649363929253) = box18909_8_gram105_run0 :=
  box18909_8_gram105_run0_eq

def box18909_8_gram105 : Tree 12 := .close 17 0x31202196619561946453615265323210219661526532639161946593649363929253
private theorem box18909_8_gram105_checked : box18909_8_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram103_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram105_run (by decide +kernel)

def box18909_8_gram103 : Tree 12 := .split 3 0x639043919031 5 9 (44794367495975) box18909_8_gram104 box18909_8_gram105
private theorem box18909_8_gram103_checked : box18909_8_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram102_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram103_run box18909_8_gram103_left_eq box18909_8_gram103_right_eq box18909_8_gram104_checked box18909_8_gram105_checked

private def box18909_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram102_right.bind (run row18909Orientation.signs 32 0x31202196925361526532659163912130321021966194659364936392617276917253617276912130321061946493729361937653925372532153639221303210925321536390213032102153539143919031))).map Grid.toRows)
private def box18909_8_gram106_run0 : Option (Grid 12) := box18909_8_gram106_run0Rows.map Grid.ofRows
private theorem box18909_8_gram106_run0_eq : (box18909_8_gram102_right.bind (run row18909Orientation.signs 32 0x31202196925361526532659163912130321021966194659364936392617276917253617276912130321061946493729361937653925372532153639221303210925321536390213032102153539143919031)) = box18909_8_gram106_run0 := by decide +kernel

private def box18909_8_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram106_run0.bind (run row18909Orientation.signs 9 0x312021969253615265326591639121303210))).map Grid.toRows)
private def box18909_8_gram106_run32 : Option (Grid 12) := box18909_8_gram106_run32Rows.map Grid.ofRows
private theorem box18909_8_gram106_run32_eq : (box18909_8_gram106_run0.bind (run row18909Orientation.signs 9 0x312021969253615265326591639121303210)) = box18909_8_gram106_run32 := by decide +kernel

private theorem box18909_8_gram106_run : box18909_8_gram102_right.bind (run row18909Orientation.signs 41 0x31202196925361526532659163912130321021966194659364936392617276917253617276912130321061946493729361937653925372532153639221303210925321536390213032102153539143919031) = box18909_8_gram106_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x31202196925361526532659163912130321021966194659364936392617276917253617276912130321061946493729361937653925372532153639221303210925321536390213032102153539143919031 box18909_8_gram106_run0_eq (box18909_8_gram106_run32_eq)

def box18909_8_gram106 : Tree 12 := .close 41 0x31202196925361526532659163912130321021966194659364936392617276917253617276912130321061946493729361937653925372532153639221303210925321536390213032102153539143919031
private theorem box18909_8_gram106_checked : box18909_8_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram102_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram106_run (by decide +kernel)

def box18909_8_gram102 : Tree 12 := .split 3 0x439554919051 3 9 (-41548165205665) box18909_8_gram103 box18909_8_gram106
private theorem box18909_8_gram102_checked : box18909_8_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram98_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram102_run box18909_8_gram102_left_eq box18909_8_gram102_right_eq box18909_8_gram103_checked box18909_8_gram106_checked

def box18909_8_gram98 : Tree 12 := .split 0 0x0 1 9 (52557062044436) box18909_8_gram99 box18909_8_gram102
private theorem box18909_8_gram98_checked : box18909_8_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram84_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram98_run box18909_8_gram98_left_eq box18909_8_gram98_right_eq box18909_8_gram99_checked box18909_8_gram102_checked

def box18909_8_gram84 : Tree 12 := .split 0 0x0 5 9 (28454588107406) box18909_8_gram85 box18909_8_gram98
theorem box18909_8_gram84_checked : box18909_8_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram84_run box18909_8_gram84_left_eq box18909_8_gram84_right_eq box18909_8_gram85_checked box18909_8_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
