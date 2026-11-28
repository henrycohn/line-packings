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
private def box18909_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram45_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_8_gram107_run0 : Option (Grid 12) := box18909_8_gram107_run0Rows.map Grid.ofRows
private theorem box18909_8_gram107_run0_eq : (box18909_8_gram45_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_8_gram107_run0 := by decide +kernel

private theorem box18909_8_gram107_run : box18909_8_gram45_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_8_gram107_run0 :=
  box18909_8_gram107_run0_eq

private def box18909_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram107_run0 0 0 5 9 (28454588107406) false).map Grid.toRows)
private def box18909_8_gram107_left : Option (Grid 12) := box18909_8_gram107_leftRows.map Grid.ofRows
private theorem box18909_8_gram107_left_eq : splitChild? row18909Orientation.signs box18909_8_gram107_run0 0 0 5 9 (28454588107406) false = box18909_8_gram107_left := by decide +kernel

private def box18909_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram107_run0 0 0 5 9 (28454588107406) true).map Grid.toRows)
private def box18909_8_gram107_right : Option (Grid 12) := box18909_8_gram107_rightRows.map Grid.ofRows
private theorem box18909_8_gram107_right_eq : splitChild? row18909Orientation.signs box18909_8_gram107_run0 0 0 5 9 (28454588107406) true = box18909_8_gram107_right := by decide +kernel

private def box18909_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram107_left.bind (run row18909Orientation.signs 3 0x925393519051))).map Grid.toRows)
private def box18909_8_gram108_run0 : Option (Grid 12) := box18909_8_gram108_run0Rows.map Grid.ofRows
private theorem box18909_8_gram108_run0_eq : (box18909_8_gram107_left.bind (run row18909Orientation.signs 3 0x925393519051)) = box18909_8_gram108_run0 := by decide +kernel

private theorem box18909_8_gram108_run : box18909_8_gram107_left.bind (run row18909Orientation.signs 3 0x925393519051) = box18909_8_gram108_run0 :=
  box18909_8_gram108_run0_eq

private def box18909_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram108_run0 0 0 1 9 (105395328369828) false).map Grid.toRows)
private def box18909_8_gram108_left : Option (Grid 12) := box18909_8_gram108_leftRows.map Grid.ofRows
private theorem box18909_8_gram108_left_eq : splitChild? row18909Orientation.signs box18909_8_gram108_run0 0 0 1 9 (105395328369828) false = box18909_8_gram108_left := by decide +kernel

private def box18909_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram108_run0 0 0 1 9 (105395328369828) true).map Grid.toRows)
private def box18909_8_gram108_right : Option (Grid 12) := box18909_8_gram108_rightRows.map Grid.ofRows
private theorem box18909_8_gram108_right_eq : splitChild? row18909Orientation.signs box18909_8_gram108_run0 0 0 1 9 (105395328369828) true = box18909_8_gram108_right := by decide +kernel

private def box18909_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram108_left.bind (run row18909Orientation.signs 22 0x2196619464936193926363526391659461946593649363924351639021303210925321536092549153919031))).map Grid.toRows)
private def box18909_8_gram109_run0 : Option (Grid 12) := box18909_8_gram109_run0Rows.map Grid.ofRows
private theorem box18909_8_gram109_run0_eq : (box18909_8_gram108_left.bind (run row18909Orientation.signs 22 0x2196619464936193926363526391659461946593649363924351639021303210925321536092549153919031)) = box18909_8_gram109_run0 := by decide +kernel

private theorem box18909_8_gram109_run : box18909_8_gram108_left.bind (run row18909Orientation.signs 22 0x2196619464936193926363526391659461946593649363924351639021303210925321536092549153919031) = box18909_8_gram109_run0 :=
  box18909_8_gram109_run0_eq

def box18909_8_gram109 : Tree 12 := .close 22 0x2196619464936193926363526391659461946593649363924351639021303210925321536092549153919031
private theorem box18909_8_gram109_checked : box18909_8_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram108_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram109_run (by decide +kernel)

private def box18909_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram108_right.bind (run row18909Orientation.signs 3 0x957353919351))).map Grid.toRows)
private def box18909_8_gram110_run0 : Option (Grid 12) := box18909_8_gram110_run0Rows.map Grid.ofRows
private theorem box18909_8_gram110_run0_eq : (box18909_8_gram108_right.bind (run row18909Orientation.signs 3 0x957353919351)) = box18909_8_gram110_run0 := by decide +kernel

private theorem box18909_8_gram110_run : box18909_8_gram108_right.bind (run row18909Orientation.signs 3 0x957353919351) = box18909_8_gram110_run0 :=
  box18909_8_gram110_run0_eq

def box18909_8_gram110 : Tree 12 := .close 3 0x957353919351
private theorem box18909_8_gram110_checked : box18909_8_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram108_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram110_run (by decide +kernel)

def box18909_8_gram108 : Tree 12 := .split 3 0x925393519051 1 9 (105395328369828) box18909_8_gram109 box18909_8_gram110
private theorem box18909_8_gram108_checked : box18909_8_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram107_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram108_run box18909_8_gram108_left_eq box18909_8_gram108_right_eq box18909_8_gram109_checked box18909_8_gram110_checked

private theorem box18909_8_gram111_run : box18909_8_gram107_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram107_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram107_right

private def box18909_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram107_right 0 0 3 9 (-51705657875398) false).map Grid.toRows)
private def box18909_8_gram111_left : Option (Grid 12) := box18909_8_gram111_leftRows.map Grid.ofRows
private theorem box18909_8_gram111_left_eq : splitChild? row18909Orientation.signs box18909_8_gram107_right 0 0 3 9 (-51705657875398) false = box18909_8_gram111_left := by decide +kernel

private def box18909_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram107_right 0 0 3 9 (-51705657875398) true).map Grid.toRows)
private def box18909_8_gram111_right : Option (Grid 12) := box18909_8_gram111_rightRows.map Grid.ofRows
private theorem box18909_8_gram111_right_eq : splitChild? row18909Orientation.signs box18909_8_gram107_right 0 0 3 9 (-51705657875398) true = box18909_8_gram111_right := by decide +kernel

private def box18909_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram111_left.bind (run row18909Orientation.signs 1 0x9351))).map Grid.toRows)
private def box18909_8_gram112_run0 : Option (Grid 12) := box18909_8_gram112_run0Rows.map Grid.ofRows
private theorem box18909_8_gram112_run0_eq : (box18909_8_gram111_left.bind (run row18909Orientation.signs 1 0x9351)) = box18909_8_gram112_run0 := by decide +kernel

private theorem box18909_8_gram112_run : box18909_8_gram111_left.bind (run row18909Orientation.signs 1 0x9351) = box18909_8_gram112_run0 :=
  box18909_8_gram112_run0_eq

private def box18909_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram112_run0 0 0 1 9 (106649493762288) false).map Grid.toRows)
private def box18909_8_gram112_left : Option (Grid 12) := box18909_8_gram112_leftRows.map Grid.ofRows
private theorem box18909_8_gram112_left_eq : splitChild? row18909Orientation.signs box18909_8_gram112_run0 0 0 1 9 (106649493762288) false = box18909_8_gram112_left := by decide +kernel

private def box18909_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram112_run0 0 0 1 9 (106649493762288) true).map Grid.toRows)
private def box18909_8_gram112_right : Option (Grid 12) := box18909_8_gram112_rightRows.map Grid.ofRows
private theorem box18909_8_gram112_right_eq : splitChild? row18909Orientation.signs box18909_8_gram112_run0 0 0 1 9 (106649493762288) true = box18909_8_gram112_right := by decide +kernel

private def box18909_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram112_left.bind (run row18909Orientation.signs 23 0x10636352615260526532659163916194649361936392639092536092435190515031321092532153549153914391))).map Grid.toRows)
private def box18909_8_gram113_run0 : Option (Grid 12) := box18909_8_gram113_run0Rows.map Grid.ofRows
private theorem box18909_8_gram113_run0_eq : (box18909_8_gram112_left.bind (run row18909Orientation.signs 23 0x10636352615260526532659163916194649361936392639092536092435190515031321092532153549153914391)) = box18909_8_gram113_run0 := by decide +kernel

private theorem box18909_8_gram113_run : box18909_8_gram112_left.bind (run row18909Orientation.signs 23 0x10636352615260526532659163916194649361936392639092536092435190515031321092532153549153914391) = box18909_8_gram113_run0 :=
  box18909_8_gram113_run0_eq

def box18909_8_gram113 : Tree 12 := .close 23 0x10636352615260526532659163916194649361936392639092536092435190515031321092532153549153914391
private theorem box18909_8_gram113_checked : box18909_8_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram112_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram113_run (by decide +kernel)

private def box18909_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram112_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_8_gram114_run0 : Option (Grid 12) := box18909_8_gram114_run0Rows.map Grid.ofRows
private theorem box18909_8_gram114_run0_eq : (box18909_8_gram112_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_8_gram114_run0 := by decide +kernel

private theorem box18909_8_gram114_run : box18909_8_gram112_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_8_gram114_run0 :=
  box18909_8_gram114_run0_eq

def box18909_8_gram114 : Tree 12 := .close 1 0x9531
private theorem box18909_8_gram114_checked : box18909_8_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram112_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram114_run (by decide +kernel)

def box18909_8_gram112 : Tree 12 := .split 1 0x9351 1 9 (106649493762288) box18909_8_gram113 box18909_8_gram114
private theorem box18909_8_gram112_checked : box18909_8_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram111_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram112_run box18909_8_gram112_left_eq box18909_8_gram112_right_eq box18909_8_gram113_checked box18909_8_gram114_checked

private def box18909_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram111_right.bind (run row18909Orientation.signs 6 0x917474954395925375915491))).map Grid.toRows)
private def box18909_8_gram115_run0 : Option (Grid 12) := box18909_8_gram115_run0Rows.map Grid.ofRows
private theorem box18909_8_gram115_run0_eq : (box18909_8_gram111_right.bind (run row18909Orientation.signs 6 0x917474954395925375915491)) = box18909_8_gram115_run0 := by decide +kernel

private theorem box18909_8_gram115_run : box18909_8_gram111_right.bind (run row18909Orientation.signs 6 0x917474954395925375915491) = box18909_8_gram115_run0 :=
  box18909_8_gram115_run0_eq

private def box18909_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram115_run0 0 0 1 9 (108628818384740) false).map Grid.toRows)
private def box18909_8_gram115_left : Option (Grid 12) := box18909_8_gram115_leftRows.map Grid.ofRows
private theorem box18909_8_gram115_left_eq : splitChild? row18909Orientation.signs box18909_8_gram115_run0 0 0 1 9 (108628818384740) false = box18909_8_gram115_left := by decide +kernel

private def box18909_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram115_run0 0 0 1 9 (108628818384740) true).map Grid.toRows)
private def box18909_8_gram115_right : Option (Grid 12) := box18909_8_gram115_rightRows.map Grid.ofRows
private theorem box18909_8_gram115_right_eq : splitChild? row18909Orientation.signs box18909_8_gram115_run0 0 0 1 9 (108628818384740) true = box18909_8_gram115_right := by decide +kernel

private def box18909_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram115_left.bind (run row18909Orientation.signs 32 0x619464936193925321536392213032109253215321303210215321303210215363902130321021536092213032102153213032109253215390515031213032102153539143919031))).map Grid.toRows)
private def box18909_8_gram116_run0 : Option (Grid 12) := box18909_8_gram116_run0Rows.map Grid.ofRows
private theorem box18909_8_gram116_run0_eq : (box18909_8_gram115_left.bind (run row18909Orientation.signs 32 0x619464936193925321536392213032109253215321303210215321303210215363902130321021536092213032102153213032109253215390515031213032102153539143919031)) = box18909_8_gram116_run0 := by decide +kernel

private def box18909_8_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram116_run0.bind (run row18909Orientation.signs 4 0x6194649361939253))).map Grid.toRows)
private def box18909_8_gram116_run32 : Option (Grid 12) := box18909_8_gram116_run32Rows.map Grid.ofRows
private theorem box18909_8_gram116_run32_eq : (box18909_8_gram116_run0.bind (run row18909Orientation.signs 4 0x6194649361939253)) = box18909_8_gram116_run32 := by decide +kernel

private theorem box18909_8_gram116_run : box18909_8_gram115_left.bind (run row18909Orientation.signs 36 0x619464936193925321536392213032109253215321303210215321303210215363902130321021536092213032102153213032109253215390515031213032102153539143919031) = box18909_8_gram116_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x619464936193925321536392213032109253215321303210215321303210215363902130321021536092213032102153213032109253215390515031213032102153539143919031 box18909_8_gram116_run0_eq (box18909_8_gram116_run32_eq)

private def box18909_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram116_run32 0 0 5 9 (44794367495975) false).map Grid.toRows)
private def box18909_8_gram116_left : Option (Grid 12) := box18909_8_gram116_leftRows.map Grid.ofRows
private theorem box18909_8_gram116_left_eq : splitChild? row18909Orientation.signs box18909_8_gram116_run32 0 0 5 9 (44794367495975) false = box18909_8_gram116_left := by decide +kernel

private def box18909_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram116_run32 0 0 5 9 (44794367495975) true).map Grid.toRows)
private def box18909_8_gram116_right : Option (Grid 12) := box18909_8_gram116_rightRows.map Grid.ofRows
private theorem box18909_8_gram116_right_eq : splitChild? row18909Orientation.signs box18909_8_gram116_run32 0 0 5 9 (44794367495975) true = box18909_8_gram116_right := by decide +kernel

private def box18909_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram116_left.bind (run row18909Orientation.signs 22 0x2165659461942163645363526152653265916391213032104395619465936493619321536352659154915391))).map Grid.toRows)
private def box18909_8_gram117_run0 : Option (Grid 12) := box18909_8_gram117_run0Rows.map Grid.ofRows
private theorem box18909_8_gram117_run0_eq : (box18909_8_gram116_left.bind (run row18909Orientation.signs 22 0x2165659461942163645363526152653265916391213032104395619465936493619321536352659154915391)) = box18909_8_gram117_run0 := by decide +kernel

private theorem box18909_8_gram117_run : box18909_8_gram116_left.bind (run row18909Orientation.signs 22 0x2165659461942163645363526152653265916391213032104395619465936493619321536352659154915391) = box18909_8_gram117_run0 :=
  box18909_8_gram117_run0_eq

def box18909_8_gram117 : Tree 12 := .close 22 0x2165659461942163645363526152653265916391213032104395619465936493619321536352659154915391
private theorem box18909_8_gram117_checked : box18909_8_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram116_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram117_run (by decide +kernel)

private def box18909_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram116_right.bind (run row18909Orientation.signs 23 0x61326391324163212130321042962196639561946193645363926532639143956194659364939253639254913210))).map Grid.toRows)
private def box18909_8_gram118_run0 : Option (Grid 12) := box18909_8_gram118_run0Rows.map Grid.ofRows
private theorem box18909_8_gram118_run0_eq : (box18909_8_gram116_right.bind (run row18909Orientation.signs 23 0x61326391324163212130321042962196639561946193645363926532639143956194659364939253639254913210)) = box18909_8_gram118_run0 := by decide +kernel

private theorem box18909_8_gram118_run : box18909_8_gram116_right.bind (run row18909Orientation.signs 23 0x61326391324163212130321042962196639561946193645363926532639143956194659364939253639254913210) = box18909_8_gram118_run0 :=
  box18909_8_gram118_run0_eq

def box18909_8_gram118 : Tree 12 := .close 23 0x61326391324163212130321042962196639561946193645363926532639143956194659364939253639254913210
private theorem box18909_8_gram118_checked : box18909_8_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram118_run (by decide +kernel)

def box18909_8_gram116 : Tree 12 := .split 36 0x619464936193925321536392213032109253215321303210215321303210215363902130321021536092213032102153213032109253215390515031213032102153539143919031 5 9 (44794367495975) box18909_8_gram117 box18909_8_gram118
private theorem box18909_8_gram116_checked : box18909_8_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram116_run box18909_8_gram116_left_eq box18909_8_gram116_right_eq box18909_8_gram117_checked box18909_8_gram118_checked

private def box18909_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram115_right.bind (run row18909Orientation.signs 28 0x7631762163212130321021966194917464937293619363926390321074954395719492537253215360927591549153919351905195319031))).map Grid.toRows)
private def box18909_8_gram119_run0 : Option (Grid 12) := box18909_8_gram119_run0Rows.map Grid.ofRows
private theorem box18909_8_gram119_run0_eq : (box18909_8_gram115_right.bind (run row18909Orientation.signs 28 0x7631762163212130321021966194917464937293619363926390321074954395719492537253215360927591549153919351905195319031)) = box18909_8_gram119_run0 := by decide +kernel

private theorem box18909_8_gram119_run : box18909_8_gram115_right.bind (run row18909Orientation.signs 28 0x7631762163212130321021966194917464937293619363926390321074954395719492537253215360927591549153919351905195319031) = box18909_8_gram119_run0 :=
  box18909_8_gram119_run0_eq

def box18909_8_gram119 : Tree 12 := .close 28 0x7631762163212130321021966194917464937293619363926390321074954395719492537253215360927591549153919351905195319031
private theorem box18909_8_gram119_checked : box18909_8_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram115_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram119_run (by decide +kernel)

def box18909_8_gram115 : Tree 12 := .split 6 0x917474954395925375915491 1 9 (108628818384740) box18909_8_gram116 box18909_8_gram119
private theorem box18909_8_gram115_checked : box18909_8_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram111_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram115_run box18909_8_gram115_left_eq box18909_8_gram115_right_eq box18909_8_gram116_checked box18909_8_gram119_checked

def box18909_8_gram111 : Tree 12 := .split 0 0x0 3 9 (-51705657875398) box18909_8_gram112 box18909_8_gram115
private theorem box18909_8_gram111_checked : box18909_8_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram107_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram111_run box18909_8_gram111_left_eq box18909_8_gram111_right_eq box18909_8_gram112_checked box18909_8_gram115_checked

def box18909_8_gram107 : Tree 12 := .split 1 0x9174 5 9 (28454588107406) box18909_8_gram108 box18909_8_gram111
theorem box18909_8_gram107_checked : box18909_8_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram107_run box18909_8_gram107_left_eq box18909_8_gram107_right_eq box18909_8_gram108_checked box18909_8_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
