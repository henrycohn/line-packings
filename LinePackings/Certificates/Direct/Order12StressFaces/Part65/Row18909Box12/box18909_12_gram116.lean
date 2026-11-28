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
private theorem box18909_12_gram116_run : box18909_12_gram92_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram92_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram92_right

private def box18909_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram92_right 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram116_left : Option (Grid 12) := box18909_12_gram116_leftRows.map Grid.ofRows
private theorem box18909_12_gram116_left_eq : splitChild? row18909Orientation.signs box18909_12_gram92_right 0 0 1 9 (55829898340168) false = box18909_12_gram116_left := by decide +kernel

private def box18909_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram92_right 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram116_right : Option (Grid 12) := box18909_12_gram116_rightRows.map Grid.ofRows
private theorem box18909_12_gram116_right_eq : splitChild? row18909Orientation.signs box18909_12_gram92_right 0 0 1 9 (55829898340168) true = box18909_12_gram116_right := by decide +kernel

private def box18909_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram116_left.bind (run row18909Orientation.signs 23 0x61937653925321536392923163904380213032109253215390514051503150212130321061942153749154915391))).map Grid.toRows)
private def box18909_12_gram117_run0 : Option (Grid 12) := box18909_12_gram117_run0Rows.map Grid.ofRows
private theorem box18909_12_gram117_run0_eq : (box18909_12_gram116_left.bind (run row18909Orientation.signs 23 0x61937653925321536392923163904380213032109253215390514051503150212130321061942153749154915391)) = box18909_12_gram117_run0 := by decide +kernel

private theorem box18909_12_gram117_run : box18909_12_gram116_left.bind (run row18909Orientation.signs 23 0x61937653925321536392923163904380213032109253215390514051503150212130321061942153749154915391) = box18909_12_gram117_run0 :=
  box18909_12_gram117_run0_eq

private def box18909_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram117_run0 0 0 3 9 (-45302075980455) false).map Grid.toRows)
private def box18909_12_gram117_left : Option (Grid 12) := box18909_12_gram117_leftRows.map Grid.ofRows
private theorem box18909_12_gram117_left_eq : splitChild? row18909Orientation.signs box18909_12_gram117_run0 0 0 3 9 (-45302075980455) false = box18909_12_gram117_left := by decide +kernel

private def box18909_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram117_run0 0 0 3 9 (-45302075980455) true).map Grid.toRows)
private def box18909_12_gram117_right : Option (Grid 12) := box18909_12_gram117_rightRows.map Grid.ofRows
private theorem box18909_12_gram117_right_eq : splitChild? row18909Orientation.signs box18909_12_gram117_run0 0 0 3 9 (-45302075980455) true = box18909_12_gram117_right := by decide +kernel

private def box18909_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram117_left.bind (run row18909Orientation.signs 32 0x42967293219392536172769164919231213032107293219392536172769121303210729321939253617276912130321021939253617276919231213032107293219392532130321021939253729121303210))).map Grid.toRows)
private def box18909_12_gram118_run0 : Option (Grid 12) := box18909_12_gram118_run0Rows.map Grid.ofRows
private theorem box18909_12_gram118_run0_eq : (box18909_12_gram117_left.bind (run row18909Orientation.signs 32 0x42967293219392536172769164919231213032107293219392536172769121303210729321939253617276912130321021939253617276919231213032107293219392532130321021939253729121303210)) = box18909_12_gram118_run0 := by decide +kernel

private def box18909_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram118_run0.bind (run row18909Orientation.signs 9 0x429672932193925361727691649192312130))).map Grid.toRows)
private def box18909_12_gram118_run32 : Option (Grid 12) := box18909_12_gram118_run32Rows.map Grid.ofRows
private theorem box18909_12_gram118_run32_eq : (box18909_12_gram118_run0.bind (run row18909Orientation.signs 9 0x429672932193925361727691649192312130)) = box18909_12_gram118_run32 := by decide +kernel

private theorem box18909_12_gram118_run : box18909_12_gram117_left.bind (run row18909Orientation.signs 41 0x42967293219392536172769164919231213032107293219392536172769121303210729321939253617276912130321021939253617276919231213032107293219392532130321021939253729121303210) = box18909_12_gram118_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x42967293219392536172769164919231213032107293219392536172769121303210729321939253617276912130321021939253617276919231213032107293219392532130321021939253729121303210 box18909_12_gram118_run0_eq (box18909_12_gram118_run32_eq)

private def box18909_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram118_run32 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram118_left : Option (Grid 12) := box18909_12_gram118_leftRows.map Grid.ofRows
private theorem box18909_12_gram118_left_eq : splitChild? row18909Orientation.signs box18909_12_gram118_run32 0 0 5 9 (50899934969851) false = box18909_12_gram118_left := by decide +kernel

private def box18909_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram118_run32 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram118_right : Option (Grid 12) := box18909_12_gram118_rightRows.map Grid.ofRows
private theorem box18909_12_gram118_right_eq : splitChild? row18909Orientation.signs box18909_12_gram118_run32 0 0 5 9 (50899934969851) true = box18909_12_gram118_right := by decide +kernel

private def box18909_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram118_left.bind (run row18909Orientation.signs 4 0x2130321021535391))).map Grid.toRows)
private def box18909_12_gram119_run0 : Option (Grid 12) := box18909_12_gram119_run0Rows.map Grid.ofRows
private theorem box18909_12_gram119_run0_eq : (box18909_12_gram118_left.bind (run row18909Orientation.signs 4 0x2130321021535391)) = box18909_12_gram119_run0 := by decide +kernel

private theorem box18909_12_gram119_run : box18909_12_gram118_left.bind (run row18909Orientation.signs 4 0x2130321021535391) = box18909_12_gram119_run0 :=
  box18909_12_gram119_run0_eq

private def box18909_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram119_run0 0 0 1 9 (41209029912313) false).map Grid.toRows)
private def box18909_12_gram119_left : Option (Grid 12) := box18909_12_gram119_leftRows.map Grid.ofRows
private theorem box18909_12_gram119_left_eq : splitChild? row18909Orientation.signs box18909_12_gram119_run0 0 0 1 9 (41209029912313) false = box18909_12_gram119_left := by decide +kernel

private def box18909_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram119_run0 0 0 1 9 (41209029912313) true).map Grid.toRows)
private def box18909_12_gram119_right : Option (Grid 12) := box18909_12_gram119_rightRows.map Grid.ofRows
private theorem box18909_12_gram119_right_eq : splitChild? row18909Orientation.signs box18909_12_gram119_run0 0 0 1 9 (41209029912313) true = box18909_12_gram119_right := by decide +kernel

private def box18909_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram119_left.bind (run row18909Orientation.signs 9 0x312021966194619291326491329192519231))).map Grid.toRows)
private def box18909_12_gram120_run0 : Option (Grid 12) := box18909_12_gram120_run0Rows.map Grid.ofRows
private theorem box18909_12_gram120_run0_eq : (box18909_12_gram119_left.bind (run row18909Orientation.signs 9 0x312021966194619291326491329192519231)) = box18909_12_gram120_run0 := by decide +kernel

private theorem box18909_12_gram120_run : box18909_12_gram119_left.bind (run row18909Orientation.signs 9 0x312021966194619291326491329192519231) = box18909_12_gram120_run0 :=
  box18909_12_gram120_run0_eq

def box18909_12_gram120 : Tree 12 := .close 9 0x312021966194619291326491329192519231
private theorem box18909_12_gram120_checked : box18909_12_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram120_run (by decide +kernel)

private def box18909_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram119_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_12_gram121_run0 : Option (Grid 12) := box18909_12_gram121_run0Rows.map Grid.ofRows
private theorem box18909_12_gram121_run0_eq : (box18909_12_gram119_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_12_gram121_run0 := by decide +kernel

private theorem box18909_12_gram121_run : box18909_12_gram119_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_12_gram121_run0 :=
  box18909_12_gram121_run0_eq

def box18909_12_gram121 : Tree 12 := .close 2 0x21966194
private theorem box18909_12_gram121_checked : box18909_12_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram121_run (by decide +kernel)

def box18909_12_gram119 : Tree 12 := .split 4 0x2130321021535391 1 9 (41209029912313) box18909_12_gram120 box18909_12_gram121
private theorem box18909_12_gram119_checked : box18909_12_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram119_run box18909_12_gram119_left_eq box18909_12_gram119_right_eq box18909_12_gram120_checked box18909_12_gram121_checked

private def box18909_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram118_right.bind (run row18909Orientation.signs 25 0x2194429392539132539192514251923154215321432121303210429621966194647291327691729192519231423121303210))).map Grid.toRows)
private def box18909_12_gram122_run0 : Option (Grid 12) := box18909_12_gram122_run0Rows.map Grid.ofRows
private theorem box18909_12_gram122_run0_eq : (box18909_12_gram118_right.bind (run row18909Orientation.signs 25 0x2194429392539132539192514251923154215321432121303210429621966194647291327691729192519231423121303210)) = box18909_12_gram122_run0 := by decide +kernel

private theorem box18909_12_gram122_run : box18909_12_gram118_right.bind (run row18909Orientation.signs 25 0x2194429392539132539192514251923154215321432121303210429621966194647291327691729192519231423121303210) = box18909_12_gram122_run0 :=
  box18909_12_gram122_run0_eq

def box18909_12_gram122 : Tree 12 := .close 25 0x2194429392539132539192514251923154215321432121303210429621966194647291327691729192519231423121303210
private theorem box18909_12_gram122_checked : box18909_12_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram122_run (by decide +kernel)

def box18909_12_gram118 : Tree 12 := .split 41 0x42967293219392536172769164919231213032107293219392536172769121303210729321939253617276912130321021939253617276919231213032107293219392532130321021939253729121303210 5 9 (50899934969851) box18909_12_gram119 box18909_12_gram122
private theorem box18909_12_gram118_checked : box18909_12_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram118_run box18909_12_gram118_left_eq box18909_12_gram118_right_eq box18909_12_gram119_checked box18909_12_gram122_checked

private def box18909_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram117_right.bind (run row18909Orientation.signs 14 0x91529231213032102196619464939253639261929132923121303210))).map Grid.toRows)
private def box18909_12_gram123_run0 : Option (Grid 12) := box18909_12_gram123_run0Rows.map Grid.ofRows
private theorem box18909_12_gram123_run0_eq : (box18909_12_gram117_right.bind (run row18909Orientation.signs 14 0x91529231213032102196619464939253639261929132923121303210)) = box18909_12_gram123_run0 := by decide +kernel

private theorem box18909_12_gram123_run : box18909_12_gram117_right.bind (run row18909Orientation.signs 14 0x91529231213032102196619464939253639261929132923121303210) = box18909_12_gram123_run0 :=
  box18909_12_gram123_run0_eq

def box18909_12_gram123 : Tree 12 := .close 14 0x91529231213032102196619464939253639261929132923121303210
private theorem box18909_12_gram123_checked : box18909_12_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram123_run (by decide +kernel)

def box18909_12_gram117 : Tree 12 := .split 23 0x61937653925321536392923163904380213032109253215390514051503150212130321061942153749154915391 3 9 (-45302075980455) box18909_12_gram118 box18909_12_gram123
private theorem box18909_12_gram117_checked : box18909_12_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram116_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram117_run box18909_12_gram117_left_eq box18909_12_gram117_right_eq box18909_12_gram118_checked box18909_12_gram123_checked

private def box18909_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram116_right.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_12_gram124_run0 : Option (Grid 12) := box18909_12_gram124_run0Rows.map Grid.ofRows
private theorem box18909_12_gram124_run0_eq : (box18909_12_gram116_right.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_12_gram124_run0 := by decide +kernel

private theorem box18909_12_gram124_run : box18909_12_gram116_right.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_12_gram124_run0 :=
  box18909_12_gram124_run0_eq

private def box18909_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram124_run0 0 0 3 9 (-45302075980455) false).map Grid.toRows)
private def box18909_12_gram124_left : Option (Grid 12) := box18909_12_gram124_leftRows.map Grid.ofRows
private theorem box18909_12_gram124_left_eq : splitChild? row18909Orientation.signs box18909_12_gram124_run0 0 0 3 9 (-45302075980455) false = box18909_12_gram124_left := by decide +kernel

private def box18909_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram124_run0 0 0 3 9 (-45302075980455) true).map Grid.toRows)
private def box18909_12_gram124_right : Option (Grid 12) := box18909_12_gram124_rightRows.map Grid.ofRows
private theorem box18909_12_gram124_right_eq : splitChild? row18909Orientation.signs box18909_12_gram124_run0 0 0 3 9 (-45302075980455) true = box18909_12_gram124_right := by decide +kernel

private def box18909_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram124_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_12_gram125_run0 : Option (Grid 12) := box18909_12_gram125_run0Rows.map Grid.ofRows
private theorem box18909_12_gram125_run0_eq : (box18909_12_gram124_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_12_gram125_run0 := by decide +kernel

private theorem box18909_12_gram125_run : box18909_12_gram124_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_12_gram125_run0 :=
  box18909_12_gram125_run0_eq

private def box18909_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram125_run0 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram125_left : Option (Grid 12) := box18909_12_gram125_leftRows.map Grid.ofRows
private theorem box18909_12_gram125_left_eq : splitChild? row18909Orientation.signs box18909_12_gram125_run0 0 0 5 9 (50899934969851) false = box18909_12_gram125_left := by decide +kernel

private def box18909_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram125_run0 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram125_right : Option (Grid 12) := box18909_12_gram125_rightRows.map Grid.ofRows
private theorem box18909_12_gram125_right_eq : splitChild? row18909Orientation.signs box18909_12_gram125_run0 0 0 5 9 (50899934969851) true = box18909_12_gram125_right := by decide +kernel

private def box18909_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram125_left.bind (run row18909Orientation.signs 10 0x6194659364932153639263902130321060929253))).map Grid.toRows)
private def box18909_12_gram126_run0 : Option (Grid 12) := box18909_12_gram126_run0Rows.map Grid.ofRows
private theorem box18909_12_gram126_run0_eq : (box18909_12_gram125_left.bind (run row18909Orientation.signs 10 0x6194659364932153639263902130321060929253)) = box18909_12_gram126_run0 := by decide +kernel

private theorem box18909_12_gram126_run : box18909_12_gram125_left.bind (run row18909Orientation.signs 10 0x6194659364932153639263902130321060929253) = box18909_12_gram126_run0 :=
  box18909_12_gram126_run0_eq

private def box18909_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram126_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram126_left : Option (Grid 12) := box18909_12_gram126_leftRows.map Grid.ofRows
private theorem box18909_12_gram126_left_eq : splitChild? row18909Orientation.signs box18909_12_gram126_run0 0 0 1 9 (70450766768023) false = box18909_12_gram126_left := by decide +kernel

private def box18909_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram126_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram126_right : Option (Grid 12) := box18909_12_gram126_rightRows.map Grid.ofRows
private theorem box18909_12_gram126_right_eq : splitChild? row18909Orientation.signs box18909_12_gram126_run0 0 0 1 9 (70450766768023) true = box18909_12_gram126_right := by decide +kernel

private def box18909_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram126_left.bind (run row18909Orientation.signs 14 0x31202196619565946194645392536152653254916391539143913210))).map Grid.toRows)
private def box18909_12_gram127_run0 : Option (Grid 12) := box18909_12_gram127_run0Rows.map Grid.ofRows
private theorem box18909_12_gram127_run0_eq : (box18909_12_gram126_left.bind (run row18909Orientation.signs 14 0x31202196619565946194645392536152653254916391539143913210)) = box18909_12_gram127_run0 := by decide +kernel

private theorem box18909_12_gram127_run : box18909_12_gram126_left.bind (run row18909Orientation.signs 14 0x31202196619565946194645392536152653254916391539143913210) = box18909_12_gram127_run0 :=
  box18909_12_gram127_run0_eq

def box18909_12_gram127 : Tree 12 := .close 14 0x31202196619565946194645392536152653254916391539143913210
private theorem box18909_12_gram127_checked : box18909_12_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram127_run (by decide +kernel)

private def box18909_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram126_right.bind (run row18909Orientation.signs 11 0x21966195916565946194645361526532549163915391))).map Grid.toRows)
private def box18909_12_gram128_run0 : Option (Grid 12) := box18909_12_gram128_run0Rows.map Grid.ofRows
private theorem box18909_12_gram128_run0_eq : (box18909_12_gram126_right.bind (run row18909Orientation.signs 11 0x21966195916565946194645361526532549163915391)) = box18909_12_gram128_run0 := by decide +kernel

private theorem box18909_12_gram128_run : box18909_12_gram126_right.bind (run row18909Orientation.signs 11 0x21966195916565946194645361526532549163915391) = box18909_12_gram128_run0 :=
  box18909_12_gram128_run0_eq

def box18909_12_gram128 : Tree 12 := .close 11 0x21966195916565946194645361526532549163915391
private theorem box18909_12_gram128_checked : box18909_12_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram126_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram128_run (by decide +kernel)

def box18909_12_gram126 : Tree 12 := .split 10 0x6194659364932153639263902130321060929253 1 9 (70450766768023) box18909_12_gram127 box18909_12_gram128
private theorem box18909_12_gram126_checked : box18909_12_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram126_run box18909_12_gram126_left_eq box18909_12_gram126_right_eq box18909_12_gram127_checked box18909_12_gram128_checked

private def box18909_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram125_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051))).map Grid.toRows)
private def box18909_12_gram129_run0 : Option (Grid 12) := box18909_12_gram129_run0Rows.map Grid.ofRows
private theorem box18909_12_gram129_run0_eq : (box18909_12_gram125_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051)) = box18909_12_gram129_run0 := by decide +kernel

private theorem box18909_12_gram129_run : box18909_12_gram125_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051) = box18909_12_gram129_run0 :=
  box18909_12_gram129_run0_eq

private def box18909_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram129_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram129_left : Option (Grid 12) := box18909_12_gram129_leftRows.map Grid.ofRows
private theorem box18909_12_gram129_left_eq : splitChild? row18909Orientation.signs box18909_12_gram129_run0 0 0 1 9 (70450766768023) false = box18909_12_gram129_left := by decide +kernel

private def box18909_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram129_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram129_right : Option (Grid 12) := box18909_12_gram129_rightRows.map Grid.ofRows
private theorem box18909_12_gram129_right_eq : splitChild? row18909Orientation.signs box18909_12_gram129_run0 0 0 1 9 (70450766768023) true = box18909_12_gram129_right := by decide +kernel

private def box18909_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram129_left.bind (run row18909Orientation.signs 14 0x21966195619464539253639261526532639132106194925321535391))).map Grid.toRows)
private def box18909_12_gram130_run0 : Option (Grid 12) := box18909_12_gram130_run0Rows.map Grid.ofRows
private theorem box18909_12_gram130_run0_eq : (box18909_12_gram129_left.bind (run row18909Orientation.signs 14 0x21966195619464539253639261526532639132106194925321535391)) = box18909_12_gram130_run0 := by decide +kernel

private theorem box18909_12_gram130_run : box18909_12_gram129_left.bind (run row18909Orientation.signs 14 0x21966195619464539253639261526532639132106194925321535391) = box18909_12_gram130_run0 :=
  box18909_12_gram130_run0_eq

def box18909_12_gram130 : Tree 12 := .close 14 0x21966195619464539253639261526532639132106194925321535391
private theorem box18909_12_gram130_checked : box18909_12_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram129_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram130_run (by decide +kernel)

private def box18909_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram129_right.bind (run row18909Orientation.signs 13 0x3120219661956594619464539253615265325491639153914391))).map Grid.toRows)
private def box18909_12_gram131_run0 : Option (Grid 12) := box18909_12_gram131_run0Rows.map Grid.ofRows
private theorem box18909_12_gram131_run0_eq : (box18909_12_gram129_right.bind (run row18909Orientation.signs 13 0x3120219661956594619464539253615265325491639153914391)) = box18909_12_gram131_run0 := by decide +kernel

private theorem box18909_12_gram131_run : box18909_12_gram129_right.bind (run row18909Orientation.signs 13 0x3120219661956594619464539253615265325491639153914391) = box18909_12_gram131_run0 :=
  box18909_12_gram131_run0_eq

def box18909_12_gram131 : Tree 12 := .close 13 0x3120219661956594619464539253615265325491639153914391
private theorem box18909_12_gram131_checked : box18909_12_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram131_run (by decide +kernel)

def box18909_12_gram129 : Tree 12 := .split 8 0x61946593649363926390609292539051 1 9 (70450766768023) box18909_12_gram130 box18909_12_gram131
private theorem box18909_12_gram129_checked : box18909_12_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram129_run box18909_12_gram129_left_eq box18909_12_gram129_right_eq box18909_12_gram130_checked box18909_12_gram131_checked

def box18909_12_gram125 : Tree 12 := .split 2 0x43919031 5 9 (50899934969851) box18909_12_gram126 box18909_12_gram129
private theorem box18909_12_gram125_checked : box18909_12_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram124_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram125_run box18909_12_gram125_left_eq box18909_12_gram125_right_eq box18909_12_gram126_checked box18909_12_gram129_checked

private def box18909_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram124_right.bind (run row18909Orientation.signs 8 0x92532153439121303210439521535391))).map Grid.toRows)
private def box18909_12_gram132_run0 : Option (Grid 12) := box18909_12_gram132_run0Rows.map Grid.ofRows
private theorem box18909_12_gram132_run0_eq : (box18909_12_gram124_right.bind (run row18909Orientation.signs 8 0x92532153439121303210439521535391)) = box18909_12_gram132_run0 := by decide +kernel

private theorem box18909_12_gram132_run : box18909_12_gram124_right.bind (run row18909Orientation.signs 8 0x92532153439121303210439521535391) = box18909_12_gram132_run0 :=
  box18909_12_gram132_run0_eq

private def box18909_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram132_run0 0 0 5 9 (50899934969851) false).map Grid.toRows)
private def box18909_12_gram132_left : Option (Grid 12) := box18909_12_gram132_leftRows.map Grid.ofRows
private theorem box18909_12_gram132_left_eq : splitChild? row18909Orientation.signs box18909_12_gram132_run0 0 0 5 9 (50899934969851) false = box18909_12_gram132_left := by decide +kernel

private def box18909_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram132_run0 0 0 5 9 (50899934969851) true).map Grid.toRows)
private def box18909_12_gram132_right : Option (Grid 12) := box18909_12_gram132_rightRows.map Grid.ofRows
private theorem box18909_12_gram132_right_eq : splitChild? row18909Orientation.signs box18909_12_gram132_run0 0 0 5 9 (50899934969851) true = box18909_12_gram132_right := by decide +kernel

private def box18909_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram132_left.bind (run row18909Orientation.signs 12 0x619465936493619363926390321092532153609221303210))).map Grid.toRows)
private def box18909_12_gram133_run0 : Option (Grid 12) := box18909_12_gram133_run0Rows.map Grid.ofRows
private theorem box18909_12_gram133_run0_eq : (box18909_12_gram132_left.bind (run row18909Orientation.signs 12 0x619465936493619363926390321092532153609221303210)) = box18909_12_gram133_run0 := by decide +kernel

private theorem box18909_12_gram133_run : box18909_12_gram132_left.bind (run row18909Orientation.signs 12 0x619465936493619363926390321092532153609221303210) = box18909_12_gram133_run0 :=
  box18909_12_gram133_run0_eq

private def box18909_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram133_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram133_left : Option (Grid 12) := box18909_12_gram133_leftRows.map Grid.ofRows
private theorem box18909_12_gram133_left_eq : splitChild? row18909Orientation.signs box18909_12_gram133_run0 0 0 1 9 (70450766768023) false = box18909_12_gram133_left := by decide +kernel

private def box18909_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram133_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram133_right : Option (Grid 12) := box18909_12_gram133_rightRows.map Grid.ofRows
private theorem box18909_12_gram133_right_eq : splitChild? row18909Orientation.signs box18909_12_gram133_run0 0 0 1 9 (70450766768023) true = box18909_12_gram133_right := by decide +kernel

private def box18909_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram133_left.bind (run row18909Orientation.signs 13 0x3120219661956194649392536352615265326591639153914391))).map Grid.toRows)
private def box18909_12_gram134_run0 : Option (Grid 12) := box18909_12_gram134_run0Rows.map Grid.ofRows
private theorem box18909_12_gram134_run0_eq : (box18909_12_gram133_left.bind (run row18909Orientation.signs 13 0x3120219661956194649392536352615265326591639153914391)) = box18909_12_gram134_run0 := by decide +kernel

private theorem box18909_12_gram134_run : box18909_12_gram133_left.bind (run row18909Orientation.signs 13 0x3120219661956194649392536352615265326591639153914391) = box18909_12_gram134_run0 :=
  box18909_12_gram134_run0_eq

def box18909_12_gram134 : Tree 12 := .close 13 0x3120219661956194649392536352615265326591639153914391
private theorem box18909_12_gram134_checked : box18909_12_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram134_run (by decide +kernel)

private def box18909_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram133_right.bind (run row18909Orientation.signs 10 0x2196619565946194645392536532549163915391))).map Grid.toRows)
private def box18909_12_gram135_run0 : Option (Grid 12) := box18909_12_gram135_run0Rows.map Grid.ofRows
private theorem box18909_12_gram135_run0_eq : (box18909_12_gram133_right.bind (run row18909Orientation.signs 10 0x2196619565946194645392536532549163915391)) = box18909_12_gram135_run0 := by decide +kernel

private theorem box18909_12_gram135_run : box18909_12_gram133_right.bind (run row18909Orientation.signs 10 0x2196619565946194645392536532549163915391) = box18909_12_gram135_run0 :=
  box18909_12_gram135_run0_eq

def box18909_12_gram135 : Tree 12 := .close 10 0x2196619565946194645392536532549163915391
private theorem box18909_12_gram135_checked : box18909_12_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram135_run (by decide +kernel)

def box18909_12_gram133 : Tree 12 := .split 12 0x619465936493619363926390321092532153609221303210 1 9 (70450766768023) box18909_12_gram134 box18909_12_gram135
private theorem box18909_12_gram133_checked : box18909_12_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram133_run box18909_12_gram133_left_eq box18909_12_gram133_right_eq box18909_12_gram134_checked box18909_12_gram135_checked

private def box18909_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram132_right.bind (run row18909Orientation.signs 23 0x43626342643263919341423143212130321042962196619464936193925363926390213032109253215353913210))).map Grid.toRows)
private def box18909_12_gram136_run0 : Option (Grid 12) := box18909_12_gram136_run0Rows.map Grid.ofRows
private theorem box18909_12_gram136_run0_eq : (box18909_12_gram132_right.bind (run row18909Orientation.signs 23 0x43626342643263919341423143212130321042962196619464936193925363926390213032109253215353913210)) = box18909_12_gram136_run0 := by decide +kernel

private theorem box18909_12_gram136_run : box18909_12_gram132_right.bind (run row18909Orientation.signs 23 0x43626342643263919341423143212130321042962196619464936193925363926390213032109253215353913210) = box18909_12_gram136_run0 :=
  box18909_12_gram136_run0_eq

def box18909_12_gram136 : Tree 12 := .close 23 0x43626342643263919341423143212130321042962196619464936193925363926390213032109253215353913210
private theorem box18909_12_gram136_checked : box18909_12_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram136_run (by decide +kernel)

def box18909_12_gram132 : Tree 12 := .split 8 0x92532153439121303210439521535391 5 9 (50899934969851) box18909_12_gram133 box18909_12_gram136
private theorem box18909_12_gram132_checked : box18909_12_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram124_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram132_run box18909_12_gram132_left_eq box18909_12_gram132_right_eq box18909_12_gram133_checked box18909_12_gram136_checked

def box18909_12_gram124 : Tree 12 := .split 3 0x439554919051 3 9 (-45302075980455) box18909_12_gram125 box18909_12_gram132
private theorem box18909_12_gram124_checked : box18909_12_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram116_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram124_run box18909_12_gram124_left_eq box18909_12_gram124_right_eq box18909_12_gram125_checked box18909_12_gram132_checked

def box18909_12_gram116 : Tree 12 := .split 0 0x0 1 9 (55829898340168) box18909_12_gram117 box18909_12_gram124
theorem box18909_12_gram116_checked : box18909_12_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram116_run box18909_12_gram116_left_eq box18909_12_gram116_right_eq box18909_12_gram117_checked box18909_12_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
