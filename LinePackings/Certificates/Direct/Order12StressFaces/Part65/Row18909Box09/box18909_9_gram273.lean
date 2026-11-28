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
private def box18909_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram272_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_9_gram273_run0 : Option (Grid 12) := box18909_9_gram273_run0Rows.map Grid.ofRows
private theorem box18909_9_gram273_run0_eq : (box18909_9_gram272_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_9_gram273_run0 := by decide +kernel

private theorem box18909_9_gram273_run : box18909_9_gram272_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_9_gram273_run0 :=
  box18909_9_gram273_run0_eq

private def box18909_9_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram273_run0 0 0 3 9 (-71030937398474) false).map Grid.toRows)
private def box18909_9_gram273_left : Option (Grid 12) := box18909_9_gram273_leftRows.map Grid.ofRows
private theorem box18909_9_gram273_left_eq : splitChild? row18909Orientation.signs box18909_9_gram273_run0 0 0 3 9 (-71030937398474) false = box18909_9_gram273_left := by decide +kernel

private def box18909_9_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram273_run0 0 0 3 9 (-71030937398474) true).map Grid.toRows)
private def box18909_9_gram273_right : Option (Grid 12) := box18909_9_gram273_rightRows.map Grid.ofRows
private theorem box18909_9_gram273_right_eq : splitChild? row18909Orientation.signs box18909_9_gram273_run0 0 0 3 9 (-71030937398474) true = box18909_9_gram273_right := by decide +kernel

private def box18909_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram273_left.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
private def box18909_9_gram274_run0 : Option (Grid 12) := box18909_9_gram274_run0Rows.map Grid.ofRows
private theorem box18909_9_gram274_run0_eq : (box18909_9_gram273_left.bind (run row18909Orientation.signs 1 0x9532)) = box18909_9_gram274_run0 := by decide +kernel

private theorem box18909_9_gram274_run : box18909_9_gram273_left.bind (run row18909Orientation.signs 1 0x9532) = box18909_9_gram274_run0 :=
  box18909_9_gram274_run0_eq

private def box18909_9_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram274_run0 0 0 5 9 (161895435240601) false).map Grid.toRows)
private def box18909_9_gram274_left : Option (Grid 12) := box18909_9_gram274_leftRows.map Grid.ofRows
private theorem box18909_9_gram274_left_eq : splitChild? row18909Orientation.signs box18909_9_gram274_run0 0 0 5 9 (161895435240601) false = box18909_9_gram274_left := by decide +kernel

private def box18909_9_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram274_run0 0 0 5 9 (161895435240601) true).map Grid.toRows)
private def box18909_9_gram274_right : Option (Grid 12) := box18909_9_gram274_rightRows.map Grid.ofRows
private theorem box18909_9_gram274_right_eq : splitChild? row18909Orientation.signs box18909_9_gram274_run0 0 0 5 9 (161895435240601) true = box18909_9_gram274_right := by decide +kernel

private def box18909_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram274_left.bind (run row18909Orientation.signs 21 0xa195a971a951a195a971a9513210a195a971a95121303210a195a971a951a195a95121303210a1952195))).map Grid.toRows)
private def box18909_9_gram275_run0 : Option (Grid 12) := box18909_9_gram275_run0Rows.map Grid.ofRows
private theorem box18909_9_gram275_run0_eq : (box18909_9_gram274_left.bind (run row18909Orientation.signs 21 0xa195a971a951a195a971a9513210a195a971a95121303210a195a971a951a195a95121303210a1952195)) = box18909_9_gram275_run0 := by decide +kernel

private theorem box18909_9_gram275_run : box18909_9_gram274_left.bind (run row18909Orientation.signs 21 0xa195a971a951a195a971a9513210a195a971a95121303210a195a971a951a195a95121303210a1952195) = box18909_9_gram275_run0 :=
  box18909_9_gram275_run0_eq

private def box18909_9_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram275_run0 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram275_left : Option (Grid 12) := box18909_9_gram275_leftRows.map Grid.ofRows
private theorem box18909_9_gram275_left_eq : splitChild? row18909Orientation.signs box18909_9_gram275_run0 0 0 1 9 (53376985817371) false = box18909_9_gram275_left := by decide +kernel

private def box18909_9_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram275_run0 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram275_right : Option (Grid 12) := box18909_9_gram275_rightRows.map Grid.ofRows
private theorem box18909_9_gram275_right_eq : splitChild? row18909Orientation.signs box18909_9_gram275_run0 0 0 1 9 (53376985817371) true = box18909_9_gram275_right := by decide +kernel

private def box18909_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram275_left.bind (run row18909Orientation.signs 10 0x9321213093a72195a352a2913291a971a9519251))).map Grid.toRows)
private def box18909_9_gram276_run0 : Option (Grid 12) := box18909_9_gram276_run0Rows.map Grid.ofRows
private theorem box18909_9_gram276_run0_eq : (box18909_9_gram275_left.bind (run row18909Orientation.signs 10 0x9321213093a72195a352a2913291a971a9519251)) = box18909_9_gram276_run0 := by decide +kernel

private theorem box18909_9_gram276_run : box18909_9_gram275_left.bind (run row18909Orientation.signs 10 0x9321213093a72195a352a2913291a971a9519251) = box18909_9_gram276_run0 :=
  box18909_9_gram276_run0_eq

def box18909_9_gram276 : Tree 12 := .close 10 0x9321213093a72195a352a2913291a971a9519251
private theorem box18909_9_gram276_checked : box18909_9_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram275_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram276_run (by decide +kernel)

private def box18909_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram275_right.bind (run row18909Orientation.signs 23 0x312032a553212130a39732a5a291a971a951a397a195a971a951a195a971a951a195a971a951a195a971a9519251))).map Grid.toRows)
private def box18909_9_gram277_run0 : Option (Grid 12) := box18909_9_gram277_run0Rows.map Grid.ofRows
private theorem box18909_9_gram277_run0_eq : (box18909_9_gram275_right.bind (run row18909Orientation.signs 23 0x312032a553212130a39732a5a291a971a951a397a195a971a951a195a971a951a195a971a951a195a971a9519251)) = box18909_9_gram277_run0 := by decide +kernel

private theorem box18909_9_gram277_run : box18909_9_gram275_right.bind (run row18909Orientation.signs 23 0x312032a553212130a39732a5a291a971a951a397a195a971a951a195a971a951a195a971a951a195a971a9519251) = box18909_9_gram277_run0 :=
  box18909_9_gram277_run0_eq

def box18909_9_gram277 : Tree 12 := .close 23 0x312032a553212130a39732a5a291a971a951a397a195a971a951a195a971a951a195a971a951a195a971a9519251
private theorem box18909_9_gram277_checked : box18909_9_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram275_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram277_run (by decide +kernel)

def box18909_9_gram275 : Tree 12 := .split 21 0xa195a971a951a195a971a9513210a195a971a95121303210a195a971a951a195a95121303210a1952195 1 9 (53376985817371) box18909_9_gram276 box18909_9_gram277
private theorem box18909_9_gram275_checked : box18909_9_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram274_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram275_run box18909_9_gram275_left_eq box18909_9_gram275_right_eq box18909_9_gram276_checked box18909_9_gram277_checked

private def box18909_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram274_right.bind (run row18909Orientation.signs 1 0x2195))).map Grid.toRows)
private def box18909_9_gram278_run0 : Option (Grid 12) := box18909_9_gram278_run0Rows.map Grid.ofRows
private theorem box18909_9_gram278_run0_eq : (box18909_9_gram274_right.bind (run row18909Orientation.signs 1 0x2195)) = box18909_9_gram278_run0 := by decide +kernel

private theorem box18909_9_gram278_run : box18909_9_gram274_right.bind (run row18909Orientation.signs 1 0x2195) = box18909_9_gram278_run0 :=
  box18909_9_gram278_run0_eq

def box18909_9_gram278 : Tree 12 := .close 1 0x2195
private theorem box18909_9_gram278_checked : box18909_9_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram274_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram278_run (by decide +kernel)

def box18909_9_gram274 : Tree 12 := .split 1 0x9532 5 9 (161895435240601) box18909_9_gram275 box18909_9_gram278
private theorem box18909_9_gram274_checked : box18909_9_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram273_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram274_run box18909_9_gram274_left_eq box18909_9_gram274_right_eq box18909_9_gram275_checked box18909_9_gram278_checked

private def box18909_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram273_right.bind (run row18909Orientation.signs 9 0x925192312130321021959532913232919231))).map Grid.toRows)
private def box18909_9_gram279_run0 : Option (Grid 12) := box18909_9_gram279_run0Rows.map Grid.ofRows
private theorem box18909_9_gram279_run0_eq : (box18909_9_gram273_right.bind (run row18909Orientation.signs 9 0x925192312130321021959532913232919231)) = box18909_9_gram279_run0 := by decide +kernel

private theorem box18909_9_gram279_run : box18909_9_gram273_right.bind (run row18909Orientation.signs 9 0x925192312130321021959532913232919231) = box18909_9_gram279_run0 :=
  box18909_9_gram279_run0_eq

def box18909_9_gram279 : Tree 12 := .close 9 0x925192312130321021959532913232919231
private theorem box18909_9_gram279_checked : box18909_9_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram273_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram279_run (by decide +kernel)

def box18909_9_gram273 : Tree 12 := .split 1 0x9251 3 9 (-71030937398474) box18909_9_gram274 box18909_9_gram279
theorem box18909_9_gram273_checked : box18909_9_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram272_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram273_run box18909_9_gram273_left_eq box18909_9_gram273_right_eq box18909_9_gram274_checked box18909_9_gram279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
