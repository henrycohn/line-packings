module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram231_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_14_gram232_run0 : Option (Grid 12) := box18909_14_gram232_run0Rows.map Grid.ofRows
private theorem box18909_14_gram232_run0_eq : (box18909_14_gram231_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_14_gram232_run0 := by decide +kernel

private theorem box18909_14_gram232_run : box18909_14_gram231_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_14_gram232_run0 :=
  box18909_14_gram232_run0_eq

private def box18909_14_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram232_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18909_14_gram232_left : Option (Grid 12) := box18909_14_gram232_leftRows.map Grid.ofRows
private theorem box18909_14_gram232_left_eq : splitChild? row18909Orientation.signs box18909_14_gram232_run0 0 0 3 9 (-96485009565134) false = box18909_14_gram232_left := by decide +kernel

private def box18909_14_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram232_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18909_14_gram232_right : Option (Grid 12) := box18909_14_gram232_rightRows.map Grid.ofRows
private theorem box18909_14_gram232_right_eq : splitChild? row18909Orientation.signs box18909_14_gram232_run0 0 0 3 9 (-96485009565134) true = box18909_14_gram232_right := by decide +kernel

private def box18909_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram232_left.bind (run row18909Orientation.signs 32 0xa397a1952153a971a95121303210539732a5a1952153a05275a1a291a971a9513210a3975397a195215375a1a971a9515397a195759375a1a971a951a195a971a951a195a971a951a195a971a951a1957193))).map Grid.toRows)
private def box18909_14_gram233_run0 : Option (Grid 12) := box18909_14_gram233_run0Rows.map Grid.ofRows
private theorem box18909_14_gram233_run0_eq : (box18909_14_gram232_left.bind (run row18909Orientation.signs 32 0xa397a1952153a971a95121303210539732a5a1952153a05275a1a291a971a9513210a3975397a195215375a1a971a9515397a195759375a1a971a951a195a971a951a195a971a951a195a971a951a1957193)) = box18909_14_gram233_run0 := by decide +kernel

private def box18909_14_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram233_run0.bind (run row18909Orientation.signs 9 0xa397a1952153a971a95121303210539732a5))).map Grid.toRows)
private def box18909_14_gram233_run32 : Option (Grid 12) := box18909_14_gram233_run32Rows.map Grid.ofRows
private theorem box18909_14_gram233_run32_eq : (box18909_14_gram233_run0.bind (run row18909Orientation.signs 9 0xa397a1952153a971a95121303210539732a5)) = box18909_14_gram233_run32 := by decide +kernel

private theorem box18909_14_gram233_run : box18909_14_gram232_left.bind (run row18909Orientation.signs 41 0xa397a1952153a971a95121303210539732a5a1952153a05275a1a291a971a9513210a3975397a195215375a1a971a9515397a195759375a1a971a951a195a971a951a195a971a951a195a971a951a1957193) = box18909_14_gram233_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0xa397a1952153a971a95121303210539732a5a1952153a05275a1a291a971a9513210a3975397a195215375a1a971a9515397a195759375a1a971a951a195a971a951a195a971a951a195a971a951a1957193 box18909_14_gram233_run0_eq (box18909_14_gram233_run32_eq)

private def box18909_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram233_run32 0 0 5 9 (117464439461730) false).map Grid.toRows)
private def box18909_14_gram233_left : Option (Grid 12) := box18909_14_gram233_leftRows.map Grid.ofRows
private theorem box18909_14_gram233_left_eq : splitChild? row18909Orientation.signs box18909_14_gram233_run32 0 0 5 9 (117464439461730) false = box18909_14_gram233_left := by decide +kernel

private def box18909_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram233_run32 0 0 5 9 (117464439461730) true).map Grid.toRows)
private def box18909_14_gram233_right : Option (Grid 12) := box18909_14_gram233_rightRows.map Grid.ofRows
private theorem box18909_14_gram233_right_eq : splitChild? row18909Orientation.signs box18909_14_gram233_run32 0 0 5 9 (117464439461730) true = box18909_14_gram233_right := by decide +kernel

private def box18909_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram233_left.bind (run row18909Orientation.signs 10 0xa951a931a39791a5a195a951a93191a5a195a953))).map Grid.toRows)
private def box18909_14_gram234_run0 : Option (Grid 12) := box18909_14_gram234_run0Rows.map Grid.ofRows
private theorem box18909_14_gram234_run0_eq : (box18909_14_gram233_left.bind (run row18909Orientation.signs 10 0xa951a931a39791a5a195a951a93191a5a195a953)) = box18909_14_gram234_run0 := by decide +kernel

private theorem box18909_14_gram234_run : box18909_14_gram233_left.bind (run row18909Orientation.signs 10 0xa951a931a39791a5a195a951a93191a5a195a953) = box18909_14_gram234_run0 :=
  box18909_14_gram234_run0_eq

def box18909_14_gram234 : Tree 12 := .close 10 0xa951a931a39791a5a195a951a93191a5a195a953
private theorem box18909_14_gram234_checked : box18909_14_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram233_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram234_run (by decide +kernel)

private def box18909_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram233_right.bind (run row18909Orientation.signs 12 0xa031a130a397a195a052a291a971a9519251a03121303210))).map Grid.toRows)
private def box18909_14_gram235_run0 : Option (Grid 12) := box18909_14_gram235_run0Rows.map Grid.ofRows
private theorem box18909_14_gram235_run0_eq : (box18909_14_gram233_right.bind (run row18909Orientation.signs 12 0xa031a130a397a195a052a291a971a9519251a03121303210)) = box18909_14_gram235_run0 := by decide +kernel

private theorem box18909_14_gram235_run : box18909_14_gram233_right.bind (run row18909Orientation.signs 12 0xa031a130a397a195a052a291a971a9519251a03121303210) = box18909_14_gram235_run0 :=
  box18909_14_gram235_run0_eq

def box18909_14_gram235 : Tree 12 := .close 12 0xa031a130a397a195a052a291a971a9519251a03121303210
private theorem box18909_14_gram235_checked : box18909_14_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram233_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram235_run (by decide +kernel)

def box18909_14_gram233 : Tree 12 := .split 41 0xa397a1952153a971a95121303210539732a5a1952153a05275a1a291a971a9513210a3975397a195215375a1a971a9515397a195759375a1a971a951a195a971a951a195a971a951a195a971a951a1957193 5 9 (117464439461730) box18909_14_gram234 box18909_14_gram235
private theorem box18909_14_gram233_checked : box18909_14_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram232_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram233_run box18909_14_gram233_left_eq box18909_14_gram233_right_eq box18909_14_gram234_checked box18909_14_gram235_checked

private def box18909_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram232_right.bind (run row18909Orientation.signs 12 0x915292519231213032102195923121303210219332919231))).map Grid.toRows)
private def box18909_14_gram236_run0 : Option (Grid 12) := box18909_14_gram236_run0Rows.map Grid.ofRows
private theorem box18909_14_gram236_run0_eq : (box18909_14_gram232_right.bind (run row18909Orientation.signs 12 0x915292519231213032102195923121303210219332919231)) = box18909_14_gram236_run0 := by decide +kernel

private theorem box18909_14_gram236_run : box18909_14_gram232_right.bind (run row18909Orientation.signs 12 0x915292519231213032102195923121303210219332919231) = box18909_14_gram236_run0 :=
  box18909_14_gram236_run0_eq

def box18909_14_gram236 : Tree 12 := .close 12 0x915292519231213032102195923121303210219332919231
private theorem box18909_14_gram236_checked : box18909_14_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram232_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram236_run (by decide +kernel)

def box18909_14_gram232 : Tree 12 := .split 1 0x9251 3 9 (-96485009565134) box18909_14_gram233 box18909_14_gram236
theorem box18909_14_gram232_checked : box18909_14_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram231_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram232_run box18909_14_gram232_left_eq box18909_14_gram232_right_eq box18909_14_gram233_checked box18909_14_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
