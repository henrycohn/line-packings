module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram223_left.bind (run row18909Orientation.signs 32 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a1959251))).map Grid.toRows)
private def box18909_13_gram224_run0 : Option (Grid 12) := box18909_13_gram224_run0Rows.map Grid.ofRows
private theorem box18909_13_gram224_run0_eq : (box18909_13_gram223_left.bind (run row18909Orientation.signs 32 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a1959251)) = box18909_13_gram224_run0 := by decide +kernel

private def box18909_13_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram224_run0.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_13_gram224_run32 : Option (Grid 12) := box18909_13_gram224_run32Rows.map Grid.ofRows
private theorem box18909_13_gram224_run32_eq : (box18909_13_gram224_run0.bind (run row18909Orientation.signs 1 0xa195)) = box18909_13_gram224_run32 := by decide +kernel

private theorem box18909_13_gram224_run : box18909_13_gram223_left.bind (run row18909Orientation.signs 33 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a1959251) = box18909_13_gram224_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a1959251 box18909_13_gram224_run0_eq (box18909_13_gram224_run32_eq)

private def box18909_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram224_run32 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18909_13_gram224_left : Option (Grid 12) := box18909_13_gram224_leftRows.map Grid.ofRows
private theorem box18909_13_gram224_left_eq : splitChild? row18909Orientation.signs box18909_13_gram224_run32 0 0 3 9 (-95661427252296) false = box18909_13_gram224_left := by decide +kernel

private def box18909_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram224_run32 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18909_13_gram224_right : Option (Grid 12) := box18909_13_gram224_rightRows.map Grid.ofRows
private theorem box18909_13_gram224_right_eq : splitChild? row18909Orientation.signs box18909_13_gram224_run32 0 0 3 9 (-95661427252296) true = box18909_13_gram224_right := by decide +kernel

private def box18909_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram224_left.bind (run row18909Orientation.signs 29 0x953153212130321093a732a52195a3523291a9519251923121303210539732a5a195a253215375a1a391a291a971a39753977593719375a1a951))).map Grid.toRows)
private def box18909_13_gram225_run0 : Option (Grid 12) := box18909_13_gram225_run0Rows.map Grid.ofRows
private theorem box18909_13_gram225_run0_eq : (box18909_13_gram224_left.bind (run row18909Orientation.signs 29 0x953153212130321093a732a52195a3523291a9519251923121303210539732a5a195a253215375a1a391a291a971a39753977593719375a1a951)) = box18909_13_gram225_run0 := by decide +kernel

private theorem box18909_13_gram225_run : box18909_13_gram224_left.bind (run row18909Orientation.signs 29 0x953153212130321093a732a52195a3523291a9519251923121303210539732a5a195a253215375a1a391a291a971a39753977593719375a1a951) = box18909_13_gram225_run0 :=
  box18909_13_gram225_run0_eq

def box18909_13_gram225 : Tree 12 := .close 29 0x953153212130321093a732a52195a3523291a9519251923121303210539732a5a195a253215375a1a391a291a971a39753977593719375a1a951
private theorem box18909_13_gram225_checked : box18909_13_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram224_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram225_run (by decide +kernel)

private def box18909_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram224_right.bind (run row18909Orientation.signs 14 0x92519231213032102195953291323291925192312130321021933291))).map Grid.toRows)
private def box18909_13_gram226_run0 : Option (Grid 12) := box18909_13_gram226_run0Rows.map Grid.ofRows
private theorem box18909_13_gram226_run0_eq : (box18909_13_gram224_right.bind (run row18909Orientation.signs 14 0x92519231213032102195953291323291925192312130321021933291)) = box18909_13_gram226_run0 := by decide +kernel

private theorem box18909_13_gram226_run : box18909_13_gram224_right.bind (run row18909Orientation.signs 14 0x92519231213032102195953291323291925192312130321021933291) = box18909_13_gram226_run0 :=
  box18909_13_gram226_run0_eq

def box18909_13_gram226 : Tree 12 := .close 14 0x92519231213032102195953291323291925192312130321021933291
private theorem box18909_13_gram226_checked : box18909_13_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram224_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram226_run (by decide +kernel)

def box18909_13_gram224 : Tree 12 := .split 33 0xa195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a971a195a971a951a195a971a1959251 3 9 (-95661427252296) box18909_13_gram225 box18909_13_gram226
theorem box18909_13_gram224_checked : box18909_13_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram223_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram224_run box18909_13_gram224_left_eq box18909_13_gram224_right_eq box18909_13_gram225_checked box18909_13_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
