module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram925_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_9_gram1005_run0 : Option (Grid 12) := box27686_9_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1005_run0_eq : (box27686_9_gram925_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_9_gram1005_run0 := by decide +kernel

private theorem box27686_9_gram1005_run : box27686_9_gram925_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_9_gram1005_run0 :=
  box27686_9_gram1005_run0_eq

private def box27686_9_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1005_run0 0 0 3 7 (85280263787593) false).map Grid.toRows)
private def box27686_9_gram1005_left : Option (Grid 12) := box27686_9_gram1005_leftRows.map Grid.ofRows
private theorem box27686_9_gram1005_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1005_run0 0 0 3 7 (85280263787593) false = box27686_9_gram1005_left := by decide +kernel

private def box27686_9_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1005_run0 0 0 3 7 (85280263787593) true).map Grid.toRows)
private def box27686_9_gram1005_right : Option (Grid 12) := box27686_9_gram1005_rightRows.map Grid.ofRows
private theorem box27686_9_gram1005_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1005_run0 0 0 3 7 (85280263787593) true = box27686_9_gram1005_right := by decide +kernel

private def box27686_9_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1005_left.bind (run row27686Orientation.signs 7 0xa2733270a072a031703171a575a3))).map Grid.toRows)
private def box27686_9_gram1006_run0 : Option (Grid 12) := box27686_9_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1006_run0_eq : (box27686_9_gram1005_left.bind (run row27686Orientation.signs 7 0xa2733270a072a031703171a575a3)) = box27686_9_gram1006_run0 := by decide +kernel

private theorem box27686_9_gram1006_run : box27686_9_gram1005_left.bind (run row27686Orientation.signs 7 0xa2733270a072a031703171a575a3) = box27686_9_gram1006_run0 :=
  box27686_9_gram1006_run0_eq

private def box27686_9_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1006_run0 0 0 1 7 (-44250227441937) false).map Grid.toRows)
private def box27686_9_gram1006_left : Option (Grid 12) := box27686_9_gram1006_leftRows.map Grid.ofRows
private theorem box27686_9_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1006_run0 0 0 1 7 (-44250227441937) false = box27686_9_gram1006_left := by decide +kernel

private def box27686_9_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1006_run0 0 0 1 7 (-44250227441937) true).map Grid.toRows)
private def box27686_9_gram1006_right : Option (Grid 12) := box27686_9_gram1006_rightRows.map Grid.ofRows
private theorem box27686_9_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1006_run0 0 0 1 7 (-44250227441937) true = box27686_9_gram1006_right := by decide +kernel

private def box27686_9_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1006_left.bind (run row27686Orientation.signs 7 0x32a032a7a273a072a371703132a0))).map Grid.toRows)
private def box27686_9_gram1007_run0 : Option (Grid 12) := box27686_9_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1007_run0_eq : (box27686_9_gram1006_left.bind (run row27686Orientation.signs 7 0x32a032a7a273a072a371703132a0)) = box27686_9_gram1007_run0 := by decide +kernel

private theorem box27686_9_gram1007_run : box27686_9_gram1006_left.bind (run row27686Orientation.signs 7 0x32a032a7a273a072a371703132a0) = box27686_9_gram1007_run0 :=
  box27686_9_gram1007_run0_eq

private def box27686_9_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1007_run0 0 0 1 10 (173416738291973) false).map Grid.toRows)
private def box27686_9_gram1007_left : Option (Grid 12) := box27686_9_gram1007_leftRows.map Grid.ofRows
private theorem box27686_9_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1007_run0 0 0 1 10 (173416738291973) false = box27686_9_gram1007_left := by decide +kernel

private def box27686_9_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1007_run0 0 0 1 10 (173416738291973) true).map Grid.toRows)
private def box27686_9_gram1007_right : Option (Grid 12) := box27686_9_gram1007_rightRows.map Grid.ofRows
private theorem box27686_9_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1007_run0 0 0 1 10 (173416738291973) true = box27686_9_gram1007_right := by decide +kernel

private def box27686_9_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1007_left.bind (run row27686Orientation.signs 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a273321021a7a2732130321021a7a2732130))).map Grid.toRows)
private def box27686_9_gram1008_run0 : Option (Grid 12) := box27686_9_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1008_run0_eq : (box27686_9_gram1007_left.bind (run row27686Orientation.signs 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a273321021a7a2732130321021a7a2732130)) = box27686_9_gram1008_run0 := by decide +kernel

private theorem box27686_9_gram1008_run : box27686_9_gram1007_left.bind (run row27686Orientation.signs 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a273321021a7a2732130321021a7a2732130) = box27686_9_gram1008_run0 :=
  box27686_9_gram1008_run0_eq

private def box27686_9_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1008_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram1008_left : Option (Grid 12) := box27686_9_gram1008_leftRows.map Grid.ofRows
private theorem box27686_9_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1008_run0 0 0 3 7 (73244783899034) false = box27686_9_gram1008_left := by decide +kernel

private def box27686_9_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1008_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram1008_right : Option (Grid 12) := box27686_9_gram1008_rightRows.map Grid.ofRows
private theorem box27686_9_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1008_run0 0 0 3 7 (73244783899034) true = box27686_9_gram1008_right := by decide +kernel

private def box27686_9_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1008_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031))).map Grid.toRows)
private def box27686_9_gram1009_run0 : Option (Grid 12) := box27686_9_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1009_run0_eq : (box27686_9_gram1008_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031)) = box27686_9_gram1009_run0 := by decide +kernel

private theorem box27686_9_gram1009_run : box27686_9_gram1008_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031) = box27686_9_gram1009_run0 :=
  box27686_9_gram1009_run0_eq

def box27686_9_gram1009 : Tree 12 := .close 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031
private theorem box27686_9_gram1009_checked : box27686_9_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1008_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1009_run (by decide +kernel)

private def box27686_9_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1008_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210))).map Grid.toRows)
private def box27686_9_gram1010_run0 : Option (Grid 12) := box27686_9_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1010_run0_eq : (box27686_9_gram1008_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210)) = box27686_9_gram1010_run0 := by decide +kernel

private theorem box27686_9_gram1010_run : box27686_9_gram1008_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210) = box27686_9_gram1010_run0 :=
  box27686_9_gram1010_run0_eq

def box27686_9_gram1010 : Tree 12 := .close 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210
private theorem box27686_9_gram1010_checked : box27686_9_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1008_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1010_run (by decide +kernel)

def box27686_9_gram1008 : Tree 12 := .split 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a273321021a7a2732130321021a7a2732130 3 7 (73244783899034) box27686_9_gram1009 box27686_9_gram1010
private theorem box27686_9_gram1008_checked : box27686_9_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1007_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1008_run box27686_9_gram1008_left_eq box27686_9_gram1008_right_eq box27686_9_gram1009_checked box27686_9_gram1010_checked

private def box27686_9_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1007_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_9_gram1011_run0 : Option (Grid 12) := box27686_9_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1011_run0_eq : (box27686_9_gram1007_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_9_gram1011_run0 := by decide +kernel

private theorem box27686_9_gram1011_run : box27686_9_gram1007_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_9_gram1011_run0 :=
  box27686_9_gram1011_run0_eq

def box27686_9_gram1011 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_9_gram1011_checked : box27686_9_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1007_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1011_run (by decide +kernel)

def box27686_9_gram1007 : Tree 12 := .split 7 0x32a032a7a273a072a371703132a0 1 10 (173416738291973) box27686_9_gram1008 box27686_9_gram1011
private theorem box27686_9_gram1007_checked : box27686_9_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1006_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1007_run box27686_9_gram1007_left_eq box27686_9_gram1007_right_eq box27686_9_gram1008_checked box27686_9_gram1011_checked

private def box27686_9_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1006_right.bind (run row27686Orientation.signs 12 0x21a7a273a37232712130321032a721a7a273a37132a02130))).map Grid.toRows)
private def box27686_9_gram1012_run0 : Option (Grid 12) := box27686_9_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1012_run0_eq : (box27686_9_gram1006_right.bind (run row27686Orientation.signs 12 0x21a7a273a37232712130321032a721a7a273a37132a02130)) = box27686_9_gram1012_run0 := by decide +kernel

private theorem box27686_9_gram1012_run : box27686_9_gram1006_right.bind (run row27686Orientation.signs 12 0x21a7a273a37232712130321032a721a7a273a37132a02130) = box27686_9_gram1012_run0 :=
  box27686_9_gram1012_run0_eq

def box27686_9_gram1012 : Tree 12 := .close 12 0x21a7a273a37232712130321032a721a7a273a37132a02130
private theorem box27686_9_gram1012_checked : box27686_9_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1006_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1012_run (by decide +kernel)

def box27686_9_gram1006 : Tree 12 := .split 7 0xa2733270a072a031703171a575a3 1 7 (-44250227441937) box27686_9_gram1007 box27686_9_gram1012
private theorem box27686_9_gram1006_checked : box27686_9_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1005_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1006_run box27686_9_gram1006_left_eq box27686_9_gram1006_right_eq box27686_9_gram1007_checked box27686_9_gram1012_checked

private def box27686_9_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1005_right.bind (run row27686Orientation.signs 29 0x321032a721a7a273a372a3212130321021a7a2732130321021a7a2732130321032a7a35153412130321054a1a471213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_9_gram1013_run0 : Option (Grid 12) := box27686_9_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1013_run0_eq : (box27686_9_gram1005_right.bind (run row27686Orientation.signs 29 0x321032a721a7a273a372a3212130321021a7a2732130321021a7a2732130321032a7a35153412130321054a1a471213043a732a7a17575a3a273)) = box27686_9_gram1013_run0 := by decide +kernel

private theorem box27686_9_gram1013_run : box27686_9_gram1005_right.bind (run row27686Orientation.signs 29 0x321032a721a7a273a372a3212130321021a7a2732130321021a7a2732130321032a7a35153412130321054a1a471213043a732a7a17575a3a273) = box27686_9_gram1013_run0 :=
  box27686_9_gram1013_run0_eq

def box27686_9_gram1013 : Tree 12 := .close 29 0x321032a721a7a273a372a3212130321021a7a2732130321021a7a2732130321032a7a35153412130321054a1a471213043a732a7a17575a3a273
private theorem box27686_9_gram1013_checked : box27686_9_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1005_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1013_run (by decide +kernel)

def box27686_9_gram1005 : Tree 12 := .split 2 0x75a1a351 3 7 (85280263787593) box27686_9_gram1006 box27686_9_gram1013
theorem box27686_9_gram1005_checked : box27686_9_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram925_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1005_run box27686_9_gram1005_left_eq box27686_9_gram1005_right_eq box27686_9_gram1006_checked box27686_9_gram1013_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
