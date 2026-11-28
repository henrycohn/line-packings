module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1869_right.bind (run row27686Orientation.signs 17 0x3210213032102130321054a121303210a17575a37541213032a7a27354a1a471a351))).map Grid.toRows)
private def box27686_23_gram2037_run0 : Option (Grid 12) := box27686_23_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2037_run0_eq : (box27686_23_gram1869_right.bind (run row27686Orientation.signs 17 0x3210213032102130321054a121303210a17575a37541213032a7a27354a1a471a351)) = box27686_23_gram2037_run0 := by decide +kernel

private theorem box27686_23_gram2037_run : box27686_23_gram1869_right.bind (run row27686Orientation.signs 17 0x3210213032102130321054a121303210a17575a37541213032a7a27354a1a471a351) = box27686_23_gram2037_run0 :=
  box27686_23_gram2037_run0_eq

private def box27686_23_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2037_run0 0 0 3 7 (89859350602758) false).map Grid.toRows)
private def box27686_23_gram2037_left : Option (Grid 12) := box27686_23_gram2037_leftRows.map Grid.ofRows
private theorem box27686_23_gram2037_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2037_run0 0 0 3 7 (89859350602758) false = box27686_23_gram2037_left := by decide +kernel

private def box27686_23_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2037_run0 0 0 3 7 (89859350602758) true).map Grid.toRows)
private def box27686_23_gram2037_right : Option (Grid 12) := box27686_23_gram2037_rightRows.map Grid.ofRows
private theorem box27686_23_gram2037_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2037_run0 0 0 3 7 (89859350602758) true = box27686_23_gram2037_right := by decide +kernel

private def box27686_23_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2037_left.bind (run row27686Orientation.signs 2 0x71a575a3))).map Grid.toRows)
private def box27686_23_gram2038_run0 : Option (Grid 12) := box27686_23_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2038_run0_eq : (box27686_23_gram2037_left.bind (run row27686Orientation.signs 2 0x71a575a3)) = box27686_23_gram2038_run0 := by decide +kernel

private theorem box27686_23_gram2038_run : box27686_23_gram2037_left.bind (run row27686Orientation.signs 2 0x71a575a3) = box27686_23_gram2038_run0 :=
  box27686_23_gram2038_run0_eq

private def box27686_23_gram2038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2038_run0 0 0 1 7 (-50551460486438) false).map Grid.toRows)
private def box27686_23_gram2038_left : Option (Grid 12) := box27686_23_gram2038_leftRows.map Grid.ofRows
private theorem box27686_23_gram2038_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2038_run0 0 0 1 7 (-50551460486438) false = box27686_23_gram2038_left := by decide +kernel

private def box27686_23_gram2038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2038_run0 0 0 1 7 (-50551460486438) true).map Grid.toRows)
private def box27686_23_gram2038_right : Option (Grid 12) := box27686_23_gram2038_rightRows.map Grid.ofRows
private theorem box27686_23_gram2038_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2038_run0 0 0 1 7 (-50551460486438) true = box27686_23_gram2038_right := by decide +kernel

private theorem box27686_23_gram2039_run : box27686_23_gram2038_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2038_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2038_left

private def box27686_23_gram2039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2038_left 0 0 1 10 (177306164335486) false).map Grid.toRows)
private def box27686_23_gram2039_left : Option (Grid 12) := box27686_23_gram2039_leftRows.map Grid.ofRows
private theorem box27686_23_gram2039_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2038_left 0 0 1 10 (177306164335486) false = box27686_23_gram2039_left := by decide +kernel

private def box27686_23_gram2039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2038_left 0 0 1 10 (177306164335486) true).map Grid.toRows)
private def box27686_23_gram2039_right : Option (Grid 12) := box27686_23_gram2039_rightRows.map Grid.ofRows
private theorem box27686_23_gram2039_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2038_left 0 0 1 10 (177306164335486) true = box27686_23_gram2039_right := by decide +kernel

private def box27686_23_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2039_left.bind (run row27686Orientation.signs 7 0x70a2a2737051507370a275a1a031))).map Grid.toRows)
private def box27686_23_gram2040_run0 : Option (Grid 12) := box27686_23_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2040_run0_eq : (box27686_23_gram2039_left.bind (run row27686Orientation.signs 7 0x70a2a2737051507370a275a1a031)) = box27686_23_gram2040_run0 := by decide +kernel

private theorem box27686_23_gram2040_run : box27686_23_gram2039_left.bind (run row27686Orientation.signs 7 0x70a2a2737051507370a275a1a031) = box27686_23_gram2040_run0 :=
  box27686_23_gram2040_run0_eq

private def box27686_23_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2040_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram2040_left : Option (Grid 12) := box27686_23_gram2040_leftRows.map Grid.ofRows
private theorem box27686_23_gram2040_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2040_run0 0 0 3 7 (78023174260863) false = box27686_23_gram2040_left := by decide +kernel

private def box27686_23_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2040_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram2040_right : Option (Grid 12) := box27686_23_gram2040_rightRows.map Grid.ofRows
private theorem box27686_23_gram2040_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2040_run0 0 0 3 7 (78023174260863) true = box27686_23_gram2040_right := by decide +kernel

private def box27686_23_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2040_left.bind (run row27686Orientation.signs 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_23_gram2041_run0 : Option (Grid 12) := box27686_23_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2041_run0_eq : (box27686_23_gram2040_left.bind (run row27686Orientation.signs 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_23_gram2041_run0 := by decide +kernel

private theorem box27686_23_gram2041_run : box27686_23_gram2040_left.bind (run row27686Orientation.signs 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_23_gram2041_run0 :=
  box27686_23_gram2041_run0_eq

def box27686_23_gram2041 : Tree 12 := .close 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_23_gram2041_checked : box27686_23_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2040_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2041_run (by decide +kernel)

private def box27686_23_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2040_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a3212130321032a721a7a2733271a351213032a7a37153713270))).map Grid.toRows)
private def box27686_23_gram2042_run0 : Option (Grid 12) := box27686_23_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2042_run0_eq : (box27686_23_gram2040_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a3212130321032a721a7a2733271a351213032a7a37153713270)) = box27686_23_gram2042_run0 := by decide +kernel

private theorem box27686_23_gram2042_run : box27686_23_gram2040_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a3212130321032a721a7a2733271a351213032a7a37153713270) = box27686_23_gram2042_run0 :=
  box27686_23_gram2042_run0_eq

def box27686_23_gram2042 : Tree 12 := .close 17 0x321032a721a7a273a3212130321032a721a7a2733271a351213032a7a37153713270
private theorem box27686_23_gram2042_checked : box27686_23_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2040_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2042_run (by decide +kernel)

def box27686_23_gram2040 : Tree 12 := .split 7 0x70a2a2737051507370a275a1a031 3 7 (78023174260863) box27686_23_gram2041 box27686_23_gram2042
private theorem box27686_23_gram2040_checked : box27686_23_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2039_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2040_run box27686_23_gram2040_left_eq box27686_23_gram2040_right_eq box27686_23_gram2041_checked box27686_23_gram2042_checked

private def box27686_23_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2039_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram2043_run0 : Option (Grid 12) := box27686_23_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2043_run0_eq : (box27686_23_gram2039_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram2043_run0 := by decide +kernel

private theorem box27686_23_gram2043_run : box27686_23_gram2039_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram2043_run0 :=
  box27686_23_gram2043_run0_eq

def box27686_23_gram2043 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram2043_checked : box27686_23_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2039_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2043_run (by decide +kernel)

def box27686_23_gram2039 : Tree 12 := .split 0 0x0 1 10 (177306164335486) box27686_23_gram2040 box27686_23_gram2043
private theorem box27686_23_gram2039_checked : box27686_23_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2038_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2039_run box27686_23_gram2039_left_eq box27686_23_gram2039_right_eq box27686_23_gram2040_checked box27686_23_gram2043_checked

private def box27686_23_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2038_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a37132712130321032a721a771a575a3a273a371))).map Grid.toRows)
private def box27686_23_gram2044_run0 : Option (Grid 12) := box27686_23_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2044_run0_eq : (box27686_23_gram2038_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a37132712130321032a721a771a575a3a273a371)) = box27686_23_gram2044_run0 := by decide +kernel

private theorem box27686_23_gram2044_run : box27686_23_gram2038_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a37132712130321032a721a771a575a3a273a371) = box27686_23_gram2044_run0 :=
  box27686_23_gram2044_run0_eq

def box27686_23_gram2044 : Tree 12 := .close 14 0x321032a721a7a273a37132712130321032a721a771a575a3a273a371
private theorem box27686_23_gram2044_checked : box27686_23_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2038_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2044_run (by decide +kernel)

def box27686_23_gram2038 : Tree 12 := .split 2 0x71a575a3 1 7 (-50551460486438) box27686_23_gram2039 box27686_23_gram2044
private theorem box27686_23_gram2038_checked : box27686_23_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2037_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2038_run box27686_23_gram2038_left_eq box27686_23_gram2038_right_eq box27686_23_gram2039_checked box27686_23_gram2044_checked

private def box27686_23_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2037_right.bind (run row27686Orientation.signs 32 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321043a732a775a3a27354a1a3515341213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_23_gram2045_run0 : Option (Grid 12) := box27686_23_gram2045_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2045_run0_eq : (box27686_23_gram2037_right.bind (run row27686Orientation.signs 32 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321043a732a775a3a27354a1a3515341213043a732a7a17575a3a273)) = box27686_23_gram2045_run0 := by decide +kernel

private def box27686_23_gram2045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2045_run0.bind (run row27686Orientation.signs 32 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3))).map Grid.toRows)
private def box27686_23_gram2045_run32 : Option (Grid 12) := box27686_23_gram2045_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2045_run32_eq : (box27686_23_gram2045_run0.bind (run row27686Orientation.signs 32 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3)) = box27686_23_gram2045_run32 := by decide +kernel

private def box27686_23_gram2045_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2045_run32.bind (run row27686Orientation.signs 20 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a3515321))).map Grid.toRows)
private def box27686_23_gram2045_run64 : Option (Grid 12) := box27686_23_gram2045_run64Rows.map Grid.ofRows
private theorem box27686_23_gram2045_run64_eq : (box27686_23_gram2045_run32.bind (run row27686Orientation.signs 20 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a3515321)) = box27686_23_gram2045_run64 := by decide +kernel

private theorem box27686_23_gram2045_run : box27686_23_gram2037_right.bind (run row27686Orientation.signs 84 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321043a732a775a3a27354a1a3515341213043a732a7a17575a3a273) = box27686_23_gram2045_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321043a732a775a3a27354a1a3515341213043a732a7a17575a3a273 box27686_23_gram2045_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3 box27686_23_gram2045_run32_eq (box27686_23_gram2045_run64_eq))

private def box27686_23_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2045_run64 0 0 1 7 (-50940205515795) false).map Grid.toRows)
private def box27686_23_gram2045_left : Option (Grid 12) := box27686_23_gram2045_leftRows.map Grid.ofRows
private theorem box27686_23_gram2045_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2045_run64 0 0 1 7 (-50940205515795) false = box27686_23_gram2045_left := by decide +kernel

private def box27686_23_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2045_run64 0 0 1 7 (-50940205515795) true).map Grid.toRows)
private def box27686_23_gram2045_right : Option (Grid 12) := box27686_23_gram2045_rightRows.map Grid.ofRows
private theorem box27686_23_gram2045_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2045_run64 0 0 1 7 (-50940205515795) true = box27686_23_gram2045_right := by decide +kernel

private def box27686_23_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2045_left.bind (run row27686Orientation.signs 8 0xa072a0327032a251a051523121303210))).map Grid.toRows)
private def box27686_23_gram2046_run0 : Option (Grid 12) := box27686_23_gram2046_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2046_run0_eq : (box27686_23_gram2045_left.bind (run row27686Orientation.signs 8 0xa072a0327032a251a051523121303210)) = box27686_23_gram2046_run0 := by decide +kernel

private theorem box27686_23_gram2046_run : box27686_23_gram2045_left.bind (run row27686Orientation.signs 8 0xa072a0327032a251a051523121303210) = box27686_23_gram2046_run0 :=
  box27686_23_gram2046_run0_eq

def box27686_23_gram2046 : Tree 12 := .close 8 0xa072a0327032a251a051523121303210
private theorem box27686_23_gram2046_checked : box27686_23_gram2046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2045_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2046_run (by decide +kernel)

private def box27686_23_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2045_right.bind (run row27686Orientation.signs 3 0x327121303210))).map Grid.toRows)
private def box27686_23_gram2047_run0 : Option (Grid 12) := box27686_23_gram2047_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2047_run0_eq : (box27686_23_gram2045_right.bind (run row27686Orientation.signs 3 0x327121303210)) = box27686_23_gram2047_run0 := by decide +kernel

private theorem box27686_23_gram2047_run : box27686_23_gram2045_right.bind (run row27686Orientation.signs 3 0x327121303210) = box27686_23_gram2047_run0 :=
  box27686_23_gram2047_run0_eq

def box27686_23_gram2047 : Tree 12 := .close 3 0x327121303210
private theorem box27686_23_gram2047_checked : box27686_23_gram2047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2045_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2047_run (by decide +kernel)

def box27686_23_gram2045 : Tree 12 := .split 84 0x32a721a7a273a35153212130321032a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321043a732a775a3a27354a1a3515341213043a732a7a17575a3a273 1 7 (-50940205515795) box27686_23_gram2046 box27686_23_gram2047
private theorem box27686_23_gram2045_checked : box27686_23_gram2045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2037_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2045_run box27686_23_gram2045_left_eq box27686_23_gram2045_right_eq box27686_23_gram2046_checked box27686_23_gram2047_checked

def box27686_23_gram2037 : Tree 12 := .split 17 0x3210213032102130321054a121303210a17575a37541213032a7a27354a1a471a351 3 7 (89859350602758) box27686_23_gram2038 box27686_23_gram2045
theorem box27686_23_gram2037_checked : box27686_23_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1869_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2037_run box27686_23_gram2037_left_eq box27686_23_gram2037_right_eq box27686_23_gram2038_checked box27686_23_gram2045_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
