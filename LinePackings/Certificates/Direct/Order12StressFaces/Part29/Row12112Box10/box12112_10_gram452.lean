module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram348_right.bind (run row12112Orientation.signs 15 0x321072832130321021303210613021303210425365826032823172302130))).map Grid.toRows)
private def box12112_10_gram452_run0 : Option (Grid 12) := box12112_10_gram452_run0Rows.map Grid.ofRows
private theorem box12112_10_gram452_run0_eq : (box12112_10_gram348_right.bind (run row12112Orientation.signs 15 0x321072832130321021303210613021303210425365826032823172302130)) = box12112_10_gram452_run0 := by decide +kernel

private theorem box12112_10_gram452_run : box12112_10_gram348_right.bind (run row12112Orientation.signs 15 0x321072832130321021303210613021303210425365826032823172302130) = box12112_10_gram452_run0 :=
  box12112_10_gram452_run0_eq

private def box12112_10_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram452_run0 0 0 3 6 (61559657458800) false).map Grid.toRows)
private def box12112_10_gram452_left : Option (Grid 12) := box12112_10_gram452_leftRows.map Grid.ofRows
private theorem box12112_10_gram452_left_eq : splitChild? row12112Orientation.signs box12112_10_gram452_run0 0 0 3 6 (61559657458800) false = box12112_10_gram452_left := by decide +kernel

private def box12112_10_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram452_run0 0 0 3 6 (61559657458800) true).map Grid.toRows)
private def box12112_10_gram452_right : Option (Grid 12) := box12112_10_gram452_rightRows.map Grid.ofRows
private theorem box12112_10_gram452_right_eq : splitChild? row12112Orientation.signs box12112_10_gram452_run0 0 0 3 6 (61559657458800) true = box12112_10_gram452_right := by decide +kernel

private def box12112_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram452_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_10_gram453_run0 : Option (Grid 12) := box12112_10_gram453_run0Rows.map Grid.ofRows
private theorem box12112_10_gram453_run0_eq : (box12112_10_gram452_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_10_gram453_run0 := by decide +kernel

private theorem box12112_10_gram453_run : box12112_10_gram452_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_10_gram453_run0 :=
  box12112_10_gram453_run0_eq

private def box12112_10_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram453_run0 0 0 3 6 (37516303597493) false).map Grid.toRows)
private def box12112_10_gram453_left : Option (Grid 12) := box12112_10_gram453_leftRows.map Grid.ofRows
private theorem box12112_10_gram453_left_eq : splitChild? row12112Orientation.signs box12112_10_gram453_run0 0 0 3 6 (37516303597493) false = box12112_10_gram453_left := by decide +kernel

private def box12112_10_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram453_run0 0 0 3 6 (37516303597493) true).map Grid.toRows)
private def box12112_10_gram453_right : Option (Grid 12) := box12112_10_gram453_rightRows.map Grid.ofRows
private theorem box12112_10_gram453_right_eq : splitChild? row12112Orientation.signs box12112_10_gram453_run0 0 0 3 6 (37516303597493) true = box12112_10_gram453_right := by decide +kernel

private theorem box12112_10_gram454_run : box12112_10_gram453_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram453_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram453_left

private def box12112_10_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram453_left 0 0 2 8 (-132740955737660) false).map Grid.toRows)
private def box12112_10_gram454_left : Option (Grid 12) := box12112_10_gram454_leftRows.map Grid.ofRows
private theorem box12112_10_gram454_left_eq : splitChild? row12112Orientation.signs box12112_10_gram453_left 0 0 2 8 (-132740955737660) false = box12112_10_gram454_left := by decide +kernel

private def box12112_10_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram453_left 0 0 2 8 (-132740955737660) true).map Grid.toRows)
private def box12112_10_gram454_right : Option (Grid 12) := box12112_10_gram454_rightRows.map Grid.ofRows
private theorem box12112_10_gram454_right_eq : splitChild? row12112Orientation.signs box12112_10_gram453_left 0 0 2 8 (-132740955737660) true = box12112_10_gram454_right := by decide +kernel

private def box12112_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram454_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram455_run0 : Option (Grid 12) := box12112_10_gram455_run0Rows.map Grid.ofRows
private theorem box12112_10_gram455_run0_eq : (box12112_10_gram454_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram455_run0 := by decide +kernel

private theorem box12112_10_gram455_run : box12112_10_gram454_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram455_run0 :=
  box12112_10_gram455_run0_eq

def box12112_10_gram455 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram455_checked : box12112_10_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram455_run (by decide +kernel)

private def box12112_10_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram454_right.bind (run row12112Orientation.signs 2 0x92718132))).map Grid.toRows)
private def box12112_10_gram456_run0 : Option (Grid 12) := box12112_10_gram456_run0Rows.map Grid.ofRows
private theorem box12112_10_gram456_run0_eq : (box12112_10_gram454_right.bind (run row12112Orientation.signs 2 0x92718132)) = box12112_10_gram456_run0 := by decide +kernel

private theorem box12112_10_gram456_run : box12112_10_gram454_right.bind (run row12112Orientation.signs 2 0x92718132) = box12112_10_gram456_run0 :=
  box12112_10_gram456_run0_eq

private def box12112_10_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram456_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram456_left : Option (Grid 12) := box12112_10_gram456_leftRows.map Grid.ofRows
private theorem box12112_10_gram456_left_eq : splitChild? row12112Orientation.signs box12112_10_gram456_run0 0 0 3 6 (25494626666839) false = box12112_10_gram456_left := by decide +kernel

private def box12112_10_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram456_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram456_right : Option (Grid 12) := box12112_10_gram456_rightRows.map Grid.ofRows
private theorem box12112_10_gram456_right_eq : splitChild? row12112Orientation.signs box12112_10_gram456_run0 0 0 3 6 (25494626666839) true = box12112_10_gram456_right := by decide +kernel

private def box12112_10_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram456_left.bind (run row12112Orientation.signs 32 0x6320609880969086806390529071869092869183869295829362905295869286506365829071869070638692956292719071903176839183706393628632763265326032))).map Grid.toRows)
private def box12112_10_gram457_run0 : Option (Grid 12) := box12112_10_gram457_run0Rows.map Grid.ofRows
private theorem box12112_10_gram457_run0_eq : (box12112_10_gram456_left.bind (run row12112Orientation.signs 32 0x6320609880969086806390529071869092869183869295829362905295869286506365829071869070638692956292719071903176839183706393628632763265326032)) = box12112_10_gram457_run0 := by decide +kernel

private def box12112_10_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram457_run0.bind (run row12112Orientation.signs 2 0x63206098))).map Grid.toRows)
private def box12112_10_gram457_run32 : Option (Grid 12) := box12112_10_gram457_run32Rows.map Grid.ofRows
private theorem box12112_10_gram457_run32_eq : (box12112_10_gram457_run0.bind (run row12112Orientation.signs 2 0x63206098)) = box12112_10_gram457_run32 := by decide +kernel

private theorem box12112_10_gram457_run : box12112_10_gram456_left.bind (run row12112Orientation.signs 34 0x6320609880969086806390529071869092869183869295829362905295869286506365829071869070638692956292719071903176839183706393628632763265326032) = box12112_10_gram457_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6320609880969086806390529071869092869183869295829362905295869286506365829071869070638692956292719071903176839183706393628632763265326032 box12112_10_gram457_run0_eq (box12112_10_gram457_run32_eq)

def box12112_10_gram457 : Tree 12 := .close 34 0x6320609880969086806390529071869092869183869295829362905295869286506365829071869070638692956292719071903176839183706393628632763265326032
private theorem box12112_10_gram457_checked : box12112_10_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram456_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram457_run (by decide +kernel)

private def box12112_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram456_right.bind (run row12112Orientation.signs 4 0x4031439191839362))).map Grid.toRows)
private def box12112_10_gram458_run0 : Option (Grid 12) := box12112_10_gram458_run0Rows.map Grid.ofRows
private theorem box12112_10_gram458_run0_eq : (box12112_10_gram456_right.bind (run row12112Orientation.signs 4 0x4031439191839362)) = box12112_10_gram458_run0 := by decide +kernel

private theorem box12112_10_gram458_run : box12112_10_gram456_right.bind (run row12112Orientation.signs 4 0x4031439191839362) = box12112_10_gram458_run0 :=
  box12112_10_gram458_run0_eq

private def box12112_10_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram458_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram458_left : Option (Grid 12) := box12112_10_gram458_leftRows.map Grid.ofRows
private theorem box12112_10_gram458_left_eq : splitChild? row12112Orientation.signs box12112_10_gram458_run0 0 0 2 3 (89073671873253) false = box12112_10_gram458_left := by decide +kernel

private def box12112_10_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram458_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram458_right : Option (Grid 12) := box12112_10_gram458_rightRows.map Grid.ofRows
private theorem box12112_10_gram458_right_eq : splitChild? row12112Orientation.signs box12112_10_gram458_run0 0 0 2 3 (89073671873253) true = box12112_10_gram458_right := by decide +kernel

private def box12112_10_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram458_left.bind (run row12112Orientation.signs 12 0x619464304391918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_10_gram459_run0 : Option (Grid 12) := box12112_10_gram459_run0Rows.map Grid.ofRows
private theorem box12112_10_gram459_run0_eq : (box12112_10_gram458_left.bind (run row12112Orientation.signs 12 0x619464304391918393628152813261325132603292712130)) = box12112_10_gram459_run0 := by decide +kernel

private theorem box12112_10_gram459_run : box12112_10_gram458_left.bind (run row12112Orientation.signs 12 0x619464304391918393628152813261325132603292712130) = box12112_10_gram459_run0 :=
  box12112_10_gram459_run0_eq

def box12112_10_gram459 : Tree 12 := .close 12 0x619464304391918393628152813261325132603292712130
private theorem box12112_10_gram459_checked : box12112_10_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram459_run (by decide +kernel)

private def box12112_10_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram458_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_10_gram460_run0 : Option (Grid 12) := box12112_10_gram460_run0Rows.map Grid.ofRows
private theorem box12112_10_gram460_run0_eq : (box12112_10_gram458_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_10_gram460_run0 := by decide +kernel

private theorem box12112_10_gram460_run : box12112_10_gram458_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_10_gram460_run0 :=
  box12112_10_gram460_run0_eq

def box12112_10_gram460 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_10_gram460_checked : box12112_10_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram460_run (by decide +kernel)

def box12112_10_gram458 : Tree 12 := .split 4 0x4031439191839362 2 3 (89073671873253) box12112_10_gram459 box12112_10_gram460
private theorem box12112_10_gram458_checked : box12112_10_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram456_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram458_run box12112_10_gram458_left_eq box12112_10_gram458_right_eq box12112_10_gram459_checked box12112_10_gram460_checked

def box12112_10_gram456 : Tree 12 := .split 2 0x92718132 3 6 (25494626666839) box12112_10_gram457 box12112_10_gram458
private theorem box12112_10_gram456_checked : box12112_10_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram456_run box12112_10_gram456_left_eq box12112_10_gram456_right_eq box12112_10_gram457_checked box12112_10_gram458_checked

def box12112_10_gram454 : Tree 12 := .split 0 0x0 2 8 (-132740955737660) box12112_10_gram455 box12112_10_gram456
private theorem box12112_10_gram454_checked : box12112_10_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram454_run box12112_10_gram454_left_eq box12112_10_gram454_right_eq box12112_10_gram455_checked box12112_10_gram456_checked

private def box12112_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram453_right.bind (run row12112Orientation.signs 5 0xb160b063865365326132))).map Grid.toRows)
private def box12112_10_gram461_run0 : Option (Grid 12) := box12112_10_gram461_run0Rows.map Grid.ofRows
private theorem box12112_10_gram461_run0_eq : (box12112_10_gram453_right.bind (run row12112Orientation.signs 5 0xb160b063865365326132)) = box12112_10_gram461_run0 := by decide +kernel

private theorem box12112_10_gram461_run : box12112_10_gram453_right.bind (run row12112Orientation.signs 5 0xb160b063865365326132) = box12112_10_gram461_run0 :=
  box12112_10_gram461_run0_eq

private def box12112_10_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram461_run0 0 0 2 8 (-132740955737660) false).map Grid.toRows)
private def box12112_10_gram461_left : Option (Grid 12) := box12112_10_gram461_leftRows.map Grid.ofRows
private theorem box12112_10_gram461_left_eq : splitChild? row12112Orientation.signs box12112_10_gram461_run0 0 0 2 8 (-132740955737660) false = box12112_10_gram461_left := by decide +kernel

private def box12112_10_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram461_run0 0 0 2 8 (-132740955737660) true).map Grid.toRows)
private def box12112_10_gram461_right : Option (Grid 12) := box12112_10_gram461_rightRows.map Grid.ofRows
private theorem box12112_10_gram461_right_eq : splitChild? row12112Orientation.signs box12112_10_gram461_run0 0 0 2 8 (-132740955737660) true = box12112_10_gram461_right := by decide +kernel

private def box12112_10_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram461_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram462_run0 : Option (Grid 12) := box12112_10_gram462_run0Rows.map Grid.ofRows
private theorem box12112_10_gram462_run0_eq : (box12112_10_gram461_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram462_run0 := by decide +kernel

private theorem box12112_10_gram462_run : box12112_10_gram461_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram462_run0 :=
  box12112_10_gram462_run0_eq

def box12112_10_gram462 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram462_checked : box12112_10_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram462_run (by decide +kernel)

private def box12112_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram461_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_10_gram463_run0 : Option (Grid 12) := box12112_10_gram463_run0Rows.map Grid.ofRows
private theorem box12112_10_gram463_run0_eq : (box12112_10_gram461_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_10_gram463_run0 := by decide +kernel

private theorem box12112_10_gram463_run : box12112_10_gram461_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_10_gram463_run0 :=
  box12112_10_gram463_run0_eq

private def box12112_10_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram463_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram463_left : Option (Grid 12) := box12112_10_gram463_leftRows.map Grid.ofRows
private theorem box12112_10_gram463_left_eq : splitChild? row12112Orientation.signs box12112_10_gram463_run0 0 0 3 6 (49537980528146) false = box12112_10_gram463_left := by decide +kernel

private def box12112_10_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram463_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram463_right : Option (Grid 12) := box12112_10_gram463_rightRows.map Grid.ofRows
private theorem box12112_10_gram463_right_eq : splitChild? row12112Orientation.signs box12112_10_gram463_run0 0 0 3 6 (49537980528146) true = box12112_10_gram463_right := by decide +kernel

private def box12112_10_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram463_left.bind (run row12112Orientation.signs 12 0x403186904391907193629271918370639362906276326032))).map Grid.toRows)
private def box12112_10_gram464_run0 : Option (Grid 12) := box12112_10_gram464_run0Rows.map Grid.ofRows
private theorem box12112_10_gram464_run0_eq : (box12112_10_gram463_left.bind (run row12112Orientation.signs 12 0x403186904391907193629271918370639362906276326032)) = box12112_10_gram464_run0 := by decide +kernel

private theorem box12112_10_gram464_run : box12112_10_gram463_left.bind (run row12112Orientation.signs 12 0x403186904391907193629271918370639362906276326032) = box12112_10_gram464_run0 :=
  box12112_10_gram464_run0_eq

private def box12112_10_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram464_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram464_left : Option (Grid 12) := box12112_10_gram464_leftRows.map Grid.ofRows
private theorem box12112_10_gram464_left_eq : splitChild? row12112Orientation.signs box12112_10_gram464_run0 0 0 2 3 (89073671873253) false = box12112_10_gram464_left := by decide +kernel

private def box12112_10_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram464_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram464_right : Option (Grid 12) := box12112_10_gram464_rightRows.map Grid.ofRows
private theorem box12112_10_gram464_right_eq : splitChild? row12112Orientation.signs box12112_10_gram464_run0 0 0 2 3 (89073671873253) true = box12112_10_gram464_right := by decide +kernel

private def box12112_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram464_left.bind (run row12112Orientation.signs 12 0x619464304391918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_10_gram465_run0 : Option (Grid 12) := box12112_10_gram465_run0Rows.map Grid.ofRows
private theorem box12112_10_gram465_run0_eq : (box12112_10_gram464_left.bind (run row12112Orientation.signs 12 0x619464304391918393628152813261325132603292712130)) = box12112_10_gram465_run0 := by decide +kernel

private theorem box12112_10_gram465_run : box12112_10_gram464_left.bind (run row12112Orientation.signs 12 0x619464304391918393628152813261325132603292712130) = box12112_10_gram465_run0 :=
  box12112_10_gram465_run0_eq

def box12112_10_gram465 : Tree 12 := .close 12 0x619464304391918393628152813261325132603292712130
private theorem box12112_10_gram465_checked : box12112_10_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram464_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram465_run (by decide +kernel)

private def box12112_10_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram464_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132))).map Grid.toRows)
private def box12112_10_gram466_run0 : Option (Grid 12) := box12112_10_gram466_run0Rows.map Grid.ofRows
private theorem box12112_10_gram466_run0_eq : (box12112_10_gram464_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132)) = box12112_10_gram466_run0 := by decide +kernel

private theorem box12112_10_gram466_run : box12112_10_gram464_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132) = box12112_10_gram466_run0 :=
  box12112_10_gram466_run0_eq

def box12112_10_gram466 : Tree 12 := .close 7 0x6198819691839362863281326132
private theorem box12112_10_gram466_checked : box12112_10_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram464_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram466_run (by decide +kernel)

def box12112_10_gram464 : Tree 12 := .split 12 0x403186904391907193629271918370639362906276326032 2 3 (89073671873253) box12112_10_gram465 box12112_10_gram466
private theorem box12112_10_gram464_checked : box12112_10_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram463_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram464_run box12112_10_gram464_left_eq box12112_10_gram464_right_eq box12112_10_gram465_checked box12112_10_gram466_checked

private def box12112_10_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram463_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372869090719183b26370639362768390626032))).map Grid.toRows)
private def box12112_10_gram467_run0 : Option (Grid 12) := box12112_10_gram467_run0Rows.map Grid.ofRows
private theorem box12112_10_gram467_run0_eq : (box12112_10_gram463_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372869090719183b26370639362768390626032)) = box12112_10_gram467_run0 := by decide +kernel

private theorem box12112_10_gram467_run : box12112_10_gram463_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372869090719183b26370639362768390626032) = box12112_10_gram467_run0 :=
  box12112_10_gram467_run0_eq

private def box12112_10_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram467_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram467_left : Option (Grid 12) := box12112_10_gram467_leftRows.map Grid.ofRows
private theorem box12112_10_gram467_left_eq : splitChild? row12112Orientation.signs box12112_10_gram467_run0 0 0 2 3 (89073671873253) false = box12112_10_gram467_left := by decide +kernel

private def box12112_10_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram467_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram467_right : Option (Grid 12) := box12112_10_gram467_rightRows.map Grid.ofRows
private theorem box12112_10_gram467_right_eq : splitChild? row12112Orientation.signs box12112_10_gram467_run0 0 0 2 3 (89073671873253) true = box12112_10_gram467_right := by decide +kernel

private def box12112_10_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram467_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a19472839183b263b37293626532613251322130))).map Grid.toRows)
private def box12112_10_gram468_run0 : Option (Grid 12) := box12112_10_gram468_run0Rows.map Grid.ofRows
private theorem box12112_10_gram468_run0_eq : (box12112_10_gram467_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a19472839183b263b37293626532613251322130)) = box12112_10_gram468_run0 := by decide +kernel

private theorem box12112_10_gram468_run : box12112_10_gram467_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a19472839183b263b37293626532613251322130) = box12112_10_gram468_run0 :=
  box12112_10_gram468_run0_eq

def box12112_10_gram468 : Tree 12 := .close 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a19472839183b263b37293626532613251322130
private theorem box12112_10_gram468_checked : box12112_10_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram467_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram468_run (by decide +kernel)

private def box12112_10_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram467_right.bind (run row12112Orientation.signs 11 0x91839362321081969286918393628632813261322130))).map Grid.toRows)
private def box12112_10_gram469_run0 : Option (Grid 12) := box12112_10_gram469_run0Rows.map Grid.ofRows
private theorem box12112_10_gram469_run0_eq : (box12112_10_gram467_right.bind (run row12112Orientation.signs 11 0x91839362321081969286918393628632813261322130)) = box12112_10_gram469_run0 := by decide +kernel

private theorem box12112_10_gram469_run : box12112_10_gram467_right.bind (run row12112Orientation.signs 11 0x91839362321081969286918393628632813261322130) = box12112_10_gram469_run0 :=
  box12112_10_gram469_run0_eq

def box12112_10_gram469 : Tree 12 := .close 11 0x91839362321081969286918393628632813261322130
private theorem box12112_10_gram469_checked : box12112_10_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram467_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram469_run (by decide +kernel)

def box12112_10_gram467 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372869090719183b26370639362768390626032 2 3 (89073671873253) box12112_10_gram468 box12112_10_gram469
private theorem box12112_10_gram467_checked : box12112_10_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram463_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram467_run box12112_10_gram467_left_eq box12112_10_gram467_right_eq box12112_10_gram468_checked box12112_10_gram469_checked

def box12112_10_gram463 : Tree 12 := .split 3 0x927172858132 3 6 (49537980528146) box12112_10_gram464 box12112_10_gram467
private theorem box12112_10_gram463_checked : box12112_10_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram463_run box12112_10_gram463_left_eq box12112_10_gram463_right_eq box12112_10_gram464_checked box12112_10_gram467_checked

def box12112_10_gram461 : Tree 12 := .split 5 0xb160b063865365326132 2 8 (-132740955737660) box12112_10_gram462 box12112_10_gram463
private theorem box12112_10_gram461_checked : box12112_10_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram461_run box12112_10_gram461_left_eq box12112_10_gram461_right_eq box12112_10_gram462_checked box12112_10_gram463_checked

def box12112_10_gram453 : Tree 12 := .split 6 0x752151325120506365326032 3 6 (37516303597493) box12112_10_gram454 box12112_10_gram461
private theorem box12112_10_gram453_checked : box12112_10_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram452_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram453_run box12112_10_gram453_left_eq box12112_10_gram453_right_eq box12112_10_gram454_checked box12112_10_gram461_checked

private def box12112_10_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram452_right.bind (run row12112Orientation.signs 7 0x9172752151325120506365326032))).map Grid.toRows)
private def box12112_10_gram470_run0 : Option (Grid 12) := box12112_10_gram470_run0Rows.map Grid.ofRows
private theorem box12112_10_gram470_run0_eq : (box12112_10_gram452_right.bind (run row12112Orientation.signs 7 0x9172752151325120506365326032)) = box12112_10_gram470_run0 := by decide +kernel

private theorem box12112_10_gram470_run : box12112_10_gram452_right.bind (run row12112Orientation.signs 7 0x9172752151325120506365326032) = box12112_10_gram470_run0 :=
  box12112_10_gram470_run0_eq

private def box12112_10_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram470_run0 0 0 3 6 (85603011320107) false).map Grid.toRows)
private def box12112_10_gram470_left : Option (Grid 12) := box12112_10_gram470_leftRows.map Grid.ofRows
private theorem box12112_10_gram470_left_eq : splitChild? row12112Orientation.signs box12112_10_gram470_run0 0 0 3 6 (85603011320107) false = box12112_10_gram470_left := by decide +kernel

private def box12112_10_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram470_run0 0 0 3 6 (85603011320107) true).map Grid.toRows)
private def box12112_10_gram470_right : Option (Grid 12) := box12112_10_gram470_rightRows.map Grid.ofRows
private theorem box12112_10_gram470_right_eq : splitChild? row12112Orientation.signs box12112_10_gram470_run0 0 0 3 6 (85603011320107) true = box12112_10_gram470_right := by decide +kernel

private def box12112_10_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram470_left.bind (run row12112Orientation.signs 3 0x9271b120b063))).map Grid.toRows)
private def box12112_10_gram471_run0 : Option (Grid 12) := box12112_10_gram471_run0Rows.map Grid.ofRows
private theorem box12112_10_gram471_run0_eq : (box12112_10_gram470_left.bind (run row12112Orientation.signs 3 0x9271b120b063)) = box12112_10_gram471_run0 := by decide +kernel

private theorem box12112_10_gram471_run : box12112_10_gram470_left.bind (run row12112Orientation.signs 3 0x9271b120b063) = box12112_10_gram471_run0 :=
  box12112_10_gram471_run0_eq

private def box12112_10_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram471_run0 0 0 2 8 (-132740955737660) false).map Grid.toRows)
private def box12112_10_gram471_left : Option (Grid 12) := box12112_10_gram471_leftRows.map Grid.ofRows
private theorem box12112_10_gram471_left_eq : splitChild? row12112Orientation.signs box12112_10_gram471_run0 0 0 2 8 (-132740955737660) false = box12112_10_gram471_left := by decide +kernel

private def box12112_10_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram471_run0 0 0 2 8 (-132740955737660) true).map Grid.toRows)
private def box12112_10_gram471_right : Option (Grid 12) := box12112_10_gram471_rightRows.map Grid.ofRows
private theorem box12112_10_gram471_right_eq : splitChild? row12112Orientation.signs box12112_10_gram471_run0 0 0 2 8 (-132740955737660) true = box12112_10_gram471_right := by decide +kernel

private def box12112_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram471_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram472_run0 : Option (Grid 12) := box12112_10_gram472_run0Rows.map Grid.ofRows
private theorem box12112_10_gram472_run0_eq : (box12112_10_gram471_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram472_run0 := by decide +kernel

private theorem box12112_10_gram472_run : box12112_10_gram471_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram472_run0 :=
  box12112_10_gram472_run0_eq

def box12112_10_gram472 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram472_checked : box12112_10_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram471_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram472_run (by decide +kernel)

private def box12112_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram471_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_10_gram473_run0 : Option (Grid 12) := box12112_10_gram473_run0Rows.map Grid.ofRows
private theorem box12112_10_gram473_run0_eq : (box12112_10_gram471_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_10_gram473_run0 := by decide +kernel

private theorem box12112_10_gram473_run : box12112_10_gram471_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_10_gram473_run0 :=
  box12112_10_gram473_run0_eq

private def box12112_10_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram473_run0 0 0 3 6 (73581334389453) false).map Grid.toRows)
private def box12112_10_gram473_left : Option (Grid 12) := box12112_10_gram473_leftRows.map Grid.ofRows
private theorem box12112_10_gram473_left_eq : splitChild? row12112Orientation.signs box12112_10_gram473_run0 0 0 3 6 (73581334389453) false = box12112_10_gram473_left := by decide +kernel

private def box12112_10_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram473_run0 0 0 3 6 (73581334389453) true).map Grid.toRows)
private def box12112_10_gram473_right : Option (Grid 12) := box12112_10_gram473_rightRows.map Grid.ofRows
private theorem box12112_10_gram473_right_eq : splitChild? row12112Orientation.signs box12112_10_gram473_run0 0 0 3 6 (73581334389453) true = box12112_10_gram473_right := by decide +kernel

private def box12112_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram473_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132))).map Grid.toRows)
private def box12112_10_gram474_run0 : Option (Grid 12) := box12112_10_gram474_run0Rows.map Grid.ofRows
private theorem box12112_10_gram474_run0_eq : (box12112_10_gram473_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132)) = box12112_10_gram474_run0 := by decide +kernel

private theorem box12112_10_gram474_run : box12112_10_gram473_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132) = box12112_10_gram474_run0 :=
  box12112_10_gram474_run0_eq

private def box12112_10_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram474_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram474_left : Option (Grid 12) := box12112_10_gram474_leftRows.map Grid.ofRows
private theorem box12112_10_gram474_left_eq : splitChild? row12112Orientation.signs box12112_10_gram474_run0 0 0 2 3 (89073671873253) false = box12112_10_gram474_left := by decide +kernel

private def box12112_10_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram474_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram474_right : Option (Grid 12) := box12112_10_gram474_rightRows.map Grid.ofRows
private theorem box12112_10_gram474_right_eq : splitChild? row12112Orientation.signs box12112_10_gram474_run0 0 0 2 3 (89073671873253) true = box12112_10_gram474_right := by decide +kernel

private def box12112_10_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram474_left.bind (run row12112Orientation.signs 29 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a19472837183b563b263b372b17293629162815265328132613251322130))).map Grid.toRows)
private def box12112_10_gram475_run0 : Option (Grid 12) := box12112_10_gram475_run0Rows.map Grid.ofRows
private theorem box12112_10_gram475_run0_eq : (box12112_10_gram474_left.bind (run row12112Orientation.signs 29 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a19472837183b563b263b372b17293629162815265328132613251322130)) = box12112_10_gram475_run0 := by decide +kernel

private theorem box12112_10_gram475_run : box12112_10_gram474_left.bind (run row12112Orientation.signs 29 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a19472837183b563b263b372b17293629162815265328132613251322130) = box12112_10_gram475_run0 :=
  box12112_10_gram475_run0_eq

def box12112_10_gram475 : Tree 12 := .close 29 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a19472837183b563b263b372b17293629162815265328132613251322130
private theorem box12112_10_gram475_checked : box12112_10_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram474_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram475_run (by decide +kernel)

private def box12112_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram474_right.bind (run row12112Orientation.signs 20 0x6194645154ba6532b4326132513243912130421032109183b563b263425393626532813292712130))).map Grid.toRows)
private def box12112_10_gram476_run0 : Option (Grid 12) := box12112_10_gram476_run0Rows.map Grid.ofRows
private theorem box12112_10_gram476_run0_eq : (box12112_10_gram474_right.bind (run row12112Orientation.signs 20 0x6194645154ba6532b4326132513243912130421032109183b563b263425393626532813292712130)) = box12112_10_gram476_run0 := by decide +kernel

private theorem box12112_10_gram476_run : box12112_10_gram474_right.bind (run row12112Orientation.signs 20 0x6194645154ba6532b4326132513243912130421032109183b563b263425393626532813292712130) = box12112_10_gram476_run0 :=
  box12112_10_gram476_run0_eq

def box12112_10_gram476 : Tree 12 := .close 20 0x6194645154ba6532b4326132513243912130421032109183b563b263425393626532813292712130
private theorem box12112_10_gram476_checked : box12112_10_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram476_run (by decide +kernel)

def box12112_10_gram474 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263936291626132 2 3 (89073671873253) box12112_10_gram475 box12112_10_gram476
private theorem box12112_10_gram474_checked : box12112_10_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram474_run box12112_10_gram474_left_eq box12112_10_gram474_right_eq box12112_10_gram475_checked box12112_10_gram476_checked

private def box12112_10_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram473_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26340314391936291626132))).map Grid.toRows)
private def box12112_10_gram477_run0 : Option (Grid 12) := box12112_10_gram477_run0Rows.map Grid.ofRows
private theorem box12112_10_gram477_run0_eq : (box12112_10_gram473_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26340314391936291626132)) = box12112_10_gram477_run0 := by decide +kernel

private theorem box12112_10_gram477_run : box12112_10_gram473_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26340314391936291626132) = box12112_10_gram477_run0 :=
  box12112_10_gram477_run0_eq

private def box12112_10_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram477_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram477_left : Option (Grid 12) := box12112_10_gram477_leftRows.map Grid.ofRows
private theorem box12112_10_gram477_left_eq : splitChild? row12112Orientation.signs box12112_10_gram477_run0 0 0 2 3 (89073671873253) false = box12112_10_gram477_left := by decide +kernel

private def box12112_10_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram477_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram477_right : Option (Grid 12) := box12112_10_gram477_rightRows.map Grid.ofRows
private theorem box12112_10_gram477_right_eq : splitChild? row12112Orientation.signs box12112_10_gram477_run0 0 0 2 3 (89073671873253) true = box12112_10_gram477_right := by decide +kernel

private def box12112_10_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram477_left.bind (run row12112Orientation.signs 25 0x21b7b1a4b263b372a152b432a2b143914210b1a5a1947183b563b263b372b172936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_10_gram478_run0 : Option (Grid 12) := box12112_10_gram478_run0Rows.map Grid.ofRows
private theorem box12112_10_gram478_run0_eq : (box12112_10_gram477_left.bind (run row12112Orientation.signs 25 0x21b7b1a4b263b372a152b432a2b143914210b1a5a1947183b563b263b372b172936291628152653281326132513292712130)) = box12112_10_gram478_run0 := by decide +kernel

private theorem box12112_10_gram478_run : box12112_10_gram477_left.bind (run row12112Orientation.signs 25 0x21b7b1a4b263b372a152b432a2b143914210b1a5a1947183b563b263b372b172936291628152653281326132513292712130) = box12112_10_gram478_run0 :=
  box12112_10_gram478_run0_eq

def box12112_10_gram478 : Tree 12 := .close 25 0x21b7b1a4b263b372a152b432a2b143914210b1a5a1947183b563b263b372b172936291628152653281326132513292712130
private theorem box12112_10_gram478_checked : box12112_10_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram477_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram478_run (by decide +kernel)

private def box12112_10_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram477_right.bind (run row12112Orientation.signs 14 0x6194645154bab5636532b43261325132432121304210321042532130))).map Grid.toRows)
private def box12112_10_gram479_run0 : Option (Grid 12) := box12112_10_gram479_run0Rows.map Grid.ofRows
private theorem box12112_10_gram479_run0_eq : (box12112_10_gram477_right.bind (run row12112Orientation.signs 14 0x6194645154bab5636532b43261325132432121304210321042532130)) = box12112_10_gram479_run0 := by decide +kernel

private theorem box12112_10_gram479_run : box12112_10_gram477_right.bind (run row12112Orientation.signs 14 0x6194645154bab5636532b43261325132432121304210321042532130) = box12112_10_gram479_run0 :=
  box12112_10_gram479_run0_eq

def box12112_10_gram479 : Tree 12 := .close 14 0x6194645154bab5636532b43261325132432121304210321042532130
private theorem box12112_10_gram479_checked : box12112_10_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram479_run (by decide +kernel)

def box12112_10_gram477 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b26340314391936291626132 2 3 (89073671873253) box12112_10_gram478 box12112_10_gram479
private theorem box12112_10_gram477_checked : box12112_10_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram477_run box12112_10_gram477_left_eq box12112_10_gram477_right_eq box12112_10_gram478_checked box12112_10_gram479_checked

def box12112_10_gram473 : Tree 12 := .split 1 0x7285 3 6 (73581334389453) box12112_10_gram474 box12112_10_gram477
private theorem box12112_10_gram473_checked : box12112_10_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram471_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram473_run box12112_10_gram473_left_eq box12112_10_gram473_right_eq box12112_10_gram474_checked box12112_10_gram477_checked

def box12112_10_gram471 : Tree 12 := .split 3 0x9271b120b063 2 8 (-132740955737660) box12112_10_gram472 box12112_10_gram473
private theorem box12112_10_gram471_checked : box12112_10_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram471_run box12112_10_gram471_left_eq box12112_10_gram471_right_eq box12112_10_gram472_checked box12112_10_gram473_checked

private def box12112_10_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram470_right.bind (run row12112Orientation.signs 3 0x9271b120b063))).map Grid.toRows)
private def box12112_10_gram480_run0 : Option (Grid 12) := box12112_10_gram480_run0Rows.map Grid.ofRows
private theorem box12112_10_gram480_run0_eq : (box12112_10_gram470_right.bind (run row12112Orientation.signs 3 0x9271b120b063)) = box12112_10_gram480_run0 := by decide +kernel

private theorem box12112_10_gram480_run : box12112_10_gram470_right.bind (run row12112Orientation.signs 3 0x9271b120b063) = box12112_10_gram480_run0 :=
  box12112_10_gram480_run0_eq

private def box12112_10_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram480_run0 0 0 2 8 (-132740955737660) false).map Grid.toRows)
private def box12112_10_gram480_left : Option (Grid 12) := box12112_10_gram480_leftRows.map Grid.ofRows
private theorem box12112_10_gram480_left_eq : splitChild? row12112Orientation.signs box12112_10_gram480_run0 0 0 2 8 (-132740955737660) false = box12112_10_gram480_left := by decide +kernel

private def box12112_10_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram480_run0 0 0 2 8 (-132740955737660) true).map Grid.toRows)
private def box12112_10_gram480_right : Option (Grid 12) := box12112_10_gram480_rightRows.map Grid.ofRows
private theorem box12112_10_gram480_right_eq : splitChild? row12112Orientation.signs box12112_10_gram480_run0 0 0 2 8 (-132740955737660) true = box12112_10_gram480_right := by decide +kernel

private def box12112_10_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram480_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram481_run0 : Option (Grid 12) := box12112_10_gram481_run0Rows.map Grid.ofRows
private theorem box12112_10_gram481_run0_eq : (box12112_10_gram480_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram481_run0 := by decide +kernel

private theorem box12112_10_gram481_run : box12112_10_gram480_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram481_run0 :=
  box12112_10_gram481_run0_eq

def box12112_10_gram481 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram481_checked : box12112_10_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram480_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram481_run (by decide +kernel)

private def box12112_10_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram480_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_10_gram482_run0 : Option (Grid 12) := box12112_10_gram482_run0Rows.map Grid.ofRows
private theorem box12112_10_gram482_run0_eq : (box12112_10_gram480_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_10_gram482_run0 := by decide +kernel

private theorem box12112_10_gram482_run : box12112_10_gram480_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_10_gram482_run0 :=
  box12112_10_gram482_run0_eq

private def box12112_10_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram482_run0 0 0 3 6 (97624688250760) false).map Grid.toRows)
private def box12112_10_gram482_left : Option (Grid 12) := box12112_10_gram482_leftRows.map Grid.ofRows
private theorem box12112_10_gram482_left_eq : splitChild? row12112Orientation.signs box12112_10_gram482_run0 0 0 3 6 (97624688250760) false = box12112_10_gram482_left := by decide +kernel

private def box12112_10_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram482_run0 0 0 3 6 (97624688250760) true).map Grid.toRows)
private def box12112_10_gram482_right : Option (Grid 12) := box12112_10_gram482_rightRows.map Grid.ofRows
private theorem box12112_10_gram482_right_eq : splitChild? row12112Orientation.signs box12112_10_gram482_run0 0 0 3 6 (97624688250760) true = box12112_10_gram482_right := by decide +kernel

private def box12112_10_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram482_left.bind (run row12112Orientation.signs 11 0xb263b3724031b263b3724391a194b263936291626132))).map Grid.toRows)
private def box12112_10_gram483_run0 : Option (Grid 12) := box12112_10_gram483_run0Rows.map Grid.ofRows
private theorem box12112_10_gram483_run0_eq : (box12112_10_gram482_left.bind (run row12112Orientation.signs 11 0xb263b3724031b263b3724391a194b263936291626132)) = box12112_10_gram483_run0 := by decide +kernel

private theorem box12112_10_gram483_run : box12112_10_gram482_left.bind (run row12112Orientation.signs 11 0xb263b3724031b263b3724391a194b263936291626132) = box12112_10_gram483_run0 :=
  box12112_10_gram483_run0_eq

private def box12112_10_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram483_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram483_left : Option (Grid 12) := box12112_10_gram483_leftRows.map Grid.ofRows
private theorem box12112_10_gram483_left_eq : splitChild? row12112Orientation.signs box12112_10_gram483_run0 0 0 2 3 (89073671873253) false = box12112_10_gram483_left := by decide +kernel

private def box12112_10_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram483_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram483_right : Option (Grid 12) := box12112_10_gram483_rightRows.map Grid.ofRows
private theorem box12112_10_gram483_right_eq : splitChild? row12112Orientation.signs box12112_10_gram483_run0 0 0 2 3 (89073671873253) true = box12112_10_gram483_right := by decide +kernel

private def box12112_10_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram483_left.bind (run row12112Orientation.signs 17 0xb1a4b172a152b432a2b143214210b1a57283b563b263b372b172b362653251322130))).map Grid.toRows)
private def box12112_10_gram484_run0 : Option (Grid 12) := box12112_10_gram484_run0Rows.map Grid.ofRows
private theorem box12112_10_gram484_run0_eq : (box12112_10_gram483_left.bind (run row12112Orientation.signs 17 0xb1a4b172a152b432a2b143214210b1a57283b563b263b372b172b362653251322130)) = box12112_10_gram484_run0 := by decide +kernel

private theorem box12112_10_gram484_run : box12112_10_gram483_left.bind (run row12112Orientation.signs 17 0xb1a4b172a152b432a2b143214210b1a57283b563b263b372b172b362653251322130) = box12112_10_gram484_run0 :=
  box12112_10_gram484_run0_eq

def box12112_10_gram484 : Tree 12 := .close 17 0xb1a4b172a152b432a2b143214210b1a57283b563b263b372b172b362653251322130
private theorem box12112_10_gram484_checked : box12112_10_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram483_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram484_run (by decide +kernel)

private def box12112_10_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram483_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b4329271645143514251978054ba4296728572837183b563b263706376b2b372b362916290626532b4326432813261325132603290717521432121304210321072837183b26370634253b3729062813260322130))).map Grid.toRows)
private def box12112_10_gram485_run0 : Option (Grid 12) := box12112_10_gram485_run0Rows.map Grid.ofRows
private theorem box12112_10_gram485_run0_eq : (box12112_10_gram483_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b4329271645143514251978054ba4296728572837183b563b263706376b2b372b362916290626532b4326432813261325132603290717521432121304210321072837183b26370634253b3729062813260322130)) = box12112_10_gram485_run0 := by decide +kernel

private def box12112_10_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram485_run0.bind (run row12112Orientation.signs 16 0xb194b463b972b372b172b962b4329271645143514251978054ba429672857283))).map Grid.toRows)
private def box12112_10_gram485_run32 : Option (Grid 12) := box12112_10_gram485_run32Rows.map Grid.ofRows
private theorem box12112_10_gram485_run32_eq : (box12112_10_gram485_run0.bind (run row12112Orientation.signs 16 0xb194b463b972b372b172b962b4329271645143514251978054ba429672857283)) = box12112_10_gram485_run32 := by decide +kernel

private theorem box12112_10_gram485_run : box12112_10_gram483_right.bind (run row12112Orientation.signs 48 0xb194b463b972b372b172b962b4329271645143514251978054ba4296728572837183b563b263706376b2b372b362916290626532b4326432813261325132603290717521432121304210321072837183b26370634253b3729062813260322130) = box12112_10_gram485_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb194b463b972b372b172b962b4329271645143514251978054ba4296728572837183b563b263706376b2b372b362916290626532b4326432813261325132603290717521432121304210321072837183b26370634253b3729062813260322130 box12112_10_gram485_run0_eq (box12112_10_gram485_run32_eq)

def box12112_10_gram485 : Tree 12 := .close 48 0xb194b463b972b372b172b962b4329271645143514251978054ba4296728572837183b563b263706376b2b372b362916290626532b4326432813261325132603290717521432121304210321072837183b26370634253b3729062813260322130
private theorem box12112_10_gram485_checked : box12112_10_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram483_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram485_run (by decide +kernel)

def box12112_10_gram483 : Tree 12 := .split 11 0xb263b3724031b263b3724391a194b263936291626132 2 3 (89073671873253) box12112_10_gram484 box12112_10_gram485
private theorem box12112_10_gram483_checked : box12112_10_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram482_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram483_run box12112_10_gram483_left_eq box12112_10_gram483_right_eq box12112_10_gram484_checked box12112_10_gram485_checked

private def box12112_10_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram482_right.bind (run row12112Orientation.signs 27 0xb263b372b362b263b37240314210b263b372b3624391b263b37293629271907172857563b26372637063a19476839162906265326132))).map Grid.toRows)
private def box12112_10_gram486_run0 : Option (Grid 12) := box12112_10_gram486_run0Rows.map Grid.ofRows
private theorem box12112_10_gram486_run0_eq : (box12112_10_gram482_right.bind (run row12112Orientation.signs 27 0xb263b372b362b263b37240314210b263b372b3624391b263b37293629271907172857563b26372637063a19476839162906265326132)) = box12112_10_gram486_run0 := by decide +kernel

private theorem box12112_10_gram486_run : box12112_10_gram482_right.bind (run row12112Orientation.signs 27 0xb263b372b362b263b37240314210b263b372b3624391b263b37293629271907172857563b26372637063a19476839162906265326132) = box12112_10_gram486_run0 :=
  box12112_10_gram486_run0_eq

private def box12112_10_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram486_run0 0 0 2 3 (89073671873253) false).map Grid.toRows)
private def box12112_10_gram486_left : Option (Grid 12) := box12112_10_gram486_leftRows.map Grid.ofRows
private theorem box12112_10_gram486_left_eq : splitChild? row12112Orientation.signs box12112_10_gram486_run0 0 0 2 3 (89073671873253) false = box12112_10_gram486_left := by decide +kernel

private def box12112_10_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram486_run0 0 0 2 3 (89073671873253) true).map Grid.toRows)
private def box12112_10_gram486_right : Option (Grid 12) := box12112_10_gram486_rightRows.map Grid.ofRows
private theorem box12112_10_gram486_right_eq : splitChild? row12112Orientation.signs box12112_10_gram486_run0 0 0 2 3 (89073671873253) true = box12112_10_gram486_right := by decide +kernel

private def box12112_10_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram486_left.bind (run row12112Orientation.signs 27 0xb194b453b582b372b172b96292714351b98054ba72b37183b873b563b2638163b372b362b062906281526532b4325132603243212130))).map Grid.toRows)
private def box12112_10_gram487_run0 : Option (Grid 12) := box12112_10_gram487_run0Rows.map Grid.ofRows
private theorem box12112_10_gram487_run0_eq : (box12112_10_gram486_left.bind (run row12112Orientation.signs 27 0xb194b453b582b372b172b96292714351b98054ba72b37183b873b563b2638163b372b362b062906281526532b4325132603243212130)) = box12112_10_gram487_run0 := by decide +kernel

private theorem box12112_10_gram487_run : box12112_10_gram486_left.bind (run row12112Orientation.signs 27 0xb194b453b582b372b172b96292714351b98054ba72b37183b873b563b2638163b372b362b062906281526532b4325132603243212130) = box12112_10_gram487_run0 :=
  box12112_10_gram487_run0_eq

def box12112_10_gram487 : Tree 12 := .close 27 0xb194b453b582b372b172b96292714351b98054ba72b37183b873b563b2638163b372b362b062906281526532b4325132603243212130
private theorem box12112_10_gram487_checked : box12112_10_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram486_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram487_run (by decide +kernel)

private def box12112_10_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram486_right.bind (run row12112Orientation.signs 32 0x6142643242b1b461645143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4326132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130))).map Grid.toRows)
private def box12112_10_gram488_run0 : Option (Grid 12) := box12112_10_gram488_run0Rows.map Grid.ofRows
private theorem box12112_10_gram488_run0_eq : (box12112_10_gram486_right.bind (run row12112Orientation.signs 32 0x6142643242b1b461645143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4326132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130)) = box12112_10_gram488_run0 := by decide +kernel

private def box12112_10_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram488_run0.bind (run row12112Orientation.signs 12 0x6142643242b1b461645143514251b42142302130321054ba))).map Grid.toRows)
private def box12112_10_gram488_run32 : Option (Grid 12) := box12112_10_gram488_run32Rows.map Grid.ofRows
private theorem box12112_10_gram488_run32_eq : (box12112_10_gram488_run0.bind (run row12112Orientation.signs 12 0x6142643242b1b461645143514251b42142302130321054ba)) = box12112_10_gram488_run32 := by decide +kernel

private theorem box12112_10_gram488_run : box12112_10_gram486_right.bind (run row12112Orientation.signs 44 0x6142643242b1b461645143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4326132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130) = box12112_10_gram488_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x6142643242b1b461645143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4326132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130 box12112_10_gram488_run0_eq (box12112_10_gram488_run32_eq)

def box12112_10_gram488 : Tree 12 := .close 44 0x6142643242b1b461645143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4326132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130
private theorem box12112_10_gram488_checked : box12112_10_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram488_run (by decide +kernel)

def box12112_10_gram486 : Tree 12 := .split 27 0xb263b372b362b263b37240314210b263b372b3624391b263b37293629271907172857563b26372637063a19476839162906265326132 2 3 (89073671873253) box12112_10_gram487 box12112_10_gram488
private theorem box12112_10_gram486_checked : box12112_10_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram482_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram486_run box12112_10_gram486_left_eq box12112_10_gram486_right_eq box12112_10_gram487_checked box12112_10_gram488_checked

def box12112_10_gram482 : Tree 12 := .split 1 0x7285 3 6 (97624688250760) box12112_10_gram483 box12112_10_gram486
private theorem box12112_10_gram482_checked : box12112_10_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram482_run box12112_10_gram482_left_eq box12112_10_gram482_right_eq box12112_10_gram483_checked box12112_10_gram486_checked

def box12112_10_gram480 : Tree 12 := .split 3 0x9271b120b063 2 8 (-132740955737660) box12112_10_gram481 box12112_10_gram482
private theorem box12112_10_gram480_checked : box12112_10_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram470_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram480_run box12112_10_gram480_left_eq box12112_10_gram480_right_eq box12112_10_gram481_checked box12112_10_gram482_checked

def box12112_10_gram470 : Tree 12 := .split 7 0x9172752151325120506365326032 3 6 (85603011320107) box12112_10_gram471 box12112_10_gram480
private theorem box12112_10_gram470_checked : box12112_10_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram470_run box12112_10_gram470_left_eq box12112_10_gram470_right_eq box12112_10_gram471_checked box12112_10_gram480_checked

def box12112_10_gram452 : Tree 12 := .split 15 0x321072832130321021303210613021303210425365826032823172302130 3 6 (61559657458800) box12112_10_gram453 box12112_10_gram470
theorem box12112_10_gram452_checked : box12112_10_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram452_run box12112_10_gram452_left_eq box12112_10_gram452_right_eq box12112_10_gram453_checked box12112_10_gram470_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
