module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds

/-! # Gram checks for row 27924 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_7_gram19_run : box27924_7_gram18_left.bind (run row27924Orientation.signs 0 0x0) = box27924_7_gram18_left :=
  run_from_zero row27924Orientation.signs 0 box27924_7_gram18_left

private def box27924_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram18_left 0 0 1 7 (-90722410586782) false).map Grid.toRows)
private def box27924_7_gram19_left : Option (Grid 12) := box27924_7_gram19_leftRows.map Grid.ofRows
private theorem box27924_7_gram19_left_eq : splitChild? row27924Orientation.signs box27924_7_gram18_left 0 0 1 7 (-90722410586782) false = box27924_7_gram19_left := by decide +kernel

private def box27924_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram18_left 0 0 1 7 (-90722410586782) true).map Grid.toRows)
private def box27924_7_gram19_right : Option (Grid 12) := box27924_7_gram19_rightRows.map Grid.ofRows
private theorem box27924_7_gram19_right_eq : splitChild? row27924Orientation.signs box27924_7_gram18_left 0 0 1 7 (-90722410586782) true = box27924_7_gram19_right := by decide +kernel

private def box27924_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram19_left.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_7_gram20_run0 : Option (Grid 12) := box27924_7_gram20_run0Rows.map Grid.ofRows
private theorem box27924_7_gram20_run0_eq : (box27924_7_gram19_left.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_7_gram20_run0 := by decide +kernel

private theorem box27924_7_gram20_run : box27924_7_gram19_left.bind (run row27924Orientation.signs 2 0x43755471) = box27924_7_gram20_run0 :=
  box27924_7_gram20_run0_eq

private def box27924_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram20_run0 0 0 3 7 (40448106293966) false).map Grid.toRows)
private def box27924_7_gram20_left : Option (Grid 12) := box27924_7_gram20_leftRows.map Grid.ofRows
private theorem box27924_7_gram20_left_eq : splitChild? row27924Orientation.signs box27924_7_gram20_run0 0 0 3 7 (40448106293966) false = box27924_7_gram20_left := by decide +kernel

private def box27924_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram20_run0 0 0 3 7 (40448106293966) true).map Grid.toRows)
private def box27924_7_gram20_right : Option (Grid 12) := box27924_7_gram20_rightRows.map Grid.ofRows
private theorem box27924_7_gram20_right_eq : splitChild? row27924Orientation.signs box27924_7_gram20_run0 0 0 3 7 (40448106293966) true = box27924_7_gram20_right := by decide +kernel

private def box27924_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram20_left.bind (run row27924Orientation.signs 7 0x9230327091b79783b173b7537031))).map Grid.toRows)
private def box27924_7_gram21_run0 : Option (Grid 12) := box27924_7_gram21_run0Rows.map Grid.ofRows
private theorem box27924_7_gram21_run0_eq : (box27924_7_gram20_left.bind (run row27924Orientation.signs 7 0x9230327091b79783b173b7537031)) = box27924_7_gram21_run0 := by decide +kernel

private theorem box27924_7_gram21_run : box27924_7_gram20_left.bind (run row27924Orientation.signs 7 0x9230327091b79783b173b7537031) = box27924_7_gram21_run0 :=
  box27924_7_gram21_run0_eq

private def box27924_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram21_run0 0 0 1 7 (-102318378772449) false).map Grid.toRows)
private def box27924_7_gram21_left : Option (Grid 12) := box27924_7_gram21_leftRows.map Grid.ofRows
private theorem box27924_7_gram21_left_eq : splitChild? row27924Orientation.signs box27924_7_gram21_run0 0 0 1 7 (-102318378772449) false = box27924_7_gram21_left := by decide +kernel

private def box27924_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram21_run0 0 0 1 7 (-102318378772449) true).map Grid.toRows)
private def box27924_7_gram21_right : Option (Grid 12) := box27924_7_gram21_rightRows.map Grid.ofRows
private theorem box27924_7_gram21_right_eq : splitChild? row27924Orientation.signs box27924_7_gram21_run0 0 0 1 7 (-102318378772449) true = box27924_7_gram21_right := by decide +kernel

private def box27924_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram21_left.bind (run row27924Orientation.signs 21 0xa2b6ba43a352a2b6ba43a352a2b6ba43b451b475b175b2735273b753a54153413270a384547143717031))).map Grid.toRows)
private def box27924_7_gram22_run0 : Option (Grid 12) := box27924_7_gram22_run0Rows.map Grid.ofRows
private theorem box27924_7_gram22_run0_eq : (box27924_7_gram21_left.bind (run row27924Orientation.signs 21 0xa2b6ba43a352a2b6ba43a352a2b6ba43b451b475b175b2735273b753a54153413270a384547143717031)) = box27924_7_gram22_run0 := by decide +kernel

private theorem box27924_7_gram22_run : box27924_7_gram21_left.bind (run row27924Orientation.signs 21 0xa2b6ba43a352a2b6ba43a352a2b6ba43b451b475b175b2735273b753a54153413270a384547143717031) = box27924_7_gram22_run0 :=
  box27924_7_gram22_run0_eq

private def box27924_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram22_run0 0 0 3 7 (30797353883373) false).map Grid.toRows)
private def box27924_7_gram22_left : Option (Grid 12) := box27924_7_gram22_leftRows.map Grid.ofRows
private theorem box27924_7_gram22_left_eq : splitChild? row27924Orientation.signs box27924_7_gram22_run0 0 0 3 7 (30797353883373) false = box27924_7_gram22_left := by decide +kernel

private def box27924_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram22_run0 0 0 3 7 (30797353883373) true).map Grid.toRows)
private def box27924_7_gram22_right : Option (Grid 12) := box27924_7_gram22_rightRows.map Grid.ofRows
private theorem box27924_7_gram22_right_eq : splitChild? row27924Orientation.signs box27924_7_gram22_run0 0 0 3 7 (30797353883373) true = box27924_7_gram22_right := by decide +kernel

private def box27924_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram22_left.bind (run row27924Orientation.signs 13 0x521021a8a2b6ba84a184b8738473b273827381735073b7534371))).map Grid.toRows)
private def box27924_7_gram23_run0 : Option (Grid 12) := box27924_7_gram23_run0Rows.map Grid.ofRows
private theorem box27924_7_gram23_run0_eq : (box27924_7_gram22_left.bind (run row27924Orientation.signs 13 0x521021a8a2b6ba84a184b8738473b273827381735073b7534371)) = box27924_7_gram23_run0 := by decide +kernel

private theorem box27924_7_gram23_run : box27924_7_gram22_left.bind (run row27924Orientation.signs 13 0x521021a8a2b6ba84a184b8738473b273827381735073b7534371) = box27924_7_gram23_run0 :=
  box27924_7_gram23_run0_eq

def box27924_7_gram23 : Tree 12 := .close 13 0x521021a8a2b6ba84a184b8738473b273827381735073b7534371
private theorem box27924_7_gram23_checked : box27924_7_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram23_run (by decide +kernel)

private def box27924_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram22_right.bind (run row27924Orientation.signs 14 0x32b7b397b2a6ba84ba74a274a7939783b873b4534253a35243713270))).map Grid.toRows)
private def box27924_7_gram24_run0 : Option (Grid 12) := box27924_7_gram24_run0Rows.map Grid.ofRows
private theorem box27924_7_gram24_run0_eq : (box27924_7_gram22_right.bind (run row27924Orientation.signs 14 0x32b7b397b2a6ba84ba74a274a7939783b873b4534253a35243713270)) = box27924_7_gram24_run0 := by decide +kernel

private theorem box27924_7_gram24_run : box27924_7_gram22_right.bind (run row27924Orientation.signs 14 0x32b7b397b2a6ba84ba74a274a7939783b873b4534253a35243713270) = box27924_7_gram24_run0 :=
  box27924_7_gram24_run0_eq

def box27924_7_gram24 : Tree 12 := .close 14 0x32b7b397b2a6ba84ba74a274a7939783b873b4534253a35243713270
private theorem box27924_7_gram24_checked : box27924_7_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram24_run (by decide +kernel)

def box27924_7_gram22 : Tree 12 := .split 21 0xa2b6ba43a352a2b6ba43a352a2b6ba43b451b475b175b2735273b753a54153413270a384547143717031 3 7 (30797353883373) box27924_7_gram23 box27924_7_gram24
private theorem box27924_7_gram22_checked : box27924_7_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram22_run box27924_7_gram22_left_eq box27924_7_gram22_right_eq box27924_7_gram23_checked box27924_7_gram24_checked

private def box27924_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram21_right.bind (run row27924Orientation.signs 24 0x92a1a291921021a9a2b6ba84b873b273b451b4759273b1739173b753b3972173b7539781534132709173547143717031))).map Grid.toRows)
private def box27924_7_gram25_run0 : Option (Grid 12) := box27924_7_gram25_run0Rows.map Grid.ofRows
private theorem box27924_7_gram25_run0_eq : (box27924_7_gram21_right.bind (run row27924Orientation.signs 24 0x92a1a291921021a9a2b6ba84b873b273b451b4759273b1739173b753b3972173b7539781534132709173547143717031)) = box27924_7_gram25_run0 := by decide +kernel

private theorem box27924_7_gram25_run : box27924_7_gram21_right.bind (run row27924Orientation.signs 24 0x92a1a291921021a9a2b6ba84b873b273b451b4759273b1739173b753b3972173b7539781534132709173547143717031) = box27924_7_gram25_run0 :=
  box27924_7_gram25_run0_eq

def box27924_7_gram25 : Tree 12 := .close 24 0x92a1a291921021a9a2b6ba84b873b273b451b4759273b1739173b753b3972173b7539781534132709173547143717031
private theorem box27924_7_gram25_checked : box27924_7_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram25_run (by decide +kernel)

def box27924_7_gram21 : Tree 12 := .split 7 0x9230327091b79783b173b7537031 1 7 (-102318378772449) box27924_7_gram22 box27924_7_gram25
private theorem box27924_7_gram21_checked : box27924_7_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram21_run box27924_7_gram21_left_eq box27924_7_gram21_right_eq box27924_7_gram22_checked box27924_7_gram25_checked

private def box27924_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram20_right.bind (run row27924Orientation.signs 20 0x92b7b397b273b753b397b7533210b39791732173b753854153419175a18497838573817353714371))).map Grid.toRows)
private def box27924_7_gram26_run0 : Option (Grid 12) := box27924_7_gram26_run0Rows.map Grid.ofRows
private theorem box27924_7_gram26_run0_eq : (box27924_7_gram20_right.bind (run row27924Orientation.signs 20 0x92b7b397b273b753b397b7533210b39791732173b753854153419175a18497838573817353714371)) = box27924_7_gram26_run0 := by decide +kernel

private theorem box27924_7_gram26_run : box27924_7_gram20_right.bind (run row27924Orientation.signs 20 0x92b7b397b273b753b397b7533210b39791732173b753854153419175a18497838573817353714371) = box27924_7_gram26_run0 :=
  box27924_7_gram26_run0_eq

private def box27924_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram26_run0 0 0 1 7 (-102318378772449) false).map Grid.toRows)
private def box27924_7_gram26_left : Option (Grid 12) := box27924_7_gram26_leftRows.map Grid.ofRows
private theorem box27924_7_gram26_left_eq : splitChild? row27924Orientation.signs box27924_7_gram26_run0 0 0 1 7 (-102318378772449) false = box27924_7_gram26_left := by decide +kernel

private def box27924_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram26_run0 0 0 1 7 (-102318378772449) true).map Grid.toRows)
private def box27924_7_gram26_right : Option (Grid 12) := box27924_7_gram26_rightRows.map Grid.ofRows
private theorem box27924_7_gram26_right_eq : splitChild? row27924Orientation.signs box27924_7_gram26_run0 0 0 1 7 (-102318378772449) true = box27924_7_gram26_right := by decide +kernel

private def box27924_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram26_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a174b873b2739273ba53b753b453ba43a791a28184715341327021303210b397b475a584a184a574917381732173b753a79184715471437132717031))).map Grid.toRows)
private def box27924_7_gram27_run0 : Option (Grid 12) := box27924_7_gram27_run0Rows.map Grid.ofRows
private theorem box27924_7_gram27_run0_eq : (box27924_7_gram26_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a174b873b2739273ba53b753b453ba43a791a28184715341327021303210b397b475a584a184a574917381732173b753a79184715471437132717031)) = box27924_7_gram27_run0 := by decide +kernel

private def box27924_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram27_run0.bind (run row27924Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box27924_7_gram27_run32 : Option (Grid 12) := box27924_7_gram27_run32Rows.map Grid.ofRows
private theorem box27924_7_gram27_run32_eq : (box27924_7_gram27_run0.bind (run row27924Orientation.signs 1 0x21a9)) = box27924_7_gram27_run32 := by decide +kernel

private theorem box27924_7_gram27_run : box27924_7_gram26_left.bind (run row27924Orientation.signs 33 0x21a9a2b6ba84a174b873b2739273ba53b753b453ba43a791a28184715341327021303210b397b475a584a184a574917381732173b753a79184715471437132717031) = box27924_7_gram27_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x21a9a2b6ba84a174b873b2739273ba53b753b453ba43a791a28184715341327021303210b397b475a584a184a574917381732173b753a79184715471437132717031 box27924_7_gram27_run0_eq (box27924_7_gram27_run32_eq)

def box27924_7_gram27 : Tree 12 := .close 33 0x21a9a2b6ba84a174b873b2739273ba53b753b453ba43a791a28184715341327021303210b397b475a584a184a574917381732173b753a79184715471437132717031
private theorem box27924_7_gram27_checked : box27924_7_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram27_run (by decide +kernel)

private def box27924_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram26_right.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a174b873b27382732173b753b453ba43a7918471b45153413270b475a184b173917381738471547143717031))).map Grid.toRows)
private def box27924_7_gram28_run0 : Option (Grid 12) := box27924_7_gram28_run0Rows.map Grid.ofRows
private theorem box27924_7_gram28_run0_eq : (box27924_7_gram26_right.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a174b873b27382732173b753b453ba43a7918471b45153413270b475a184b173917381738471547143717031)) = box27924_7_gram28_run0 := by decide +kernel

private theorem box27924_7_gram28_run : box27924_7_gram26_right.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a174b873b27382732173b753b453ba43a7918471b45153413270b475a184b173917381738471547143717031) = box27924_7_gram28_run0 :=
  box27924_7_gram28_run0_eq

def box27924_7_gram28 : Tree 12 := .close 25 0x21a8a2b6ba84a174b873b27382732173b753b453ba43a7918471b45153413270b475a184b173917381738471547143717031
private theorem box27924_7_gram28_checked : box27924_7_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram28_run (by decide +kernel)

def box27924_7_gram26 : Tree 12 := .split 20 0x92b7b397b273b753b397b7533210b39791732173b753854153419175a18497838573817353714371 1 7 (-102318378772449) box27924_7_gram27 box27924_7_gram28
private theorem box27924_7_gram26_checked : box27924_7_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram26_run box27924_7_gram26_left_eq box27924_7_gram26_right_eq box27924_7_gram27_checked box27924_7_gram28_checked

def box27924_7_gram20 : Tree 12 := .split 2 0x43755471 3 7 (40448106293966) box27924_7_gram21 box27924_7_gram26
private theorem box27924_7_gram20_checked : box27924_7_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram20_run box27924_7_gram20_left_eq box27924_7_gram20_right_eq box27924_7_gram21_checked box27924_7_gram26_checked

private def box27924_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram19_right.bind (run row27924Orientation.signs 10 0x91b3b173b7535341a04140314371437554717031))).map Grid.toRows)
private def box27924_7_gram29_run0 : Option (Grid 12) := box27924_7_gram29_run0Rows.map Grid.ofRows
private theorem box27924_7_gram29_run0_eq : (box27924_7_gram19_right.bind (run row27924Orientation.signs 10 0x91b3b173b7535341a04140314371437554717031)) = box27924_7_gram29_run0 := by decide +kernel

private theorem box27924_7_gram29_run : box27924_7_gram19_right.bind (run row27924Orientation.signs 10 0x91b3b173b7535341a04140314371437554717031) = box27924_7_gram29_run0 :=
  box27924_7_gram29_run0_eq

private def box27924_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram29_run0 0 0 3 7 (40448106293966) false).map Grid.toRows)
private def box27924_7_gram29_left : Option (Grid 12) := box27924_7_gram29_leftRows.map Grid.ofRows
private theorem box27924_7_gram29_left_eq : splitChild? row27924Orientation.signs box27924_7_gram29_run0 0 0 3 7 (40448106293966) false = box27924_7_gram29_left := by decide +kernel

private def box27924_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram29_run0 0 0 3 7 (40448106293966) true).map Grid.toRows)
private def box27924_7_gram29_right : Option (Grid 12) := box27924_7_gram29_rightRows.map Grid.ofRows
private theorem box27924_7_gram29_right_eq : splitChild? row27924Orientation.signs box27924_7_gram29_run0 0 0 3 7 (40448106293966) true = box27924_7_gram29_right := by decide +kernel

private def box27924_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram29_left.bind (run row27924Orientation.signs 26 0xb397b753b397b753b397b753b397b753b397a7939173b7539781b3979173b7539781917340313270923097838173437170313270))).map Grid.toRows)
private def box27924_7_gram30_run0 : Option (Grid 12) := box27924_7_gram30_run0Rows.map Grid.ofRows
private theorem box27924_7_gram30_run0_eq : (box27924_7_gram29_left.bind (run row27924Orientation.signs 26 0xb397b753b397b753b397b753b397b753b397a7939173b7539781b3979173b7539781917340313270923097838173437170313270)) = box27924_7_gram30_run0 := by decide +kernel

private theorem box27924_7_gram30_run : box27924_7_gram29_left.bind (run row27924Orientation.signs 26 0xb397b753b397b753b397b753b397b753b397a7939173b7539781b3979173b7539781917340313270923097838173437170313270) = box27924_7_gram30_run0 :=
  box27924_7_gram30_run0_eq

private def box27924_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram30_run0 0 0 1 7 (-79126442401115) false).map Grid.toRows)
private def box27924_7_gram30_left : Option (Grid 12) := box27924_7_gram30_leftRows.map Grid.ofRows
private theorem box27924_7_gram30_left_eq : splitChild? row27924Orientation.signs box27924_7_gram30_run0 0 0 1 7 (-79126442401115) false = box27924_7_gram30_left := by decide +kernel

private def box27924_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram30_run0 0 0 1 7 (-79126442401115) true).map Grid.toRows)
private def box27924_7_gram30_right : Option (Grid 12) := box27924_7_gram30_rightRows.map Grid.ofRows
private theorem box27924_7_gram30_right_eq : splitChild? row27924Orientation.signs box27924_7_gram30_run0 0 0 1 7 (-79126442401115) true = box27924_7_gram30_right := by decide +kernel

private def box27924_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram30_left.bind (run row27924Orientation.signs 32 0xa092a072907292a1a291a091921021a9a2b6ba84a184b873b273927391732173b753a2918471b451534121903270b897b397b475b175a0849273b17381738073b75397815471537143717031))).map Grid.toRows)
private def box27924_7_gram31_run0 : Option (Grid 12) := box27924_7_gram31_run0Rows.map Grid.ofRows
private theorem box27924_7_gram31_run0_eq : (box27924_7_gram30_left.bind (run row27924Orientation.signs 32 0xa092a072907292a1a291a091921021a9a2b6ba84a184b873b273927391732173b753a2918471b451534121903270b897b397b475b175a0849273b17381738073b75397815471537143717031)) = box27924_7_gram31_run0 := by decide +kernel

private def box27924_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram31_run0.bind (run row27924Orientation.signs 6 0xa092a072907292a1a291a091))).map Grid.toRows)
private def box27924_7_gram31_run32 : Option (Grid 12) := box27924_7_gram31_run32Rows.map Grid.ofRows
private theorem box27924_7_gram31_run32_eq : (box27924_7_gram31_run0.bind (run row27924Orientation.signs 6 0xa092a072907292a1a291a091)) = box27924_7_gram31_run32 := by decide +kernel

private theorem box27924_7_gram31_run : box27924_7_gram30_left.bind (run row27924Orientation.signs 38 0xa092a072907292a1a291a091921021a9a2b6ba84a184b873b273927391732173b753a2918471b451534121903270b897b397b475b175a0849273b17381738073b75397815471537143717031) = box27924_7_gram31_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0xa092a072907292a1a291a091921021a9a2b6ba84a184b873b273927391732173b753a2918471b451534121903270b897b397b475b175a0849273b17381738073b75397815471537143717031 box27924_7_gram31_run0_eq (box27924_7_gram31_run32_eq)

def box27924_7_gram31 : Tree 12 := .close 38 0xa092a072907292a1a291a091921021a9a2b6ba84a184b873b273927391732173b753a2918471b451534121903270b897b397b475b175a0849273b17381738073b75397815471537143717031
private theorem box27924_7_gram31_checked : box27924_7_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram31_run (by decide +kernel)

private def box27924_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram30_right.bind (run row27924Orientation.signs 32 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b273927352739173b753a253a352a791a0919781847153415041403121903270b897b397b475a184a574908392735273917381738073b753a79197815471537143717031))).map Grid.toRows)
private def box27924_7_gram32_run0 : Option (Grid 12) := box27924_7_gram32_run0Rows.map Grid.ofRows
private theorem box27924_7_gram32_run0_eq : (box27924_7_gram30_right.bind (run row27924Orientation.signs 32 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b273927352739173b753a253a352a791a0919781847153415041403121903270b897b397b475a184a574908392735273917381738073b753a79197815471537143717031)) = box27924_7_gram32_run0 := by decide +kernel

private def box27924_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram32_run0.bind (run row27924Orientation.signs 20 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b2739273))).map Grid.toRows)
private def box27924_7_gram32_run32 : Option (Grid 12) := box27924_7_gram32_run32Rows.map Grid.ofRows
private theorem box27924_7_gram32_run32_eq : (box27924_7_gram32_run0.bind (run row27924Orientation.signs 20 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b2739273)) = box27924_7_gram32_run32 := by decide +kernel

private theorem box27924_7_gram32_run : box27924_7_gram30_right.bind (run row27924Orientation.signs 52 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b273927352739173b753a253a352a791a0919781847153415041403121903270b897b397b475a184a574908392735273917381738073b753a79197815471537143717031) = box27924_7_gram32_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b273927352739173b753a253a352a791a0919781847153415041403121903270b897b397b475a184a574908392735273917381738073b753a79197815471537143717031 box27924_7_gram32_run0_eq (box27924_7_gram32_run32_eq)

def box27924_7_gram32 : Tree 12 := .close 52 0xa072a752a732a532a291a0912130a5209210321021a9a2b6ba84a084a574a174a793b873b273927352739173b753a253a352a791a0919781847153415041403121903270b897b397b475a184a574908392735273917381738073b753a79197815471537143717031
private theorem box27924_7_gram32_checked : box27924_7_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram32_run (by decide +kernel)

def box27924_7_gram30 : Tree 12 := .split 26 0xb397b753b397b753b397b753b397b753b397a7939173b7539781b3979173b7539781917340313270923097838173437170313270 1 7 (-79126442401115) box27924_7_gram31 box27924_7_gram32
private theorem box27924_7_gram30_checked : box27924_7_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram30_run box27924_7_gram30_left_eq box27924_7_gram30_right_eq box27924_7_gram31_checked box27924_7_gram32_checked

private def box27924_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram29_right.bind (run row27924Orientation.signs 30 0xb397a174b753a791b397a174b753a791b397a174b753a791a174a791a174a79182739173534132702150b8979287a184978382738173437170313270))).map Grid.toRows)
private def box27924_7_gram33_run0 : Option (Grid 12) := box27924_7_gram33_run0Rows.map Grid.ofRows
private theorem box27924_7_gram33_run0_eq : (box27924_7_gram29_right.bind (run row27924Orientation.signs 30 0xb397a174b753a791b397a174b753a791b397a174b753a791a174a791a174a79182739173534132702150b8979287a184978382738173437170313270)) = box27924_7_gram33_run0 := by decide +kernel

private theorem box27924_7_gram33_run : box27924_7_gram29_right.bind (run row27924Orientation.signs 30 0xb397a174b753a791b397a174b753a791b397a174b753a791a174a791a174a79182739173534132702150b8979287a184978382738173437170313270) = box27924_7_gram33_run0 :=
  box27924_7_gram33_run0_eq

private def box27924_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram33_run0 0 0 1 7 (-79126442401115) false).map Grid.toRows)
private def box27924_7_gram33_left : Option (Grid 12) := box27924_7_gram33_leftRows.map Grid.ofRows
private theorem box27924_7_gram33_left_eq : splitChild? row27924Orientation.signs box27924_7_gram33_run0 0 0 1 7 (-79126442401115) false = box27924_7_gram33_left := by decide +kernel

private def box27924_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram33_run0 0 0 1 7 (-79126442401115) true).map Grid.toRows)
private def box27924_7_gram33_right : Option (Grid 12) := box27924_7_gram33_rightRows.map Grid.ofRows
private theorem box27924_7_gram33_right_eq : splitChild? row27924Orientation.signs box27924_7_gram33_run0 0 0 1 7 (-79126442401115) true = box27924_7_gram33_right := by decide +kernel

private def box27924_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram33_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a184a174b873b27392732173ba53b753a791a2818471b45153413270b397b197b475b175a574a174917381732173b753a79154715371437182717031))).map Grid.toRows)
private def box27924_7_gram34_run0 : Option (Grid 12) := box27924_7_gram34_run0Rows.map Grid.ofRows
private theorem box27924_7_gram34_run0_eq : (box27924_7_gram33_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a184a174b873b27392732173ba53b753a791a2818471b45153413270b397b197b475b175a574a174917381732173b753a79154715371437182717031)) = box27924_7_gram34_run0 := by decide +kernel

private def box27924_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram34_run0.bind (run row27924Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box27924_7_gram34_run32 : Option (Grid 12) := box27924_7_gram34_run32Rows.map Grid.ofRows
private theorem box27924_7_gram34_run32_eq : (box27924_7_gram34_run0.bind (run row27924Orientation.signs 1 0x21a9)) = box27924_7_gram34_run32 := by decide +kernel

private theorem box27924_7_gram34_run : box27924_7_gram33_left.bind (run row27924Orientation.signs 33 0x21a9a2b6ba84a184a174b873b27392732173ba53b753a791a2818471b45153413270b397b197b475b175a574a174917381732173b753a79154715371437182717031) = box27924_7_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x21a9a2b6ba84a184a174b873b27392732173ba53b753a791a2818471b45153413270b397b197b475b175a574a174917381732173b753a79154715371437182717031 box27924_7_gram34_run0_eq (box27924_7_gram34_run32_eq)

def box27924_7_gram34 : Tree 12 := .close 33 0x21a9a2b6ba84a184a174b873b27392732173ba53b753a791a2818471b45153413270b397b197b475b175a574a174917381732173b753a79154715371437182717031
private theorem box27924_7_gram34_checked : box27924_7_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram34_run (by decide +kernel)

private def box27924_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram33_right.bind (run row27924Orientation.signs 28 0x73212130321021a9a2b6a174b27392732173ba53b753a253a352a791a28153413270b397a574a17452739173b753a7915471537143717031))).map Grid.toRows)
private def box27924_7_gram35_run0 : Option (Grid 12) := box27924_7_gram35_run0Rows.map Grid.ofRows
private theorem box27924_7_gram35_run0_eq : (box27924_7_gram33_right.bind (run row27924Orientation.signs 28 0x73212130321021a9a2b6a174b27392732173ba53b753a253a352a791a28153413270b397a574a17452739173b753a7915471537143717031)) = box27924_7_gram35_run0 := by decide +kernel

private theorem box27924_7_gram35_run : box27924_7_gram33_right.bind (run row27924Orientation.signs 28 0x73212130321021a9a2b6a174b27392732173ba53b753a253a352a791a28153413270b397a574a17452739173b753a7915471537143717031) = box27924_7_gram35_run0 :=
  box27924_7_gram35_run0_eq

def box27924_7_gram35 : Tree 12 := .close 28 0x73212130321021a9a2b6a174b27392732173ba53b753a253a352a791a28153413270b397a574a17452739173b753a7915471537143717031
private theorem box27924_7_gram35_checked : box27924_7_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram35_run (by decide +kernel)

def box27924_7_gram33 : Tree 12 := .split 30 0xb397a174b753a791b397a174b753a791b397a174b753a791a174a791a174a79182739173534132702150b8979287a184978382738173437170313270 1 7 (-79126442401115) box27924_7_gram34 box27924_7_gram35
private theorem box27924_7_gram33_checked : box27924_7_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram33_run box27924_7_gram33_left_eq box27924_7_gram33_right_eq box27924_7_gram34_checked box27924_7_gram35_checked

def box27924_7_gram29 : Tree 12 := .split 10 0x91b3b173b7535341a04140314371437554717031 3 7 (40448106293966) box27924_7_gram30 box27924_7_gram33
private theorem box27924_7_gram29_checked : box27924_7_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram29_run box27924_7_gram29_left_eq box27924_7_gram29_right_eq box27924_7_gram30_checked box27924_7_gram33_checked

def box27924_7_gram19 : Tree 12 := .split 0 0x0 1 7 (-90722410586782) box27924_7_gram20 box27924_7_gram29
theorem box27924_7_gram19_checked : box27924_7_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram19_run box27924_7_gram19_left_eq box27924_7_gram19_right_eq box27924_7_gram20_checked box27924_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
