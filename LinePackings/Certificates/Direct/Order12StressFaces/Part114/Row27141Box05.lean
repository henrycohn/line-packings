module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27141_5_start : Option (Grid 12) := box27141_5_startRows.map Grid.ofRows
private theorem box27141_5_start_eq : (some (angleStart row27141Pattern row27141Cuts (205635062673177, 206004498580110))) = box27141_5_start := by decide +kernel

private def box27141_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_start.bind (run row27141Orientation.signs 13 0x21303210213032102130321042a654a3a04376a298b1b0419041))).map Grid.toRows)
private def box27141_5_gram0_run0 : Option (Grid 12) := box27141_5_gram0_run0Rows.map Grid.ofRows
private theorem box27141_5_gram0_run0_eq : (box27141_5_start.bind (run row27141Orientation.signs 13 0x21303210213032102130321042a654a3a04376a298b1b0419041)) = box27141_5_gram0_run0 := by decide +kernel

private theorem box27141_5_gram0_run : box27141_5_start.bind (run row27141Orientation.signs 13 0x21303210213032102130321042a654a3a04376a298b1b0419041) = box27141_5_gram0_run0 :=
  box27141_5_gram0_run0_eq

private def box27141_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram0_run0 0 0 1 6 (114756288986714) false).map Grid.toRows)
private def box27141_5_gram0_left : Option (Grid 12) := box27141_5_gram0_leftRows.map Grid.ofRows
private theorem box27141_5_gram0_left_eq : splitChild? row27141Orientation.signs box27141_5_gram0_run0 0 0 1 6 (114756288986714) false = box27141_5_gram0_left := by decide +kernel

private def box27141_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram0_run0 0 0 1 6 (114756288986714) true).map Grid.toRows)
private def box27141_5_gram0_right : Option (Grid 12) := box27141_5_gram0_rightRows.map Grid.ofRows
private theorem box27141_5_gram0_right_eq : splitChild? row27141Orientation.signs box27141_5_gram0_run0 0 0 1 6 (114756288986714) true = box27141_5_gram0_right := by decide +kernel

private def box27141_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram0_left.bind (run row27141Orientation.signs 1 0xa165))).map Grid.toRows)
private def box27141_5_gram1_run0 : Option (Grid 12) := box27141_5_gram1_run0Rows.map Grid.ofRows
private theorem box27141_5_gram1_run0_eq : (box27141_5_gram0_left.bind (run row27141Orientation.signs 1 0xa165)) = box27141_5_gram1_run0 := by decide +kernel

private theorem box27141_5_gram1_run : box27141_5_gram0_left.bind (run row27141Orientation.signs 1 0xa165) = box27141_5_gram1_run0 :=
  box27141_5_gram1_run0_eq

private def box27141_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram1_run0 0 0 4 6 (-78129442494635) false).map Grid.toRows)
private def box27141_5_gram1_left : Option (Grid 12) := box27141_5_gram1_leftRows.map Grid.ofRows
private theorem box27141_5_gram1_left_eq : splitChild? row27141Orientation.signs box27141_5_gram1_run0 0 0 4 6 (-78129442494635) false = box27141_5_gram1_left := by decide +kernel

private def box27141_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram1_run0 0 0 4 6 (-78129442494635) true).map Grid.toRows)
private def box27141_5_gram1_right : Option (Grid 12) := box27141_5_gram1_rightRows.map Grid.ofRows
private theorem box27141_5_gram1_right_eq : splitChild? row27141Orientation.signs box27141_5_gram1_run0 0 0 4 6 (-78129442494635) true = box27141_5_gram1_right := by decide +kernel

private def box27141_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram1_left.bind (run row27141Orientation.signs 7 0x64a9865393a463a4a694a964b654))).map Grid.toRows)
private def box27141_5_gram2_run0 : Option (Grid 12) := box27141_5_gram2_run0Rows.map Grid.ofRows
private theorem box27141_5_gram2_run0_eq : (box27141_5_gram1_left.bind (run row27141Orientation.signs 7 0x64a9865393a463a4a694a964b654)) = box27141_5_gram2_run0 := by decide +kernel

private theorem box27141_5_gram2_run : box27141_5_gram1_left.bind (run row27141Orientation.signs 7 0x64a9865393a463a4a694a964b654) = box27141_5_gram2_run0 :=
  box27141_5_gram2_run0_eq

private def box27141_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram2_run0 0 0 1 6 (69132184190016) false).map Grid.toRows)
private def box27141_5_gram2_left : Option (Grid 12) := box27141_5_gram2_leftRows.map Grid.ofRows
private theorem box27141_5_gram2_left_eq : splitChild? row27141Orientation.signs box27141_5_gram2_run0 0 0 1 6 (69132184190016) false = box27141_5_gram2_left := by decide +kernel

private def box27141_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram2_run0 0 0 1 6 (69132184190016) true).map Grid.toRows)
private def box27141_5_gram2_right : Option (Grid 12) := box27141_5_gram2_rightRows.map Grid.ofRows
private theorem box27141_5_gram2_right_eq : splitChild? row27141Orientation.signs box27141_5_gram2_run0 0 0 1 6 (69132184190016) true = box27141_5_gram2_right := by decide +kernel

private def box27141_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_5_gram3_run0 : Option (Grid 12) := box27141_5_gram3_run0Rows.map Grid.ofRows
private theorem box27141_5_gram3_run0_eq : (box27141_5_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_5_gram3_run0 := by decide +kernel

private theorem box27141_5_gram3_run : box27141_5_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_5_gram3_run0 :=
  box27141_5_gram3_run0_eq

def box27141_5_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_5_gram3_checked : box27141_5_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram3_run (by decide +kernel)

private def box27141_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram2_right.bind (run row27141Orientation.signs 7 0xa28782618691a86186b186b9b691))).map Grid.toRows)
private def box27141_5_gram4_run0 : Option (Grid 12) := box27141_5_gram4_run0Rows.map Grid.ofRows
private theorem box27141_5_gram4_run0_eq : (box27141_5_gram2_right.bind (run row27141Orientation.signs 7 0xa28782618691a86186b186b9b691)) = box27141_5_gram4_run0 := by decide +kernel

private theorem box27141_5_gram4_run : box27141_5_gram2_right.bind (run row27141Orientation.signs 7 0xa28782618691a86186b186b9b691) = box27141_5_gram4_run0 :=
  box27141_5_gram4_run0_eq

private def box27141_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram4_run0 0 0 4 6 (-106081523232361) false).map Grid.toRows)
private def box27141_5_gram4_left : Option (Grid 12) := box27141_5_gram4_leftRows.map Grid.ofRows
private theorem box27141_5_gram4_left_eq : splitChild? row27141Orientation.signs box27141_5_gram4_run0 0 0 4 6 (-106081523232361) false = box27141_5_gram4_left := by decide +kernel

private def box27141_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram4_run0 0 0 4 6 (-106081523232361) true).map Grid.toRows)
private def box27141_5_gram4_right : Option (Grid 12) := box27141_5_gram4_rightRows.map Grid.ofRows
private theorem box27141_5_gram4_right_eq : splitChild? row27141Orientation.signs box27141_5_gram4_run0 0 0 4 6 (-106081523232361) true = box27141_5_gram4_right := by decide +kernel

private def box27141_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram4_left.bind (run row27141Orientation.signs 5 0x312032a621a6a6946394))).map Grid.toRows)
private def box27141_5_gram5_run0 : Option (Grid 12) := box27141_5_gram5_run0Rows.map Grid.ofRows
private theorem box27141_5_gram5_run0_eq : (box27141_5_gram4_left.bind (run row27141Orientation.signs 5 0x312032a621a6a6946394)) = box27141_5_gram5_run0 := by decide +kernel

private theorem box27141_5_gram5_run : box27141_5_gram4_left.bind (run row27141Orientation.signs 5 0x312032a621a6a6946394) = box27141_5_gram5_run0 :=
  box27141_5_gram5_run0_eq

def box27141_5_gram5 : Tree 12 := .close 5 0x312032a621a6a6946394
private theorem box27141_5_gram5_checked : box27141_5_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram5_run (by decide +kernel)

private def box27141_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram4_right.bind (run row27141Orientation.signs 14 0x6094906460a2a062a287609490a2a89192a092a6a19690a4a094a964))).map Grid.toRows)
private def box27141_5_gram6_run0 : Option (Grid 12) := box27141_5_gram6_run0Rows.map Grid.ofRows
private theorem box27141_5_gram6_run0_eq : (box27141_5_gram4_right.bind (run row27141Orientation.signs 14 0x6094906460a2a062a287609490a2a89192a092a6a19690a4a094a964)) = box27141_5_gram6_run0 := by decide +kernel

private theorem box27141_5_gram6_run : box27141_5_gram4_right.bind (run row27141Orientation.signs 14 0x6094906460a2a062a287609490a2a89192a092a6a19690a4a094a964) = box27141_5_gram6_run0 :=
  box27141_5_gram6_run0_eq

def box27141_5_gram6 : Tree 12 := .close 14 0x6094906460a2a062a287609490a2a89192a092a6a19690a4a094a964
private theorem box27141_5_gram6_checked : box27141_5_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram6_run (by decide +kernel)

def box27141_5_gram4 : Tree 12 := .split 7 0xa28782618691a86186b186b9b691 4 6 (-106081523232361) box27141_5_gram5 box27141_5_gram6
private theorem box27141_5_gram4_checked : box27141_5_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram4_run box27141_5_gram4_left_eq box27141_5_gram4_right_eq box27141_5_gram5_checked box27141_5_gram6_checked

def box27141_5_gram2 : Tree 12 := .split 7 0x64a9865393a463a4a694a964b654 1 6 (69132184190016) box27141_5_gram3 box27141_5_gram4
private theorem box27141_5_gram2_checked : box27141_5_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram2_run box27141_5_gram2_left_eq box27141_5_gram2_right_eq box27141_5_gram3_checked box27141_5_gram4_checked

private theorem box27141_5_gram7_run : box27141_5_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_5_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_5_gram1_right

private def box27141_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram1_right 0 0 1 6 (69132184190016) false).map Grid.toRows)
private def box27141_5_gram7_left : Option (Grid 12) := box27141_5_gram7_leftRows.map Grid.ofRows
private theorem box27141_5_gram7_left_eq : splitChild? row27141Orientation.signs box27141_5_gram1_right 0 0 1 6 (69132184190016) false = box27141_5_gram7_left := by decide +kernel

private def box27141_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram1_right 0 0 1 6 (69132184190016) true).map Grid.toRows)
private def box27141_5_gram7_right : Option (Grid 12) := box27141_5_gram7_rightRows.map Grid.ofRows
private theorem box27141_5_gram7_right_eq : splitChild? row27141Orientation.signs box27141_5_gram1_right 0 0 1 6 (69132184190016) true = box27141_5_gram7_right := by decide +kernel

private def box27141_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram7_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61))).map Grid.toRows)
private def box27141_5_gram8_run0 : Option (Grid 12) := box27141_5_gram8_run0Rows.map Grid.ofRows
private theorem box27141_5_gram8_run0_eq : (box27141_5_gram7_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61)) = box27141_5_gram8_run0 := by decide +kernel

private theorem box27141_5_gram8_run : box27141_5_gram7_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61) = box27141_5_gram8_run0 :=
  box27141_5_gram8_run0_eq

def box27141_5_gram8 : Tree 12 := .close 6 0xb1a5b165a165a164b691ba61
private theorem box27141_5_gram8_checked : box27141_5_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram8_run (by decide +kernel)

private def box27141_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram7_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_5_gram9_run0 : Option (Grid 12) := box27141_5_gram9_run0Rows.map Grid.ofRows
private theorem box27141_5_gram9_run0_eq : (box27141_5_gram7_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_5_gram9_run0 := by decide +kernel

private theorem box27141_5_gram9_run : box27141_5_gram7_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_5_gram9_run0 :=
  box27141_5_gram9_run0_eq

private def box27141_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram9_run0 0 0 4 6 (-48556498366161) false).map Grid.toRows)
private def box27141_5_gram9_left : Option (Grid 12) := box27141_5_gram9_leftRows.map Grid.ofRows
private theorem box27141_5_gram9_left_eq : splitChild? row27141Orientation.signs box27141_5_gram9_run0 0 0 4 6 (-48556498366161) false = box27141_5_gram9_left := by decide +kernel

private def box27141_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram9_run0 0 0 4 6 (-48556498366161) true).map Grid.toRows)
private def box27141_5_gram9_right : Option (Grid 12) := box27141_5_gram9_rightRows.map Grid.ofRows
private theorem box27141_5_gram9_right_eq : splitChild? row27141Orientation.signs box27141_5_gram9_run0 0 0 4 6 (-48556498366161) true = box27141_5_gram9_right := by decide +kernel

private def box27141_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram9_left.bind (run row27141Orientation.signs 6 0x6394a19693a463a4a194a964))).map Grid.toRows)
private def box27141_5_gram10_run0 : Option (Grid 12) := box27141_5_gram10_run0Rows.map Grid.ofRows
private theorem box27141_5_gram10_run0_eq : (box27141_5_gram9_left.bind (run row27141Orientation.signs 6 0x6394a19693a463a4a194a964)) = box27141_5_gram10_run0 := by decide +kernel

private theorem box27141_5_gram10_run : box27141_5_gram9_left.bind (run row27141Orientation.signs 6 0x6394a19693a463a4a194a964) = box27141_5_gram10_run0 :=
  box27141_5_gram10_run0_eq

private def box27141_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram10_run0 0 0 1 6 (91944236588365) false).map Grid.toRows)
private def box27141_5_gram10_left : Option (Grid 12) := box27141_5_gram10_leftRows.map Grid.ofRows
private theorem box27141_5_gram10_left_eq : splitChild? row27141Orientation.signs box27141_5_gram10_run0 0 0 1 6 (91944236588365) false = box27141_5_gram10_left := by decide +kernel

private def box27141_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram10_run0 0 0 1 6 (91944236588365) true).map Grid.toRows)
private def box27141_5_gram10_right : Option (Grid 12) := box27141_5_gram10_rightRows.map Grid.ofRows
private theorem box27141_5_gram10_right_eq : splitChild? row27141Orientation.signs box27141_5_gram10_run0 0 0 1 6 (91944236588365) true = box27141_5_gram10_right := by decide +kernel

private def box27141_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram10_left.bind (run row27141Orientation.signs 1 0x6341))).map Grid.toRows)
private def box27141_5_gram11_run0 : Option (Grid 12) := box27141_5_gram11_run0Rows.map Grid.ofRows
private theorem box27141_5_gram11_run0_eq : (box27141_5_gram10_left.bind (run row27141Orientation.signs 1 0x6341)) = box27141_5_gram11_run0 := by decide +kernel

private theorem box27141_5_gram11_run : box27141_5_gram10_left.bind (run row27141Orientation.signs 1 0x6341) = box27141_5_gram11_run0 :=
  box27141_5_gram11_run0_eq

def box27141_5_gram11 : Tree 12 := .close 1 0x6341
private theorem box27141_5_gram11_checked : box27141_5_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram11_run (by decide +kernel)

private def box27141_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram10_right.bind (run row27141Orientation.signs 30 0xa062a287a8618261213086728691325076a298b1526121303250b1a5a26386b1ba61a0415041631086b9a196b1a5a164b691ba615461526150616031))).map Grid.toRows)
private def box27141_5_gram12_run0 : Option (Grid 12) := box27141_5_gram12_run0Rows.map Grid.ofRows
private theorem box27141_5_gram12_run0_eq : (box27141_5_gram10_right.bind (run row27141Orientation.signs 30 0xa062a287a8618261213086728691325076a298b1526121303250b1a5a26386b1ba61a0415041631086b9a196b1a5a164b691ba615461526150616031)) = box27141_5_gram12_run0 := by decide +kernel

private theorem box27141_5_gram12_run : box27141_5_gram10_right.bind (run row27141Orientation.signs 30 0xa062a287a8618261213086728691325076a298b1526121303250b1a5a26386b1ba61a0415041631086b9a196b1a5a164b691ba615461526150616031) = box27141_5_gram12_run0 :=
  box27141_5_gram12_run0_eq

def box27141_5_gram12 : Tree 12 := .close 30 0xa062a287a8618261213086728691325076a298b1526121303250b1a5a26386b1ba61a0415041631086b9a196b1a5a164b691ba615461526150616031
private theorem box27141_5_gram12_checked : box27141_5_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram12_run (by decide +kernel)

def box27141_5_gram10 : Tree 12 := .split 6 0x6394a19693a463a4a194a964 1 6 (91944236588365) box27141_5_gram11 box27141_5_gram12
private theorem box27141_5_gram10_checked : box27141_5_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram10_run box27141_5_gram10_left_eq box27141_5_gram10_right_eq box27141_5_gram11_checked box27141_5_gram12_checked

private def box27141_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram9_right.bind (run row27141Orientation.signs 10 0xb1a4b164a164a6b1b6a1b4a1ba61ba41a164b461))).map Grid.toRows)
private def box27141_5_gram13_run0 : Option (Grid 12) := box27141_5_gram13_run0Rows.map Grid.ofRows
private theorem box27141_5_gram13_run0_eq : (box27141_5_gram9_right.bind (run row27141Orientation.signs 10 0xb1a4b164a164a6b1b6a1b4a1ba61ba41a164b461)) = box27141_5_gram13_run0 := by decide +kernel

private theorem box27141_5_gram13_run : box27141_5_gram9_right.bind (run row27141Orientation.signs 10 0xb1a4b164a164a6b1b6a1b4a1ba61ba41a164b461) = box27141_5_gram13_run0 :=
  box27141_5_gram13_run0_eq

def box27141_5_gram13 : Tree 12 := .close 10 0xb1a4b164a164a6b1b6a1b4a1ba61ba41a164b461
private theorem box27141_5_gram13_checked : box27141_5_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram13_run (by decide +kernel)

def box27141_5_gram9 : Tree 12 := .split 1 0xb691 4 6 (-48556498366161) box27141_5_gram10 box27141_5_gram13
private theorem box27141_5_gram9_checked : box27141_5_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram9_run box27141_5_gram9_left_eq box27141_5_gram9_right_eq box27141_5_gram10_checked box27141_5_gram13_checked

def box27141_5_gram7 : Tree 12 := .split 0 0x0 1 6 (69132184190016) box27141_5_gram8 box27141_5_gram9
private theorem box27141_5_gram7_checked : box27141_5_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram7_run box27141_5_gram7_left_eq box27141_5_gram7_right_eq box27141_5_gram8_checked box27141_5_gram9_checked

def box27141_5_gram1 : Tree 12 := .split 1 0xa165 4 6 (-78129442494635) box27141_5_gram2 box27141_5_gram7
private theorem box27141_5_gram1_checked : box27141_5_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram1_run box27141_5_gram1_left_eq box27141_5_gram1_right_eq box27141_5_gram2_checked box27141_5_gram7_checked

private def box27141_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram0_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_5_gram14_run0 : Option (Grid 12) := box27141_5_gram14_run0Rows.map Grid.ofRows
private theorem box27141_5_gram14_run0_eq : (box27141_5_gram0_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_5_gram14_run0 := by decide +kernel

private theorem box27141_5_gram14_run : box27141_5_gram0_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_5_gram14_run0 :=
  box27141_5_gram14_run0_eq

private def box27141_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram14_run0 0 0 4 6 (-78129442494635) false).map Grid.toRows)
private def box27141_5_gram14_left : Option (Grid 12) := box27141_5_gram14_leftRows.map Grid.ofRows
private theorem box27141_5_gram14_left_eq : splitChild? row27141Orientation.signs box27141_5_gram14_run0 0 0 4 6 (-78129442494635) false = box27141_5_gram14_left := by decide +kernel

private def box27141_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram14_run0 0 0 4 6 (-78129442494635) true).map Grid.toRows)
private def box27141_5_gram14_right : Option (Grid 12) := box27141_5_gram14_rightRows.map Grid.ofRows
private theorem box27141_5_gram14_right_eq : splitChild? row27141Orientation.signs box27141_5_gram14_run0 0 0 4 6 (-78129442494635) true = box27141_5_gram14_right := by decide +kernel

private def box27141_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram14_left.bind (run row27141Orientation.signs 5 0x93a463a4a964a1646041))).map Grid.toRows)
private def box27141_5_gram15_run0 : Option (Grid 12) := box27141_5_gram15_run0Rows.map Grid.ofRows
private theorem box27141_5_gram15_run0_eq : (box27141_5_gram14_left.bind (run row27141Orientation.signs 5 0x93a463a4a964a1646041)) = box27141_5_gram15_run0 := by decide +kernel

private theorem box27141_5_gram15_run : box27141_5_gram14_left.bind (run row27141Orientation.signs 5 0x93a463a4a964a1646041) = box27141_5_gram15_run0 :=
  box27141_5_gram15_run0_eq

private def box27141_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram15_run0 0 0 4 6 (-106081523232361) false).map Grid.toRows)
private def box27141_5_gram15_left : Option (Grid 12) := box27141_5_gram15_leftRows.map Grid.ofRows
private theorem box27141_5_gram15_left_eq : splitChild? row27141Orientation.signs box27141_5_gram15_run0 0 0 4 6 (-106081523232361) false = box27141_5_gram15_left := by decide +kernel

private def box27141_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram15_run0 0 0 4 6 (-106081523232361) true).map Grid.toRows)
private def box27141_5_gram15_right : Option (Grid 12) := box27141_5_gram15_rightRows.map Grid.ofRows
private theorem box27141_5_gram15_right_eq : splitChild? row27141Orientation.signs box27141_5_gram15_run0 0 0 4 6 (-106081523232361) true = box27141_5_gram15_right := by decide +kernel

private def box27141_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram15_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_5_gram16_run0 : Option (Grid 12) := box27141_5_gram16_run0Rows.map Grid.ofRows
private theorem box27141_5_gram16_run0_eq : (box27141_5_gram15_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_5_gram16_run0 := by decide +kernel

private theorem box27141_5_gram16_run : box27141_5_gram15_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_5_gram16_run0 :=
  box27141_5_gram16_run0_eq

def box27141_5_gram16 : Tree 12 := .close 1 0x6041
private theorem box27141_5_gram16_checked : box27141_5_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram16_run (by decide +kernel)

private def box27141_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram15_right.bind (run row27141Orientation.signs 30 0x86948463984086948094846386948463984086948094846386948463a964a6538631a36490646143904384a68694639493648493a89193a46394a964))).map Grid.toRows)
private def box27141_5_gram17_run0 : Option (Grid 12) := box27141_5_gram17_run0Rows.map Grid.ofRows
private theorem box27141_5_gram17_run0_eq : (box27141_5_gram15_right.bind (run row27141Orientation.signs 30 0x86948463984086948094846386948463984086948094846386948463a964a6538631a36490646143904384a68694639493648493a89193a46394a964)) = box27141_5_gram17_run0 := by decide +kernel

private theorem box27141_5_gram17_run : box27141_5_gram15_right.bind (run row27141Orientation.signs 30 0x86948463984086948094846386948463984086948094846386948463a964a6538631a36490646143904384a68694639493648493a89193a46394a964) = box27141_5_gram17_run0 :=
  box27141_5_gram17_run0_eq

private def box27141_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram17_run0 0 0 1 6 (140612062318914) false).map Grid.toRows)
private def box27141_5_gram17_left : Option (Grid 12) := box27141_5_gram17_leftRows.map Grid.ofRows
private theorem box27141_5_gram17_left_eq : splitChild? row27141Orientation.signs box27141_5_gram17_run0 0 0 1 6 (140612062318914) false = box27141_5_gram17_left := by decide +kernel

private def box27141_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram17_run0 0 0 1 6 (140612062318914) true).map Grid.toRows)
private def box27141_5_gram17_right : Option (Grid 12) := box27141_5_gram17_rightRows.map Grid.ofRows
private theorem box27141_5_gram17_right_eq : splitChild? row27141Orientation.signs box27141_5_gram17_run0 0 0 1 6 (140612062318914) true = box27141_5_gram17_right := by decide +kernel

private def box27141_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram17_left.bind (run row27141Orientation.signs 5 0xa062a287a89182618631))).map Grid.toRows)
private def box27141_5_gram18_run0 : Option (Grid 12) := box27141_5_gram18_run0Rows.map Grid.ofRows
private theorem box27141_5_gram18_run0_eq : (box27141_5_gram17_left.bind (run row27141Orientation.signs 5 0xa062a287a89182618631)) = box27141_5_gram18_run0 := by decide +kernel

private theorem box27141_5_gram18_run : box27141_5_gram17_left.bind (run row27141Orientation.signs 5 0xa062a287a89182618631) = box27141_5_gram18_run0 :=
  box27141_5_gram18_run0_eq

def box27141_5_gram18 : Tree 12 := .close 5 0xa062a287a89182618631
private theorem box27141_5_gram18_checked : box27141_5_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram18_run (by decide +kernel)

private def box27141_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram17_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_5_gram19_run0 : Option (Grid 12) := box27141_5_gram19_run0Rows.map Grid.ofRows
private theorem box27141_5_gram19_run0_eq : (box27141_5_gram17_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_5_gram19_run0 := by decide +kernel

private theorem box27141_5_gram19_run : box27141_5_gram17_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_5_gram19_run0 :=
  box27141_5_gram19_run0_eq

def box27141_5_gram19 : Tree 12 := .close 1 0x6041
private theorem box27141_5_gram19_checked : box27141_5_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram19_run (by decide +kernel)

def box27141_5_gram17 : Tree 12 := .split 30 0x86948463984086948094846386948463984086948094846386948463a964a6538631a36490646143904384a68694639493648493a89193a46394a964 1 6 (140612062318914) box27141_5_gram18 box27141_5_gram19
private theorem box27141_5_gram17_checked : box27141_5_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram17_run box27141_5_gram17_left_eq box27141_5_gram17_right_eq box27141_5_gram18_checked box27141_5_gram19_checked

def box27141_5_gram15 : Tree 12 := .split 5 0x93a463a4a964a1646041 4 6 (-106081523232361) box27141_5_gram16 box27141_5_gram17
private theorem box27141_5_gram15_checked : box27141_5_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram15_run box27141_5_gram15_left_eq box27141_5_gram15_right_eq box27141_5_gram16_checked box27141_5_gram17_checked

private theorem box27141_5_gram20_run : box27141_5_gram14_right.bind (run row27141Orientation.signs 0 0x0) = box27141_5_gram14_right :=
  run_from_zero row27141Orientation.signs 0 box27141_5_gram14_right

private def box27141_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram14_right 0 0 1 6 (160380393783412) false).map Grid.toRows)
private def box27141_5_gram20_left : Option (Grid 12) := box27141_5_gram20_leftRows.map Grid.ofRows
private theorem box27141_5_gram20_left_eq : splitChild? row27141Orientation.signs box27141_5_gram14_right 0 0 1 6 (160380393783412) false = box27141_5_gram20_left := by decide +kernel

private def box27141_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram14_right 0 0 1 6 (160380393783412) true).map Grid.toRows)
private def box27141_5_gram20_right : Option (Grid 12) := box27141_5_gram20_rightRows.map Grid.ofRows
private theorem box27141_5_gram20_right_eq : splitChild? row27141Orientation.signs box27141_5_gram14_right 0 0 1 6 (160380393783412) true = box27141_5_gram20_right := by decide +kernel

private theorem box27141_5_gram21_run : box27141_5_gram20_left.bind (run row27141Orientation.signs 0 0x0) = box27141_5_gram20_left :=
  run_from_zero row27141Orientation.signs 0 box27141_5_gram20_left

private def box27141_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram20_left 0 0 4 6 (-48556498366161) false).map Grid.toRows)
private def box27141_5_gram21_left : Option (Grid 12) := box27141_5_gram21_leftRows.map Grid.ofRows
private theorem box27141_5_gram21_left_eq : splitChild? row27141Orientation.signs box27141_5_gram20_left 0 0 4 6 (-48556498366161) false = box27141_5_gram21_left := by decide +kernel

private def box27141_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram20_left 0 0 4 6 (-48556498366161) true).map Grid.toRows)
private def box27141_5_gram21_right : Option (Grid 12) := box27141_5_gram21_rightRows.map Grid.ofRows
private theorem box27141_5_gram21_right_eq : splitChild? row27141Orientation.signs box27141_5_gram20_left 0 0 4 6 (-48556498366161) true = box27141_5_gram21_right := by decide +kernel

private def box27141_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram21_left.bind (run row27141Orientation.signs 3 0x93a463a4a964))).map Grid.toRows)
private def box27141_5_gram22_run0 : Option (Grid 12) := box27141_5_gram22_run0Rows.map Grid.ofRows
private theorem box27141_5_gram22_run0_eq : (box27141_5_gram21_left.bind (run row27141Orientation.signs 3 0x93a463a4a964)) = box27141_5_gram22_run0 := by decide +kernel

private theorem box27141_5_gram22_run : box27141_5_gram21_left.bind (run row27141Orientation.signs 3 0x93a463a4a964) = box27141_5_gram22_run0 :=
  box27141_5_gram22_run0_eq

private def box27141_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram22_run0 0 0 1 6 (137568341385063) false).map Grid.toRows)
private def box27141_5_gram22_left : Option (Grid 12) := box27141_5_gram22_leftRows.map Grid.ofRows
private theorem box27141_5_gram22_left_eq : splitChild? row27141Orientation.signs box27141_5_gram22_run0 0 0 1 6 (137568341385063) false = box27141_5_gram22_left := by decide +kernel

private def box27141_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram22_run0 0 0 1 6 (137568341385063) true).map Grid.toRows)
private def box27141_5_gram22_right : Option (Grid 12) := box27141_5_gram22_rightRows.map Grid.ofRows
private theorem box27141_5_gram22_right_eq : splitChild? row27141Orientation.signs box27141_5_gram22_run0 0 0 1 6 (137568341385063) true = box27141_5_gram22_right := by decide +kernel

private theorem box27141_5_gram23_run : box27141_5_gram22_left.bind (run row27141Orientation.signs 0 0x0) = box27141_5_gram22_left :=
  run_from_zero row27141Orientation.signs 0 box27141_5_gram22_left

private def box27141_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram22_left 0 0 4 6 (-63342970430398) false).map Grid.toRows)
private def box27141_5_gram23_left : Option (Grid 12) := box27141_5_gram23_leftRows.map Grid.ofRows
private theorem box27141_5_gram23_left_eq : splitChild? row27141Orientation.signs box27141_5_gram22_left 0 0 4 6 (-63342970430398) false = box27141_5_gram23_left := by decide +kernel

private def box27141_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram22_left 0 0 4 6 (-63342970430398) true).map Grid.toRows)
private def box27141_5_gram23_right : Option (Grid 12) := box27141_5_gram23_rightRows.map Grid.ofRows
private theorem box27141_5_gram23_right_eq : splitChild? row27141Orientation.signs box27141_5_gram22_left 0 0 4 6 (-63342970430398) true = box27141_5_gram23_right := by decide +kernel

private def box27141_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram23_left.bind (run row27141Orientation.signs 32 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430a28786948094a964a064a653a89182615261863121609840634084308694809460949064846386946094a9648493904393645041863163a46394a16454616041))).map Grid.toRows)
private def box27141_5_gram24_run0 : Option (Grid 12) := box27141_5_gram24_run0Rows.map Grid.ofRows
private theorem box27141_5_gram24_run0_eq : (box27141_5_gram23_left.bind (run row27141Orientation.signs 32 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430a28786948094a964a064a653a89182615261863121609840634084308694809460949064846386946094a9648493904393645041863163a46394a16454616041)) = box27141_5_gram24_run0 := by decide +kernel

private def box27141_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram24_run0.bind (run row27141Orientation.signs 28 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430))).map Grid.toRows)
private def box27141_5_gram24_run32 : Option (Grid 12) := box27141_5_gram24_run32Rows.map Grid.ofRows
private theorem box27141_5_gram24_run32_eq : (box27141_5_gram24_run0.bind (run row27141Orientation.signs 28 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430)) = box27141_5_gram24_run32 := by decide +kernel

private theorem box27141_5_gram24_run : box27141_5_gram23_left.bind (run row27141Orientation.signs 60 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430a28786948094a964a064a653a89182615261863121609840634084308694809460949064846386946094a9648493904393645041863163a46394a16454616041) = box27141_5_gram24_run32 :=
  run_from_eq row27141Orientation.signs 32 28 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430a28786948094a964a064a653a89182615261863121609840634084308694809460949064846386946094a9648493904393645041863163a46394a16454616041 box27141_5_gram24_run0_eq (box27141_5_gram24_run32_eq)

def box27141_5_gram24 : Tree 12 := .close 60 0xa872a862a8328261862132a082a7a2872165869452a3a263a062826132a086408430a28786948094a263a891826132a08490325098408430a28786948094a964a064a653a89182615261863121609840634084308694809460949064846386946094a9648493904393645041863163a46394a16454616041
private theorem box27141_5_gram24_checked : box27141_5_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram24_run (by decide +kernel)

private def box27141_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram23_right.bind (run row27141Orientation.signs 5 0x869484a3a8916394a194))).map Grid.toRows)
private def box27141_5_gram25_run0 : Option (Grid 12) := box27141_5_gram25_run0Rows.map Grid.ofRows
private theorem box27141_5_gram25_run0_eq : (box27141_5_gram23_right.bind (run row27141Orientation.signs 5 0x869484a3a8916394a194)) = box27141_5_gram25_run0 := by decide +kernel

private theorem box27141_5_gram25_run : box27141_5_gram23_right.bind (run row27141Orientation.signs 5 0x869484a3a8916394a194) = box27141_5_gram25_run0 :=
  box27141_5_gram25_run0_eq

private def box27141_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram25_run0 0 0 1 6 (126162315185888) false).map Grid.toRows)
private def box27141_5_gram25_left : Option (Grid 12) := box27141_5_gram25_leftRows.map Grid.ofRows
private theorem box27141_5_gram25_left_eq : splitChild? row27141Orientation.signs box27141_5_gram25_run0 0 0 1 6 (126162315185888) false = box27141_5_gram25_left := by decide +kernel

private def box27141_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram25_run0 0 0 1 6 (126162315185888) true).map Grid.toRows)
private def box27141_5_gram25_right : Option (Grid 12) := box27141_5_gram25_rightRows.map Grid.ofRows
private theorem box27141_5_gram25_right_eq : splitChild? row27141Orientation.signs box27141_5_gram25_run0 0 0 1 6 (126162315185888) true = box27141_5_gram25_right := by decide +kernel

private def box27141_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram25_left.bind (run row27141Orientation.signs 18 0x869198618641846098408640914090a690a48694a964a0648463a6538653536163416041))).map Grid.toRows)
private def box27141_5_gram26_run0 : Option (Grid 12) := box27141_5_gram26_run0Rows.map Grid.ofRows
private theorem box27141_5_gram26_run0_eq : (box27141_5_gram25_left.bind (run row27141Orientation.signs 18 0x869198618641846098408640914090a690a48694a964a0648463a6538653536163416041)) = box27141_5_gram26_run0 := by decide +kernel

private theorem box27141_5_gram26_run : box27141_5_gram25_left.bind (run row27141Orientation.signs 18 0x869198618641846098408640914090a690a48694a964a0648463a6538653536163416041) = box27141_5_gram26_run0 :=
  box27141_5_gram26_run0_eq

def box27141_5_gram26 : Tree 12 := .close 18 0x869198618641846098408640914090a690a48694a964a0648463a6538653536163416041
private theorem box27141_5_gram26_checked : box27141_5_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram26_run (by decide +kernel)

private def box27141_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram25_right.bind (run row27141Orientation.signs 25 0xa287a863a263a65382615341325086408694806484635463526398b163415041863132506340b165b6915461526150616041))).map Grid.toRows)
private def box27141_5_gram27_run0 : Option (Grid 12) := box27141_5_gram27_run0Rows.map Grid.ofRows
private theorem box27141_5_gram27_run0_eq : (box27141_5_gram25_right.bind (run row27141Orientation.signs 25 0xa287a863a263a65382615341325086408694806484635463526398b163415041863132506340b165b6915461526150616041)) = box27141_5_gram27_run0 := by decide +kernel

private theorem box27141_5_gram27_run : box27141_5_gram25_right.bind (run row27141Orientation.signs 25 0xa287a863a263a65382615341325086408694806484635463526398b163415041863132506340b165b6915461526150616041) = box27141_5_gram27_run0 :=
  box27141_5_gram27_run0_eq

def box27141_5_gram27 : Tree 12 := .close 25 0xa287a863a263a65382615341325086408694806484635463526398b163415041863132506340b165b6915461526150616041
private theorem box27141_5_gram27_checked : box27141_5_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram27_run (by decide +kernel)

def box27141_5_gram25 : Tree 12 := .split 5 0x869484a3a8916394a194 1 6 (126162315185888) box27141_5_gram26 box27141_5_gram27
private theorem box27141_5_gram25_checked : box27141_5_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram25_run box27141_5_gram25_left_eq box27141_5_gram25_right_eq box27141_5_gram26_checked box27141_5_gram27_checked

def box27141_5_gram23 : Tree 12 := .split 0 0x0 4 6 (-63342970430398) box27141_5_gram24 box27141_5_gram25
private theorem box27141_5_gram23_checked : box27141_5_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram23_run box27141_5_gram23_left_eq box27141_5_gram23_right_eq box27141_5_gram24_checked box27141_5_gram25_checked

private def box27141_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram22_right.bind (run row27141Orientation.signs 32 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062638182613250a287869484636381826152618694846386948463213084a6869484a3a89198b1a0415041863132506340b165a164b69154615261506163416041))).map Grid.toRows)
private def box27141_5_gram28_run0 : Option (Grid 12) := box27141_5_gram28_run0Rows.map Grid.ofRows
private theorem box27141_5_gram28_run0_eq : (box27141_5_gram22_right.bind (run row27141Orientation.signs 32 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062638182613250a287869484636381826152618694846386948463213084a6869484a3a89198b1a0415041863132506340b165a164b69154615261506163416041)) = box27141_5_gram28_run0 := by decide +kernel

private def box27141_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram28_run0.bind (run row27141Orientation.signs 23 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062))).map Grid.toRows)
private def box27141_5_gram28_run32 : Option (Grid 12) := box27141_5_gram28_run32Rows.map Grid.ofRows
private theorem box27141_5_gram28_run32_eq : (box27141_5_gram28_run0.bind (run row27141Orientation.signs 23 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062)) = box27141_5_gram28_run32 := by decide +kernel

private theorem box27141_5_gram28_run : box27141_5_gram22_right.bind (run row27141Orientation.signs 55 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062638182613250a287869484636381826152618694846386948463213084a6869484a3a89198b1a0415041863132506340b165a164b69154615261506163416041) = box27141_5_gram28_run32 :=
  run_from_eq row27141Orientation.signs 32 23 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062638182613250a287869484636381826152618694846386948463213084a6869484a3a89198b1a0415041863132506340b165a164b69154615261506163416041 box27141_5_gram28_run0_eq (box27141_5_gram28_run32_eq)

def box27141_5_gram28 : Tree 12 := .close 55 0x862182a7218621658694986452a38463a2538261526186212130321082a7216552a3a26332a02130a287a263a062638182613250a287869484636381826152618694846386948463213084a6869484a3a89198b1a0415041863132506340b165a164b69154615261506163416041
private theorem box27141_5_gram28_checked : box27141_5_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram28_run (by decide +kernel)

def box27141_5_gram22 : Tree 12 := .split 3 0x93a463a4a964 1 6 (137568341385063) box27141_5_gram23 box27141_5_gram28
private theorem box27141_5_gram22_checked : box27141_5_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram22_run box27141_5_gram22_left_eq box27141_5_gram22_right_eq box27141_5_gram23_checked box27141_5_gram28_checked

private def box27141_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram21_right.bind (run row27141Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27141_5_gram29_run0 : Option (Grid 12) := box27141_5_gram29_run0Rows.map Grid.ofRows
private theorem box27141_5_gram29_run0_eq : (box27141_5_gram21_right.bind (run row27141Orientation.signs 1 0xa964)) = box27141_5_gram29_run0 := by decide +kernel

private theorem box27141_5_gram29_run : box27141_5_gram21_right.bind (run row27141Orientation.signs 1 0xa964) = box27141_5_gram29_run0 :=
  box27141_5_gram29_run0_eq

private def box27141_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram29_run0 0 0 1 6 (137568341385063) false).map Grid.toRows)
private def box27141_5_gram29_left : Option (Grid 12) := box27141_5_gram29_leftRows.map Grid.ofRows
private theorem box27141_5_gram29_left_eq : splitChild? row27141Orientation.signs box27141_5_gram29_run0 0 0 1 6 (137568341385063) false = box27141_5_gram29_left := by decide +kernel

private def box27141_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram29_run0 0 0 1 6 (137568341385063) true).map Grid.toRows)
private def box27141_5_gram29_right : Option (Grid 12) := box27141_5_gram29_rightRows.map Grid.ofRows
private theorem box27141_5_gram29_right_eq : splitChild? row27141Orientation.signs box27141_5_gram29_run0 0 0 1 6 (137568341385063) true = box27141_5_gram29_right := by decide +kernel

private def box27141_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram29_left.bind (run row27141Orientation.signs 29 0xb691b6819186b16591846184846398b186b1b68186418640b16584638631b640b41086b9b06584a3a8916341b640b4106310b065a16450616041))).map Grid.toRows)
private def box27141_5_gram30_run0 : Option (Grid 12) := box27141_5_gram30_run0Rows.map Grid.ofRows
private theorem box27141_5_gram30_run0_eq : (box27141_5_gram29_left.bind (run row27141Orientation.signs 29 0xb691b6819186b16591846184846398b186b1b68186418640b16584638631b640b41086b9b06584a3a8916341b640b4106310b065a16450616041)) = box27141_5_gram30_run0 := by decide +kernel

private theorem box27141_5_gram30_run : box27141_5_gram29_left.bind (run row27141Orientation.signs 29 0xb691b6819186b16591846184846398b186b1b68186418640b16584638631b640b41086b9b06584a3a8916341b640b4106310b065a16450616041) = box27141_5_gram30_run0 :=
  box27141_5_gram30_run0_eq

def box27141_5_gram30 : Tree 12 := .close 29 0xb691b6819186b16591846184846398b186b1b68186418640b16584638631b640b41086b9b06584a3a8916341b640b4106310b065a16450616041
private theorem box27141_5_gram30_checked : box27141_5_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram30_run (by decide +kernel)

private def box27141_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram29_right.bind (run row27141Orientation.signs 7 0x84a3a89186b998b1b165b6915061))).map Grid.toRows)
private def box27141_5_gram31_run0 : Option (Grid 12) := box27141_5_gram31_run0Rows.map Grid.ofRows
private theorem box27141_5_gram31_run0_eq : (box27141_5_gram29_right.bind (run row27141Orientation.signs 7 0x84a3a89186b998b1b165b6915061)) = box27141_5_gram31_run0 := by decide +kernel

private theorem box27141_5_gram31_run : box27141_5_gram29_right.bind (run row27141Orientation.signs 7 0x84a3a89186b998b1b165b6915061) = box27141_5_gram31_run0 :=
  box27141_5_gram31_run0_eq

private def box27141_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram31_run0 0 0 4 6 (-33770026301924) false).map Grid.toRows)
private def box27141_5_gram31_left : Option (Grid 12) := box27141_5_gram31_leftRows.map Grid.ofRows
private theorem box27141_5_gram31_left_eq : splitChild? row27141Orientation.signs box27141_5_gram31_run0 0 0 4 6 (-33770026301924) false = box27141_5_gram31_left := by decide +kernel

private def box27141_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram31_run0 0 0 4 6 (-33770026301924) true).map Grid.toRows)
private def box27141_5_gram31_right : Option (Grid 12) := box27141_5_gram31_rightRows.map Grid.ofRows
private theorem box27141_5_gram31_right_eq : splitChild? row27141Orientation.signs box27141_5_gram31_run0 0 0 4 6 (-33770026301924) true = box27141_5_gram31_right := by decide +kernel

private def box27141_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram31_left.bind (run row27141Orientation.signs 26 0x2130869484633250869484635261213084a68694325084a68694639484a3a8915261504186316340631093a4a964a16454616041))).map Grid.toRows)
private def box27141_5_gram32_run0 : Option (Grid 12) := box27141_5_gram32_run0Rows.map Grid.ofRows
private theorem box27141_5_gram32_run0_eq : (box27141_5_gram31_left.bind (run row27141Orientation.signs 26 0x2130869484633250869484635261213084a68694325084a68694639484a3a8915261504186316340631093a4a964a16454616041)) = box27141_5_gram32_run0 := by decide +kernel

private theorem box27141_5_gram32_run : box27141_5_gram31_left.bind (run row27141Orientation.signs 26 0x2130869484633250869484635261213084a68694325084a68694639484a3a8915261504186316340631093a4a964a16454616041) = box27141_5_gram32_run0 :=
  box27141_5_gram32_run0_eq

private def box27141_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram32_run0 0 0 1 6 (148974367584237) false).map Grid.toRows)
private def box27141_5_gram32_left : Option (Grid 12) := box27141_5_gram32_leftRows.map Grid.ofRows
private theorem box27141_5_gram32_left_eq : splitChild? row27141Orientation.signs box27141_5_gram32_run0 0 0 1 6 (148974367584237) false = box27141_5_gram32_left := by decide +kernel

private def box27141_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram32_run0 0 0 1 6 (148974367584237) true).map Grid.toRows)
private def box27141_5_gram32_right : Option (Grid 12) := box27141_5_gram32_rightRows.map Grid.ofRows
private theorem box27141_5_gram32_right_eq : splitChild? row27141Orientation.signs box27141_5_gram32_run0 0 0 1 6 (148974367584237) true = box27141_5_gram32_right := by decide +kernel

private def box27141_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram32_left.bind (run row27141Orientation.signs 21 0x8261219882a786949184a864986481648463a26382613250864086948463526180615061634160418631))).map Grid.toRows)
private def box27141_5_gram33_run0 : Option (Grid 12) := box27141_5_gram33_run0Rows.map Grid.ofRows
private theorem box27141_5_gram33_run0_eq : (box27141_5_gram32_left.bind (run row27141Orientation.signs 21 0x8261219882a786949184a864986481648463a26382613250864086948463526180615061634160418631)) = box27141_5_gram33_run0 := by decide +kernel

private theorem box27141_5_gram33_run : box27141_5_gram32_left.bind (run row27141Orientation.signs 21 0x8261219882a786949184a864986481648463a26382613250864086948463526180615061634160418631) = box27141_5_gram33_run0 :=
  box27141_5_gram33_run0_eq

def box27141_5_gram33 : Tree 12 := .close 21 0x8261219882a786949184a864986481648463a26382613250864086948463526180615061634160418631
private theorem box27141_5_gram33_checked : box27141_5_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram33_run (by decide +kernel)

private def box27141_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram32_right.bind (run row27141Orientation.signs 32 0xa273a263a6537382638282613250219882a7a28786949184a8638463a2635263a65398b15041325086406340b1658694918480648463b6915461826152615061634160418631))).map Grid.toRows)
private def box27141_5_gram34_run0 : Option (Grid 12) := box27141_5_gram34_run0Rows.map Grid.ofRows
private theorem box27141_5_gram34_run0_eq : (box27141_5_gram32_right.bind (run row27141Orientation.signs 32 0xa273a263a6537382638282613250219882a7a28786949184a8638463a2635263a65398b15041325086406340b1658694918480648463b6915461826152615061634160418631)) = box27141_5_gram34_run0 := by decide +kernel

private def box27141_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram34_run0.bind (run row27141Orientation.signs 3 0xa273a263a653))).map Grid.toRows)
private def box27141_5_gram34_run32 : Option (Grid 12) := box27141_5_gram34_run32Rows.map Grid.ofRows
private theorem box27141_5_gram34_run32_eq : (box27141_5_gram34_run0.bind (run row27141Orientation.signs 3 0xa273a263a653)) = box27141_5_gram34_run32 := by decide +kernel

private theorem box27141_5_gram34_run : box27141_5_gram32_right.bind (run row27141Orientation.signs 35 0xa273a263a6537382638282613250219882a7a28786949184a8638463a2635263a65398b15041325086406340b1658694918480648463b6915461826152615061634160418631) = box27141_5_gram34_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0xa273a263a6537382638282613250219882a7a28786949184a8638463a2635263a65398b15041325086406340b1658694918480648463b6915461826152615061634160418631 box27141_5_gram34_run0_eq (box27141_5_gram34_run32_eq)

def box27141_5_gram34 : Tree 12 := .close 35 0xa273a263a6537382638282613250219882a7a28786949184a8638463a2635263a65398b15041325086406340b1658694918480648463b6915461826152615061634160418631
private theorem box27141_5_gram34_checked : box27141_5_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram34_run (by decide +kernel)

def box27141_5_gram32 : Tree 12 := .split 26 0x2130869484633250869484635261213084a68694325084a68694639484a3a8915261504186316340631093a4a964a16454616041 1 6 (148974367584237) box27141_5_gram33 box27141_5_gram34
private theorem box27141_5_gram32_checked : box27141_5_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram32_run box27141_5_gram32_left_eq box27141_5_gram32_right_eq box27141_5_gram33_checked box27141_5_gram34_checked

private def box27141_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram31_right.bind (run row27141Orientation.signs 32 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463a25398b15261213086b9b1659184846398b1b681325086b9b1659184846398b1b6815261864021309184a3648064846363418631325063406310526150616041))).map Grid.toRows)
private def box27141_5_gram35_run0 : Option (Grid 12) := box27141_5_gram35_run0Rows.map Grid.ofRows
private theorem box27141_5_gram35_run0_eq : (box27141_5_gram31_right.bind (run row27141Orientation.signs 32 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463a25398b15261213086b9b1659184846398b1b681325086b9b1659184846398b1b6815261864021309184a3648064846363418631325063406310526150616041)) = box27141_5_gram35_run0 := by decide +kernel

private def box27141_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram35_run0.bind (run row27141Orientation.signs 16 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463))).map Grid.toRows)
private def box27141_5_gram35_run32 : Option (Grid 12) := box27141_5_gram35_run32Rows.map Grid.ofRows
private theorem box27141_5_gram35_run32_eq : (box27141_5_gram35_run0.bind (run row27141Orientation.signs 16 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463)) = box27141_5_gram35_run32 := by decide +kernel

private theorem box27141_5_gram35_run : box27141_5_gram31_right.bind (run row27141Orientation.signs 48 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463a25398b15261213086b9b1659184846398b1b681325086b9b1659184846398b1b6815261864021309184a3648064846363418631325063406310526150616041) = box27141_5_gram35_run32 :=
  run_from_eq row27141Orientation.signs 32 16 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463a25398b15261213086b9b1659184846398b1b681325086b9b1659184846398b1b6815261864021309184a3648064846363418631325063406310526150616041 box27141_5_gram35_run0_eq (box27141_5_gram35_run32_eq)

def box27141_5_gram35 : Tree 12 := .close 48 0xa062a28782966084a864846386b1b6819281864082a78694a864a06480648463a25398b15261213086b9b1659184846398b1b681325086b9b1659184846398b1b6815261864021309184a3648064846363418631325063406310526150616041
private theorem box27141_5_gram35_checked : box27141_5_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram35_run (by decide +kernel)

def box27141_5_gram31 : Tree 12 := .split 7 0x84a3a89186b998b1b165b6915061 4 6 (-33770026301924) box27141_5_gram32 box27141_5_gram35
private theorem box27141_5_gram31_checked : box27141_5_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram31_run box27141_5_gram31_left_eq box27141_5_gram31_right_eq box27141_5_gram32_checked box27141_5_gram35_checked

def box27141_5_gram29 : Tree 12 := .split 1 0xa964 1 6 (137568341385063) box27141_5_gram30 box27141_5_gram31
private theorem box27141_5_gram29_checked : box27141_5_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram29_run box27141_5_gram29_left_eq box27141_5_gram29_right_eq box27141_5_gram30_checked box27141_5_gram31_checked

def box27141_5_gram21 : Tree 12 := .split 0 0x0 4 6 (-48556498366161) box27141_5_gram22 box27141_5_gram29
private theorem box27141_5_gram21_checked : box27141_5_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram21_run box27141_5_gram21_left_eq box27141_5_gram21_right_eq box27141_5_gram22_checked box27141_5_gram29_checked

private def box27141_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram20_right.bind (run row27141Orientation.signs 3 0x7062b6916041))).map Grid.toRows)
private def box27141_5_gram36_run0 : Option (Grid 12) := box27141_5_gram36_run0Rows.map Grid.ofRows
private theorem box27141_5_gram36_run0_eq : (box27141_5_gram20_right.bind (run row27141Orientation.signs 3 0x7062b6916041)) = box27141_5_gram36_run0 := by decide +kernel

private theorem box27141_5_gram36_run : box27141_5_gram20_right.bind (run row27141Orientation.signs 3 0x7062b6916041) = box27141_5_gram36_run0 :=
  box27141_5_gram36_run0_eq

private def box27141_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram36_run0 0 0 4 6 (-48333463855541) false).map Grid.toRows)
private def box27141_5_gram36_left : Option (Grid 12) := box27141_5_gram36_leftRows.map Grid.ofRows
private theorem box27141_5_gram36_left_eq : splitChild? row27141Orientation.signs box27141_5_gram36_run0 0 0 4 6 (-48333463855541) false = box27141_5_gram36_left := by decide +kernel

private def box27141_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram36_run0 0 0 4 6 (-48333463855541) true).map Grid.toRows)
private def box27141_5_gram36_right : Option (Grid 12) := box27141_5_gram36_rightRows.map Grid.ofRows
private theorem box27141_5_gram36_right_eq : splitChild? row27141Orientation.signs box27141_5_gram36_run0 0 0 4 6 (-48333463855541) true = box27141_5_gram36_right := by decide +kernel

private def box27141_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram36_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_5_gram37_run0 : Option (Grid 12) := box27141_5_gram37_run0Rows.map Grid.ofRows
private theorem box27141_5_gram37_run0_eq : (box27141_5_gram36_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_5_gram37_run0 := by decide +kernel

private theorem box27141_5_gram37_run : box27141_5_gram36_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_5_gram37_run0 :=
  box27141_5_gram37_run0_eq

def box27141_5_gram37 : Tree 12 := .close 1 0x6041
private theorem box27141_5_gram37_checked : box27141_5_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram37_run (by decide +kernel)

private theorem box27141_5_gram38_run : box27141_5_gram36_right.bind (run row27141Orientation.signs 0 0x0) = box27141_5_gram36_right :=
  run_from_zero row27141Orientation.signs 0 box27141_5_gram36_right

private def box27141_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram36_right 0 0 1 6 (183192446181761) false).map Grid.toRows)
private def box27141_5_gram38_left : Option (Grid 12) := box27141_5_gram38_leftRows.map Grid.ofRows
private theorem box27141_5_gram38_left_eq : splitChild? row27141Orientation.signs box27141_5_gram36_right 0 0 1 6 (183192446181761) false = box27141_5_gram38_left := by decide +kernel

private def box27141_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram36_right 0 0 1 6 (183192446181761) true).map Grid.toRows)
private def box27141_5_gram38_right : Option (Grid 12) := box27141_5_gram38_rightRows.map Grid.ofRows
private theorem box27141_5_gram38_right_eq : splitChild? row27141Orientation.signs box27141_5_gram36_right 0 0 1 6 (183192446181761) true = box27141_5_gram38_right := by decide +kernel

private def box27141_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram38_left.bind (run row27141Orientation.signs 22 0x74a676324231732032505263325086b9526376a298b150413250b165a2635461526150616341216063406310))).map Grid.toRows)
private def box27141_5_gram39_run0 : Option (Grid 12) := box27141_5_gram39_run0Rows.map Grid.ofRows
private theorem box27141_5_gram39_run0_eq : (box27141_5_gram38_left.bind (run row27141Orientation.signs 22 0x74a676324231732032505263325086b9526376a298b150413250b165a2635461526150616341216063406310)) = box27141_5_gram39_run0 := by decide +kernel

private theorem box27141_5_gram39_run : box27141_5_gram38_left.bind (run row27141Orientation.signs 22 0x74a676324231732032505263325086b9526376a298b150413250b165a2635461526150616341216063406310) = box27141_5_gram39_run0 :=
  box27141_5_gram39_run0_eq

private def box27141_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram39_run0 0 0 4 6 (-33658509046614) false).map Grid.toRows)
private def box27141_5_gram39_left : Option (Grid 12) := box27141_5_gram39_leftRows.map Grid.ofRows
private theorem box27141_5_gram39_left_eq : splitChild? row27141Orientation.signs box27141_5_gram39_run0 0 0 4 6 (-33658509046614) false = box27141_5_gram39_left := by decide +kernel

private def box27141_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram39_run0 0 0 4 6 (-33658509046614) true).map Grid.toRows)
private def box27141_5_gram39_right : Option (Grid 12) := box27141_5_gram39_rightRows.map Grid.ofRows
private theorem box27141_5_gram39_right_eq : splitChild? row27141Orientation.signs box27141_5_gram39_run0 0 0 4 6 (-33658509046614) true = box27141_5_gram39_right := by decide +kernel

private def box27141_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram39_left.bind (run row27141Orientation.signs 31 0xa386a87686948463a653863298b18291863153212160764063406140631082a774a62165a36491647064a863a2635263a653706276326341604186316340))).map Grid.toRows)
private def box27141_5_gram40_run0 : Option (Grid 12) := box27141_5_gram40_run0Rows.map Grid.ofRows
private theorem box27141_5_gram40_run0_eq : (box27141_5_gram39_left.bind (run row27141Orientation.signs 31 0xa386a87686948463a653863298b18291863153212160764063406140631082a774a62165a36491647064a863a2635263a653706276326341604186316340)) = box27141_5_gram40_run0 := by decide +kernel

private theorem box27141_5_gram40_run : box27141_5_gram39_left.bind (run row27141Orientation.signs 31 0xa386a87686948463a653863298b18291863153212160764063406140631082a774a62165a36491647064a863a2635263a653706276326341604186316340) = box27141_5_gram40_run0 :=
  box27141_5_gram40_run0_eq

def box27141_5_gram40 : Tree 12 := .close 31 0xa386a87686948463a653863298b18291863153212160764063406140631082a774a62165a36491647064a863a2635263a653706276326341604186316340
private theorem box27141_5_gram40_checked : box27141_5_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram40_run (by decide +kernel)

private def box27141_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram39_right.bind (run row27141Orientation.signs 32 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891504154a0a140a072a28782b1a891b281a1402130a07282b182a7b29692647064a25398b1a89174a6a2762165a964a1649164a06452634263a653763263416340))).map Grid.toRows)
private def box27141_5_gram41_run0 : Option (Grid 12) := box27141_5_gram41_run0Rows.map Grid.ofRows
private theorem box27141_5_gram41_run0_eq : (box27141_5_gram39_right.bind (run row27141Orientation.signs 32 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891504154a0a140a072a28782b1a891b281a1402130a07282b182a7b29692647064a25398b1a89174a6a2762165a964a1649164a06452634263a653763263416340)) = box27141_5_gram41_run0 := by decide +kernel

private def box27141_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram41_run0.bind (run row27141Orientation.signs 29 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891))).map Grid.toRows)
private def box27141_5_gram41_run32 : Option (Grid 12) := box27141_5_gram41_run32Rows.map Grid.ofRows
private theorem box27141_5_gram41_run32_eq : (box27141_5_gram41_run0.bind (run row27141Orientation.signs 29 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891)) = box27141_5_gram41_run32 := by decide +kernel

private theorem box27141_5_gram41_run : box27141_5_gram39_right.bind (run row27141Orientation.signs 61 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891504154a0a140a072a28782b1a891b281a1402130a07282b182a7b29692647064a25398b1a89174a6a2762165a964a1649164a06452634263a653763263416340) = box27141_5_gram41_run32 :=
  run_from_eq row27141Orientation.signs 32 29 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891504154a0a140a072a28782b1a891b281a1402130a07282b182a7b29692647064a25398b1a89174a6a2762165a964a1649164a06452634263a653763263416340 box27141_5_gram41_run0_eq (box27141_5_gram41_run32_eq)

private def box27141_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram41_run32 0 0 1 6 (171786419982586) false).map Grid.toRows)
private def box27141_5_gram41_left : Option (Grid 12) := box27141_5_gram41_leftRows.map Grid.ofRows
private theorem box27141_5_gram41_left_eq : splitChild? row27141Orientation.signs box27141_5_gram41_run32 0 0 1 6 (171786419982586) false = box27141_5_gram41_left := by decide +kernel

private def box27141_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_5_gram41_run32 0 0 1 6 (171786419982586) true).map Grid.toRows)
private def box27141_5_gram41_right : Option (Grid 12) := box27141_5_gram41_rightRows.map Grid.ofRows
private theorem box27141_5_gram41_right_eq : splitChild? row27141Orientation.signs box27141_5_gram41_run32 0 0 1 6 (171786419982586) true = box27141_5_gram41_right := by decide +kernel

private def box27141_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram41_left.bind (run row27141Orientation.signs 32 0x40a7a0647064a653a0727462706260515341504174a054a04250764074a6a0647064a2635263a653a07276325341504154a0325073205410a2877064a263a653a072763282b1a89150616341504154a03250a14021307320))).map Grid.toRows)
private def box27141_5_gram42_run0 : Option (Grid 12) := box27141_5_gram42_run0Rows.map Grid.ofRows
private theorem box27141_5_gram42_run0_eq : (box27141_5_gram41_left.bind (run row27141Orientation.signs 32 0x40a7a0647064a653a0727462706260515341504174a054a04250764074a6a0647064a2635263a653a07276325341504154a0325073205410a2877064a263a653a072763282b1a89150616341504154a03250a14021307320)) = box27141_5_gram42_run0 := by decide +kernel

private def box27141_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram42_run0.bind (run row27141Orientation.signs 12 0x40a7a0647064a653a0727462706260515341504174a054a0))).map Grid.toRows)
private def box27141_5_gram42_run32 : Option (Grid 12) := box27141_5_gram42_run32Rows.map Grid.ofRows
private theorem box27141_5_gram42_run32_eq : (box27141_5_gram42_run0.bind (run row27141Orientation.signs 12 0x40a7a0647064a653a0727462706260515341504174a054a0)) = box27141_5_gram42_run32 := by decide +kernel

private theorem box27141_5_gram42_run : box27141_5_gram41_left.bind (run row27141Orientation.signs 44 0x40a7a0647064a653a0727462706260515341504174a054a04250764074a6a0647064a2635263a653a07276325341504154a0325073205410a2877064a263a653a072763282b1a89150616341504154a03250a14021307320) = box27141_5_gram42_run32 :=
  run_from_eq row27141Orientation.signs 32 12 0x40a7a0647064a653a0727462706260515341504174a054a04250764074a6a0647064a2635263a653a07276325341504154a0325073205410a2877064a263a653a072763282b1a89150616341504154a03250a14021307320 box27141_5_gram42_run0_eq (box27141_5_gram42_run32_eq)

def box27141_5_gram42 : Tree 12 := .close 44 0x40a7a0647064a653a0727462706260515341504174a054a04250764074a6a0647064a2635263a653a07276325341504154a0325073205410a2877064a263a653a072763282b1a89150616341504154a03250a14021307320
private theorem box27141_5_gram42_checked : box27141_5_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box27141_5_gram42_run (by decide +kernel)

private def box27141_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram41_right.bind (run row27141Orientation.signs 10 0x76a0a670764074a6a064a6537062763263416041))).map Grid.toRows)
private def box27141_5_gram43_run0 : Option (Grid 12) := box27141_5_gram43_run0Rows.map Grid.ofRows
private theorem box27141_5_gram43_run0_eq : (box27141_5_gram41_right.bind (run row27141Orientation.signs 10 0x76a0a670764074a6a064a6537062763263416041)) = box27141_5_gram43_run0 := by decide +kernel

private theorem box27141_5_gram43_run : box27141_5_gram41_right.bind (run row27141Orientation.signs 10 0x76a0a670764074a6a064a6537062763263416041) = box27141_5_gram43_run0 :=
  box27141_5_gram43_run0_eq

def box27141_5_gram43 : Tree 12 := .close 10 0x76a0a670764074a6a064a6537062763263416041
private theorem box27141_5_gram43_checked : box27141_5_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram43_run (by decide +kernel)

def box27141_5_gram41 : Tree 12 := .split 61 0x74a67064a253a0727632504154a03250a28774a67064a253a072763282b1a891504154a0a1402130732074a65263a253a07276323250a287a891504154a0a140a072a28782b1a891b281a1402130a07282b182a7b29692647064a25398b1a89174a6a2762165a964a1649164a06452634263a653763263416340 1 6 (171786419982586) box27141_5_gram42 box27141_5_gram43
private theorem box27141_5_gram41_checked : box27141_5_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram41_run box27141_5_gram41_left_eq box27141_5_gram41_right_eq box27141_5_gram42_checked box27141_5_gram43_checked

def box27141_5_gram39 : Tree 12 := .split 22 0x74a676324231732032505263325086b9526376a298b150413250b165a2635461526150616341216063406310 4 6 (-33658509046614) box27141_5_gram40 box27141_5_gram41
private theorem box27141_5_gram39_checked : box27141_5_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box27141_5_gram39_run box27141_5_gram39_left_eq box27141_5_gram39_right_eq box27141_5_gram40_checked box27141_5_gram41_checked

private def box27141_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_5_gram38_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_5_gram44_run0 : Option (Grid 12) := box27141_5_gram44_run0Rows.map Grid.ofRows
private theorem box27141_5_gram44_run0_eq : (box27141_5_gram38_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_5_gram44_run0 := by decide +kernel

private theorem box27141_5_gram44_run : box27141_5_gram38_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_5_gram44_run0 :=
  box27141_5_gram44_run0_eq

def box27141_5_gram44 : Tree 12 := .close 1 0x6041
private theorem box27141_5_gram44_checked : box27141_5_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_5_gram44_run (by decide +kernel)

def box27141_5_gram38 : Tree 12 := .split 0 0x0 1 6 (183192446181761) box27141_5_gram39 box27141_5_gram44
private theorem box27141_5_gram38_checked : box27141_5_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram38_run box27141_5_gram38_left_eq box27141_5_gram38_right_eq box27141_5_gram39_checked box27141_5_gram44_checked

def box27141_5_gram36 : Tree 12 := .split 3 0x7062b6916041 4 6 (-48333463855541) box27141_5_gram37 box27141_5_gram38
private theorem box27141_5_gram36_checked : box27141_5_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram36_run box27141_5_gram36_left_eq box27141_5_gram36_right_eq box27141_5_gram37_checked box27141_5_gram38_checked

def box27141_5_gram20 : Tree 12 := .split 0 0x0 1 6 (160380393783412) box27141_5_gram21 box27141_5_gram36
private theorem box27141_5_gram20_checked : box27141_5_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram20_run box27141_5_gram20_left_eq box27141_5_gram20_right_eq box27141_5_gram21_checked box27141_5_gram36_checked

def box27141_5_gram14 : Tree 12 := .split 1 0xb691 4 6 (-78129442494635) box27141_5_gram15 box27141_5_gram20
private theorem box27141_5_gram14_checked : box27141_5_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_5_gram14_run box27141_5_gram14_left_eq box27141_5_gram14_right_eq box27141_5_gram15_checked box27141_5_gram20_checked

def box27141_5_gram0 : Tree 12 := .split 13 0x21303210213032102130321042a654a3a04376a298b1b0419041 1 6 (114756288986714) box27141_5_gram1 box27141_5_gram14
private theorem box27141_5_gram0_checked : box27141_5_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_5_start = true :=
  Tree.checkToFrom_split_eq box27141_5_gram0_run box27141_5_gram0_left_eq box27141_5_gram0_right_eq box27141_5_gram1_checked box27141_5_gram14_checked

def box27141_5 : CoherenceTree 12 := .box box27141_5_gram0

theorem box27141_5_checked : box27141_5.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27141_5_gram0)
    box27141_5_start_eq box27141_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
