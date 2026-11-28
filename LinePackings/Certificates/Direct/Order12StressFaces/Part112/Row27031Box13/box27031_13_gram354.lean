module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram353_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_13_gram354_run0 : Option (Grid 12) := box27031_13_gram354_run0Rows.map Grid.ofRows
private theorem box27031_13_gram354_run0_eq : (box27031_13_gram353_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_13_gram354_run0 := by decide +kernel

private theorem box27031_13_gram354_run : box27031_13_gram353_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_13_gram354_run0 :=
  box27031_13_gram354_run0_eq

private def box27031_13_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram354_run0 0 0 0 7 (92989074830030) false).map Grid.toRows)
private def box27031_13_gram354_left : Option (Grid 12) := box27031_13_gram354_leftRows.map Grid.ofRows
private theorem box27031_13_gram354_left_eq : splitChild? row27031Orientation.signs box27031_13_gram354_run0 0 0 0 7 (92989074830030) false = box27031_13_gram354_left := by decide +kernel

private def box27031_13_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram354_run0 0 0 0 7 (92989074830030) true).map Grid.toRows)
private def box27031_13_gram354_right : Option (Grid 12) := box27031_13_gram354_rightRows.map Grid.ofRows
private theorem box27031_13_gram354_right_eq : splitChild? row27031Orientation.signs box27031_13_gram354_run0 0 0 0 7 (92989074830030) true = box27031_13_gram354_right := by decide +kernel

private def box27031_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram354_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_13_gram355_run0 : Option (Grid 12) := box27031_13_gram355_run0Rows.map Grid.ofRows
private theorem box27031_13_gram355_run0_eq : (box27031_13_gram354_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_13_gram355_run0 := by decide +kernel

private theorem box27031_13_gram355_run : box27031_13_gram354_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_13_gram355_run0 :=
  box27031_13_gram355_run0_eq

private def box27031_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram355_run0 0 0 0 10 (23888773838124) false).map Grid.toRows)
private def box27031_13_gram355_left : Option (Grid 12) := box27031_13_gram355_leftRows.map Grid.ofRows
private theorem box27031_13_gram355_left_eq : splitChild? row27031Orientation.signs box27031_13_gram355_run0 0 0 0 10 (23888773838124) false = box27031_13_gram355_left := by decide +kernel

private def box27031_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram355_run0 0 0 0 10 (23888773838124) true).map Grid.toRows)
private def box27031_13_gram355_right : Option (Grid 12) := box27031_13_gram355_rightRows.map Grid.ofRows
private theorem box27031_13_gram355_right_eq : splitChild? row27031Orientation.signs box27031_13_gram355_run0 0 0 0 10 (23888773838124) true = box27031_13_gram355_right := by decide +kernel

private def box27031_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram355_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_13_gram356_run0 : Option (Grid 12) := box27031_13_gram356_run0Rows.map Grid.ofRows
private theorem box27031_13_gram356_run0_eq : (box27031_13_gram355_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_13_gram356_run0 := by decide +kernel

private theorem box27031_13_gram356_run : box27031_13_gram355_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_13_gram356_run0 :=
  box27031_13_gram356_run0_eq

private def box27031_13_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram356_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram356_left : Option (Grid 12) := box27031_13_gram356_leftRows.map Grid.ofRows
private theorem box27031_13_gram356_left_eq : splitChild? row27031Orientation.signs box27031_13_gram356_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram356_left := by decide +kernel

private def box27031_13_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram356_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram356_right : Option (Grid 12) := box27031_13_gram356_rightRows.map Grid.ofRows
private theorem box27031_13_gram356_right_eq : splitChild? row27031Orientation.signs box27031_13_gram356_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram356_right := by decide +kernel

private def box27031_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram356_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_13_gram357_run0 : Option (Grid 12) := box27031_13_gram357_run0Rows.map Grid.ofRows
private theorem box27031_13_gram357_run0_eq : (box27031_13_gram356_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_13_gram357_run0 := by decide +kernel

private theorem box27031_13_gram357_run : box27031_13_gram356_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_13_gram357_run0 :=
  box27031_13_gram357_run0_eq

private def box27031_13_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram357_run0 0 0 0 7 (60335683466179) false).map Grid.toRows)
private def box27031_13_gram357_left : Option (Grid 12) := box27031_13_gram357_leftRows.map Grid.ofRows
private theorem box27031_13_gram357_left_eq : splitChild? row27031Orientation.signs box27031_13_gram357_run0 0 0 0 7 (60335683466179) false = box27031_13_gram357_left := by decide +kernel

private def box27031_13_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram357_run0 0 0 0 7 (60335683466179) true).map Grid.toRows)
private def box27031_13_gram357_right : Option (Grid 12) := box27031_13_gram357_rightRows.map Grid.ofRows
private theorem box27031_13_gram357_right_eq : splitChild? row27031Orientation.signs box27031_13_gram357_run0 0 0 0 7 (60335683466179) true = box27031_13_gram357_right := by decide +kernel

private def box27031_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram357_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340))).map Grid.toRows)
private def box27031_13_gram358_run0 : Option (Grid 12) := box27031_13_gram358_run0Rows.map Grid.ofRows
private theorem box27031_13_gram358_run0_eq : (box27031_13_gram357_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340)) = box27031_13_gram358_run0 := by decide +kernel

private theorem box27031_13_gram358_run : box27031_13_gram357_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340) = box27031_13_gram358_run0 :=
  box27031_13_gram358_run0_eq

private def box27031_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram358_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram358_left : Option (Grid 12) := box27031_13_gram358_leftRows.map Grid.ofRows
private theorem box27031_13_gram358_left_eq : splitChild? row27031Orientation.signs box27031_13_gram358_run0 0 0 0 10 (603897870754) false = box27031_13_gram358_left := by decide +kernel

private def box27031_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram358_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram358_right : Option (Grid 12) := box27031_13_gram358_rightRows.map Grid.ofRows
private theorem box27031_13_gram358_right_eq : splitChild? row27031Orientation.signs box27031_13_gram358_run0 0 0 0 10 (603897870754) true = box27031_13_gram358_right := by decide +kernel

private def box27031_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram358_left.bind (run row27031Orientation.signs 6 0x974090a790a4a97474a0a470))).map Grid.toRows)
private def box27031_13_gram359_run0 : Option (Grid 12) := box27031_13_gram359_run0Rows.map Grid.ofRows
private theorem box27031_13_gram359_run0_eq : (box27031_13_gram358_left.bind (run row27031Orientation.signs 6 0x974090a790a4a97474a0a470)) = box27031_13_gram359_run0 := by decide +kernel

private theorem box27031_13_gram359_run : box27031_13_gram358_left.bind (run row27031Orientation.signs 6 0x974090a790a4a97474a0a470) = box27031_13_gram359_run0 :=
  box27031_13_gram359_run0_eq

def box27031_13_gram359 : Tree 12 := .close 6 0x974090a790a4a97474a0a470
private theorem box27031_13_gram359_checked : box27031_13_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram358_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram359_run (by decide +kernel)

private theorem box27031_13_gram360_run : box27031_13_gram358_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram358_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram358_right

private def box27031_13_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram358_right 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram360_left : Option (Grid 12) := box27031_13_gram360_leftRows.map Grid.ofRows
private theorem box27031_13_gram360_left_eq : splitChild? row27031Orientation.signs box27031_13_gram358_right 0 0 4 7 (-186300274118918) false = box27031_13_gram360_left := by decide +kernel

private def box27031_13_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram358_right 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram360_right : Option (Grid 12) := box27031_13_gram360_rightRows.map Grid.ofRows
private theorem box27031_13_gram360_right_eq : splitChild? row27031Orientation.signs box27031_13_gram358_right 0 0 4 7 (-186300274118918) true = box27031_13_gram360_right := by decide +kernel

private def box27031_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram360_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974))).map Grid.toRows)
private def box27031_13_gram361_run0 : Option (Grid 12) := box27031_13_gram361_run0Rows.map Grid.ofRows
private theorem box27031_13_gram361_run0_eq : (box27031_13_gram360_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974)) = box27031_13_gram361_run0 := by decide +kernel

private theorem box27031_13_gram361_run : box27031_13_gram360_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974) = box27031_13_gram361_run0 :=
  box27031_13_gram361_run0_eq

def box27031_13_gram361 : Tree 12 := .close 4 0xa970a94090a4a974
private theorem box27031_13_gram361_checked : box27031_13_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram360_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram361_run (by decide +kernel)

private def box27031_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram360_right.bind (run row27031Orientation.signs 5 0x974074a990a4a974a470))).map Grid.toRows)
private def box27031_13_gram362_run0 : Option (Grid 12) := box27031_13_gram362_run0Rows.map Grid.ofRows
private theorem box27031_13_gram362_run0_eq : (box27031_13_gram360_right.bind (run row27031Orientation.signs 5 0x974074a990a4a974a470)) = box27031_13_gram362_run0 := by decide +kernel

private theorem box27031_13_gram362_run : box27031_13_gram360_right.bind (run row27031Orientation.signs 5 0x974074a990a4a974a470) = box27031_13_gram362_run0 :=
  box27031_13_gram362_run0_eq

def box27031_13_gram362 : Tree 12 := .close 5 0x974074a990a4a974a470
private theorem box27031_13_gram362_checked : box27031_13_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram360_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram362_run (by decide +kernel)

def box27031_13_gram360 : Tree 12 := .split 0 0x0 4 7 (-186300274118918) box27031_13_gram361 box27031_13_gram362
private theorem box27031_13_gram360_checked : box27031_13_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram360_run box27031_13_gram360_left_eq box27031_13_gram360_right_eq box27031_13_gram361_checked box27031_13_gram362_checked

def box27031_13_gram358 : Tree 12 := .split 6 0x90419174713090a7a4707340 0 10 (603897870754) box27031_13_gram359 box27031_13_gram360
private theorem box27031_13_gram358_checked : box27031_13_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram358_run box27031_13_gram358_left_eq box27031_13_gram358_right_eq box27031_13_gram359_checked box27031_13_gram360_checked

private def box27031_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram357_right.bind (run row27031Orientation.signs 2 0x90a77340))).map Grid.toRows)
private def box27031_13_gram363_run0 : Option (Grid 12) := box27031_13_gram363_run0Rows.map Grid.ofRows
private theorem box27031_13_gram363_run0_eq : (box27031_13_gram357_right.bind (run row27031Orientation.signs 2 0x90a77340)) = box27031_13_gram363_run0 := by decide +kernel

private theorem box27031_13_gram363_run : box27031_13_gram357_right.bind (run row27031Orientation.signs 2 0x90a77340) = box27031_13_gram363_run0 :=
  box27031_13_gram363_run0_eq

private def box27031_13_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram363_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram363_left : Option (Grid 12) := box27031_13_gram363_leftRows.map Grid.ofRows
private theorem box27031_13_gram363_left_eq : splitChild? row27031Orientation.signs box27031_13_gram363_run0 0 0 0 10 (603897870754) false = box27031_13_gram363_left := by decide +kernel

private def box27031_13_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram363_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram363_right : Option (Grid 12) := box27031_13_gram363_rightRows.map Grid.ofRows
private theorem box27031_13_gram363_right_eq : splitChild? row27031Orientation.signs box27031_13_gram363_run0 0 0 0 10 (603897870754) true = box27031_13_gram363_right := by decide +kernel

private def box27031_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram363_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_13_gram364_run0 : Option (Grid 12) := box27031_13_gram364_run0Rows.map Grid.ofRows
private theorem box27031_13_gram364_run0_eq : (box27031_13_gram363_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_13_gram364_run0 := by decide +kernel

private theorem box27031_13_gram364_run : box27031_13_gram363_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_13_gram364_run0 :=
  box27031_13_gram364_run0_eq

private def box27031_13_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram364_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram364_left : Option (Grid 12) := box27031_13_gram364_leftRows.map Grid.ofRows
private theorem box27031_13_gram364_left_eq : splitChild? row27031Orientation.signs box27031_13_gram364_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram364_left := by decide +kernel

private def box27031_13_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram364_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram364_right : Option (Grid 12) := box27031_13_gram364_rightRows.map Grid.ofRows
private theorem box27031_13_gram364_right_eq : splitChild? row27031Orientation.signs box27031_13_gram364_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram364_right := by decide +kernel

private def box27031_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram364_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140))).map Grid.toRows)
private def box27031_13_gram365_run0 : Option (Grid 12) := box27031_13_gram365_run0Rows.map Grid.ofRows
private theorem box27031_13_gram365_run0_eq : (box27031_13_gram364_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140)) = box27031_13_gram365_run0 := by decide +kernel

private theorem box27031_13_gram365_run : box27031_13_gram364_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140) = box27031_13_gram365_run0 :=
  box27031_13_gram365_run0_eq

def box27031_13_gram365 : Tree 12 := .close 8 0x907292a090a4a9749041a49791747140
private theorem box27031_13_gram365_checked : box27031_13_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram365_run (by decide +kernel)

private def box27031_13_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram364_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram366_run0 : Option (Grid 12) := box27031_13_gram366_run0Rows.map Grid.ofRows
private theorem box27031_13_gram366_run0_eq : (box27031_13_gram364_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_13_gram366_run0 := by decide +kernel

private theorem box27031_13_gram366_run : box27031_13_gram364_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_13_gram366_run0 :=
  box27031_13_gram366_run0_eq

def box27031_13_gram366 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_13_gram366_checked : box27031_13_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram364_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram366_run (by decide +kernel)

def box27031_13_gram364 : Tree 12 := .split 2 0xa270a430 4 7 (-186300274118918) box27031_13_gram365 box27031_13_gram366
private theorem box27031_13_gram364_checked : box27031_13_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram363_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram364_run box27031_13_gram364_left_eq box27031_13_gram364_right_eq box27031_13_gram365_checked box27031_13_gram366_checked

private def box27031_13_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram363_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430))).map Grid.toRows)
private def box27031_13_gram367_run0 : Option (Grid 12) := box27031_13_gram367_run0Rows.map Grid.ofRows
private theorem box27031_13_gram367_run0_eq : (box27031_13_gram363_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430)) = box27031_13_gram367_run0 := by decide +kernel

private theorem box27031_13_gram367_run : box27031_13_gram363_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430) = box27031_13_gram367_run0 :=
  box27031_13_gram367_run0_eq

private def box27031_13_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram367_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram367_left : Option (Grid 12) := box27031_13_gram367_leftRows.map Grid.ofRows
private theorem box27031_13_gram367_left_eq : splitChild? row27031Orientation.signs box27031_13_gram367_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram367_left := by decide +kernel

private def box27031_13_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram367_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram367_right : Option (Grid 12) := box27031_13_gram367_rightRows.map Grid.ofRows
private theorem box27031_13_gram367_right_eq : splitChild? row27031Orientation.signs box27031_13_gram367_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram367_right := by decide +kernel

private def box27031_13_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram367_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_13_gram368_run0 : Option (Grid 12) := box27031_13_gram368_run0Rows.map Grid.ofRows
private theorem box27031_13_gram368_run0_eq : (box27031_13_gram367_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_13_gram368_run0 := by decide +kernel

private theorem box27031_13_gram368_run : box27031_13_gram367_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_13_gram368_run0 :=
  box27031_13_gram368_run0_eq

def box27031_13_gram368 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_13_gram368_checked : box27031_13_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram367_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram368_run (by decide +kernel)

private def box27031_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram367_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_13_gram369_run0 : Option (Grid 12) := box27031_13_gram369_run0Rows.map Grid.ofRows
private theorem box27031_13_gram369_run0_eq : (box27031_13_gram367_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_13_gram369_run0 := by decide +kernel

private theorem box27031_13_gram369_run : box27031_13_gram367_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_13_gram369_run0 :=
  box27031_13_gram369_run0_eq

def box27031_13_gram369 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_13_gram369_checked : box27031_13_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram367_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram369_run (by decide +kernel)

def box27031_13_gram367 : Tree 12 := .split 6 0x90419174713073a0a270a430 4 7 (-186300274118918) box27031_13_gram368 box27031_13_gram369
private theorem box27031_13_gram367_checked : box27031_13_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram363_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram367_run box27031_13_gram367_left_eq box27031_13_gram367_right_eq box27031_13_gram368_checked box27031_13_gram369_checked

def box27031_13_gram363 : Tree 12 := .split 2 0x90a77340 0 10 (603897870754) box27031_13_gram364 box27031_13_gram367
private theorem box27031_13_gram363_checked : box27031_13_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram363_run box27031_13_gram363_left_eq box27031_13_gram363_right_eq box27031_13_gram364_checked box27031_13_gram367_checked

def box27031_13_gram357 : Tree 12 := .split 1 0xa497 0 7 (60335683466179) box27031_13_gram358 box27031_13_gram363
private theorem box27031_13_gram357_checked : box27031_13_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram357_run box27031_13_gram357_left_eq box27031_13_gram357_right_eq box27031_13_gram358_checked box27031_13_gram363_checked

private theorem box27031_13_gram370_run : box27031_13_gram356_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram356_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram356_right

private def box27031_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram356_right 0 0 0 7 (60335683466179) false).map Grid.toRows)
private def box27031_13_gram370_left : Option (Grid 12) := box27031_13_gram370_leftRows.map Grid.ofRows
private theorem box27031_13_gram370_left_eq : splitChild? row27031Orientation.signs box27031_13_gram356_right 0 0 0 7 (60335683466179) false = box27031_13_gram370_left := by decide +kernel

private def box27031_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram356_right 0 0 0 7 (60335683466179) true).map Grid.toRows)
private def box27031_13_gram370_right : Option (Grid 12) := box27031_13_gram370_rightRows.map Grid.ofRows
private theorem box27031_13_gram370_right_eq : splitChild? row27031Orientation.signs box27031_13_gram356_right 0 0 0 7 (60335683466179) true = box27031_13_gram370_right := by decide +kernel

private def box27031_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram370_left.bind (run row27031Orientation.signs 27 0x324042303210429742319270327073402130321090a4a97474a99041a470213074a99174a470327073407140713074a990a7a974a470))).map Grid.toRows)
private def box27031_13_gram371_run0 : Option (Grid 12) := box27031_13_gram371_run0Rows.map Grid.ofRows
private theorem box27031_13_gram371_run0_eq : (box27031_13_gram370_left.bind (run row27031Orientation.signs 27 0x324042303210429742319270327073402130321090a4a97474a99041a470213074a99174a470327073407140713074a990a7a974a470)) = box27031_13_gram371_run0 := by decide +kernel

private theorem box27031_13_gram371_run : box27031_13_gram370_left.bind (run row27031Orientation.signs 27 0x324042303210429742319270327073402130321090a4a97474a99041a470213074a99174a470327073407140713074a990a7a974a470) = box27031_13_gram371_run0 :=
  box27031_13_gram371_run0_eq

def box27031_13_gram371 : Tree 12 := .close 27 0x324042303210429742319270327073402130321090a4a97474a99041a470213074a99174a470327073407140713074a990a7a974a470
private theorem box27031_13_gram371_checked : box27031_13_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram370_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram371_run (by decide +kernel)

private def box27031_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram370_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0))).map Grid.toRows)
private def box27031_13_gram372_run0 : Option (Grid 12) := box27031_13_gram372_run0Rows.map Grid.ofRows
private theorem box27031_13_gram372_run0_eq : (box27031_13_gram370_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0)) = box27031_13_gram372_run0 := by decide +kernel

private theorem box27031_13_gram372_run : box27031_13_gram370_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0) = box27031_13_gram372_run0 :=
  box27031_13_gram372_run0_eq

private def box27031_13_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram372_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram372_left : Option (Grid 12) := box27031_13_gram372_leftRows.map Grid.ofRows
private theorem box27031_13_gram372_left_eq : splitChild? row27031Orientation.signs box27031_13_gram372_run0 0 0 0 10 (603897870754) false = box27031_13_gram372_left := by decide +kernel

private def box27031_13_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram372_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram372_right : Option (Grid 12) := box27031_13_gram372_rightRows.map Grid.ofRows
private theorem box27031_13_gram372_right_eq : splitChild? row27031Orientation.signs box27031_13_gram372_run0 0 0 0 10 (603897870754) true = box27031_13_gram372_right := by decide +kernel

private def box27031_13_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram372_left.bind (run row27031Orientation.signs 9 0xa497a940907292a1a97121a0a140a470a270))).map Grid.toRows)
private def box27031_13_gram373_run0 : Option (Grid 12) := box27031_13_gram373_run0Rows.map Grid.ofRows
private theorem box27031_13_gram373_run0_eq : (box27031_13_gram372_left.bind (run row27031Orientation.signs 9 0xa497a940907292a1a97121a0a140a470a270)) = box27031_13_gram373_run0 := by decide +kernel

private theorem box27031_13_gram373_run : box27031_13_gram372_left.bind (run row27031Orientation.signs 9 0xa497a940907292a1a97121a0a140a470a270) = box27031_13_gram373_run0 :=
  box27031_13_gram373_run0_eq

def box27031_13_gram373 : Tree 12 := .close 9 0xa497a940907292a1a97121a0a140a470a270
private theorem box27031_13_gram373_checked : box27031_13_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram373_run (by decide +kernel)

private def box27031_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram372_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram374_run0 : Option (Grid 12) := box27031_13_gram374_run0Rows.map Grid.ofRows
private theorem box27031_13_gram374_run0_eq : (box27031_13_gram372_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram374_run0 := by decide +kernel

private theorem box27031_13_gram374_run : box27031_13_gram372_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram374_run0 :=
  box27031_13_gram374_run0_eq

private def box27031_13_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram374_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram374_left : Option (Grid 12) := box27031_13_gram374_leftRows.map Grid.ofRows
private theorem box27031_13_gram374_left_eq : splitChild? row27031Orientation.signs box27031_13_gram374_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram374_left := by decide +kernel

private def box27031_13_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram374_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram374_right : Option (Grid 12) := box27031_13_gram374_rightRows.map Grid.ofRows
private theorem box27031_13_gram374_right_eq : splitChild? row27031Orientation.signs box27031_13_gram374_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram374_right := by decide +kernel

private def box27031_13_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram374_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_13_gram375_run0 : Option (Grid 12) := box27031_13_gram375_run0Rows.map Grid.ofRows
private theorem box27031_13_gram375_run0_eq : (box27031_13_gram374_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_13_gram375_run0 := by decide +kernel

private theorem box27031_13_gram375_run : box27031_13_gram374_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_13_gram375_run0 :=
  box27031_13_gram375_run0_eq

def box27031_13_gram375 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_13_gram375_checked : box27031_13_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram375_run (by decide +kernel)

private def box27031_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram376_run0 : Option (Grid 12) := box27031_13_gram376_run0Rows.map Grid.ofRows
private theorem box27031_13_gram376_run0_eq : (box27031_13_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_13_gram376_run0 := by decide +kernel

private theorem box27031_13_gram376_run : box27031_13_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_13_gram376_run0 :=
  box27031_13_gram376_run0_eq

def box27031_13_gram376 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_13_gram376_checked : box27031_13_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram374_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram376_run (by decide +kernel)

def box27031_13_gram374 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram375 box27031_13_gram376
private theorem box27031_13_gram374_checked : box27031_13_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram374_run box27031_13_gram374_left_eq box27031_13_gram374_right_eq box27031_13_gram375_checked box27031_13_gram376_checked

def box27031_13_gram372 : Tree 12 := .split 5 0x904191747140713073a0 0 10 (603897870754) box27031_13_gram373 box27031_13_gram374
private theorem box27031_13_gram372_checked : box27031_13_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram370_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram372_run box27031_13_gram372_left_eq box27031_13_gram372_right_eq box27031_13_gram373_checked box27031_13_gram374_checked

def box27031_13_gram370 : Tree 12 := .split 0 0x0 0 7 (60335683466179) box27031_13_gram371 box27031_13_gram372
private theorem box27031_13_gram370_checked : box27031_13_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram370_run box27031_13_gram370_left_eq box27031_13_gram370_right_eq box27031_13_gram371_checked box27031_13_gram372_checked

def box27031_13_gram356 : Tree 12 := .split 2 0x73a0a430 4 7 (-163640562402262) box27031_13_gram357 box27031_13_gram370
private theorem box27031_13_gram356_checked : box27031_13_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram355_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram356_run box27031_13_gram356_left_eq box27031_13_gram356_right_eq box27031_13_gram357_checked box27031_13_gram370_checked

private def box27031_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram355_right.bind (run row27031Orientation.signs 4 0x42a773a0a270a430))).map Grid.toRows)
private def box27031_13_gram377_run0 : Option (Grid 12) := box27031_13_gram377_run0Rows.map Grid.ofRows
private theorem box27031_13_gram377_run0_eq : (box27031_13_gram355_right.bind (run row27031Orientation.signs 4 0x42a773a0a270a430)) = box27031_13_gram377_run0 := by decide +kernel

private theorem box27031_13_gram377_run : box27031_13_gram355_right.bind (run row27031Orientation.signs 4 0x42a773a0a270a430) = box27031_13_gram377_run0 :=
  box27031_13_gram377_run0_eq

private def box27031_13_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram377_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram377_left : Option (Grid 12) := box27031_13_gram377_leftRows.map Grid.ofRows
private theorem box27031_13_gram377_left_eq : splitChild? row27031Orientation.signs box27031_13_gram377_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram377_left := by decide +kernel

private def box27031_13_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram377_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram377_right : Option (Grid 12) := box27031_13_gram377_rightRows.map Grid.ofRows
private theorem box27031_13_gram377_right_eq : splitChild? row27031Orientation.signs box27031_13_gram377_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram377_right := by decide +kernel

private def box27031_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram377_left.bind (run row27031Orientation.signs 3 0x54a1a140a497))).map Grid.toRows)
private def box27031_13_gram378_run0 : Option (Grid 12) := box27031_13_gram378_run0Rows.map Grid.ofRows
private theorem box27031_13_gram378_run0_eq : (box27031_13_gram377_left.bind (run row27031Orientation.signs 3 0x54a1a140a497)) = box27031_13_gram378_run0 := by decide +kernel

private theorem box27031_13_gram378_run : box27031_13_gram377_left.bind (run row27031Orientation.signs 3 0x54a1a140a497) = box27031_13_gram378_run0 :=
  box27031_13_gram378_run0_eq

private def box27031_13_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram378_run0 0 0 0 7 (60335683466179) false).map Grid.toRows)
private def box27031_13_gram378_left : Option (Grid 12) := box27031_13_gram378_leftRows.map Grid.ofRows
private theorem box27031_13_gram378_left_eq : splitChild? row27031Orientation.signs box27031_13_gram378_run0 0 0 0 7 (60335683466179) false = box27031_13_gram378_left := by decide +kernel

private def box27031_13_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram378_run0 0 0 0 7 (60335683466179) true).map Grid.toRows)
private def box27031_13_gram378_right : Option (Grid 12) := box27031_13_gram378_rightRows.map Grid.ofRows
private theorem box27031_13_gram378_right_eq : splitChild? row27031Orientation.signs box27031_13_gram378_run0 0 0 0 7 (60335683466179) true = box27031_13_gram378_right := by decide +kernel

private def box27031_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram378_left.bind (run row27031Orientation.signs 14 0x541050a4541050a4541050a4541050a49041541050a4917490727130))).map Grid.toRows)
private def box27031_13_gram379_run0 : Option (Grid 12) := box27031_13_gram379_run0Rows.map Grid.ofRows
private theorem box27031_13_gram379_run0_eq : (box27031_13_gram378_left.bind (run row27031Orientation.signs 14 0x541050a4541050a4541050a4541050a49041541050a4917490727130)) = box27031_13_gram379_run0 := by decide +kernel

private theorem box27031_13_gram379_run : box27031_13_gram378_left.bind (run row27031Orientation.signs 14 0x541050a4541050a4541050a4541050a49041541050a4917490727130) = box27031_13_gram379_run0 :=
  box27031_13_gram379_run0_eq

private def box27031_13_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram379_run0 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram379_left : Option (Grid 12) := box27031_13_gram379_leftRows.map Grid.ofRows
private theorem box27031_13_gram379_left_eq : splitChild? row27031Orientation.signs box27031_13_gram379_run0 0 0 0 10 (47173649805494) false = box27031_13_gram379_left := by decide +kernel

private def box27031_13_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram379_run0 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram379_right : Option (Grid 12) := box27031_13_gram379_rightRows.map Grid.ofRows
private theorem box27031_13_gram379_right_eq : splitChild? row27031Orientation.signs box27031_13_gram379_run0 0 0 0 10 (47173649805494) true = box27031_13_gram379_right := by decide +kernel

private def box27031_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram379_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram380_run0 : Option (Grid 12) := box27031_13_gram380_run0Rows.map Grid.ofRows
private theorem box27031_13_gram380_run0_eq : (box27031_13_gram379_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram380_run0 := by decide +kernel

private theorem box27031_13_gram380_run : box27031_13_gram379_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram380_run0 :=
  box27031_13_gram380_run0_eq

private def box27031_13_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram380_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram380_left : Option (Grid 12) := box27031_13_gram380_leftRows.map Grid.ofRows
private theorem box27031_13_gram380_left_eq : splitChild? row27031Orientation.signs box27031_13_gram380_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram380_left := by decide +kernel

private def box27031_13_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram380_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram380_right : Option (Grid 12) := box27031_13_gram380_rightRows.map Grid.ofRows
private theorem box27031_13_gram380_right_eq : splitChild? row27031Orientation.signs box27031_13_gram380_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram380_right := by decide +kernel

private def box27031_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram380_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974))).map Grid.toRows)
private def box27031_13_gram381_run0 : Option (Grid 12) := box27031_13_gram381_run0Rows.map Grid.ofRows
private theorem box27031_13_gram381_run0_eq : (box27031_13_gram380_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974)) = box27031_13_gram381_run0 := by decide +kernel

private theorem box27031_13_gram381_run : box27031_13_gram380_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974) = box27031_13_gram381_run0 :=
  box27031_13_gram381_run0_eq

def box27031_13_gram381 : Tree 12 := .close 5 0xa970a940a49790a4a974
private theorem box27031_13_gram381_checked : box27031_13_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram380_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram381_run (by decide +kernel)

private def box27031_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram380_right.bind (run row27031Orientation.signs 4 0x749090a4a974a470))).map Grid.toRows)
private def box27031_13_gram382_run0 : Option (Grid 12) := box27031_13_gram382_run0Rows.map Grid.ofRows
private theorem box27031_13_gram382_run0_eq : (box27031_13_gram380_right.bind (run row27031Orientation.signs 4 0x749090a4a974a470)) = box27031_13_gram382_run0 := by decide +kernel

private theorem box27031_13_gram382_run : box27031_13_gram380_right.bind (run row27031Orientation.signs 4 0x749090a4a974a470) = box27031_13_gram382_run0 :=
  box27031_13_gram382_run0_eq

def box27031_13_gram382 : Tree 12 := .close 4 0x749090a4a974a470
private theorem box27031_13_gram382_checked : box27031_13_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram380_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram382_run (by decide +kernel)

def box27031_13_gram380 : Tree 12 := .split 1 0xa430 4 7 (-186300274118918) box27031_13_gram381 box27031_13_gram382
private theorem box27031_13_gram380_checked : box27031_13_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram379_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram380_run box27031_13_gram380_left_eq box27031_13_gram380_right_eq box27031_13_gram381_checked box27031_13_gram382_checked

private def box27031_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram379_right.bind (run row27031Orientation.signs 9 0xa970a94090a4a974a054504154a0a450a430))).map Grid.toRows)
private def box27031_13_gram383_run0 : Option (Grid 12) := box27031_13_gram383_run0Rows.map Grid.ofRows
private theorem box27031_13_gram383_run0_eq : (box27031_13_gram379_right.bind (run row27031Orientation.signs 9 0xa970a94090a4a974a054504154a0a450a430)) = box27031_13_gram383_run0 := by decide +kernel

private theorem box27031_13_gram383_run : box27031_13_gram379_right.bind (run row27031Orientation.signs 9 0xa970a94090a4a974a054504154a0a450a430) = box27031_13_gram383_run0 :=
  box27031_13_gram383_run0_eq

def box27031_13_gram383 : Tree 12 := .close 9 0xa970a94090a4a974a054504154a0a450a430
private theorem box27031_13_gram383_checked : box27031_13_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram379_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram383_run (by decide +kernel)

def box27031_13_gram379 : Tree 12 := .split 14 0x541050a4541050a4541050a4541050a49041541050a4917490727130 0 10 (47173649805494) box27031_13_gram380 box27031_13_gram383
private theorem box27031_13_gram379_checked : box27031_13_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram378_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram379_run box27031_13_gram379_left_eq box27031_13_gram379_right_eq box27031_13_gram380_checked box27031_13_gram383_checked

private def box27031_13_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram378_right.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a49174713073a0))).map Grid.toRows)
private def box27031_13_gram384_run0 : Option (Grid 12) := box27031_13_gram384_run0Rows.map Grid.ofRows
private theorem box27031_13_gram384_run0_eq : (box27031_13_gram378_right.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a49174713073a0)) = box27031_13_gram384_run0 := by decide +kernel

private theorem box27031_13_gram384_run : box27031_13_gram378_right.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a49174713073a0) = box27031_13_gram384_run0 :=
  box27031_13_gram384_run0_eq

private def box27031_13_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram384_run0 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram384_left : Option (Grid 12) := box27031_13_gram384_leftRows.map Grid.ofRows
private theorem box27031_13_gram384_left_eq : splitChild? row27031Orientation.signs box27031_13_gram384_run0 0 0 0 10 (47173649805494) false = box27031_13_gram384_left := by decide +kernel

private def box27031_13_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram384_run0 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram384_right : Option (Grid 12) := box27031_13_gram384_rightRows.map Grid.ofRows
private theorem box27031_13_gram384_right_eq : splitChild? row27031Orientation.signs box27031_13_gram384_run0 0 0 0 10 (47173649805494) true = box27031_13_gram384_right := by decide +kernel

private def box27031_13_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram384_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_13_gram385_run0 : Option (Grid 12) := box27031_13_gram385_run0Rows.map Grid.ofRows
private theorem box27031_13_gram385_run0_eq : (box27031_13_gram384_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_13_gram385_run0 := by decide +kernel

private theorem box27031_13_gram385_run : box27031_13_gram384_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_13_gram385_run0 :=
  box27031_13_gram385_run0_eq

private def box27031_13_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram385_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram385_left : Option (Grid 12) := box27031_13_gram385_leftRows.map Grid.ofRows
private theorem box27031_13_gram385_left_eq : splitChild? row27031Orientation.signs box27031_13_gram385_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram385_left := by decide +kernel

private def box27031_13_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram385_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram385_right : Option (Grid 12) := box27031_13_gram385_rightRows.map Grid.ofRows
private theorem box27031_13_gram385_right_eq : splitChild? row27031Orientation.signs box27031_13_gram385_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram385_right := by decide +kernel

private def box27031_13_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram385_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470))).map Grid.toRows)
private def box27031_13_gram386_run0 : Option (Grid 12) := box27031_13_gram386_run0Rows.map Grid.ofRows
private theorem box27031_13_gram386_run0_eq : (box27031_13_gram385_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470)) = box27031_13_gram386_run0 := by decide +kernel

private theorem box27031_13_gram386_run : box27031_13_gram385_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470) = box27031_13_gram386_run0 :=
  box27031_13_gram386_run0_eq

def box27031_13_gram386 : Tree 12 := .close 6 0xa420429792a4a97442a0a470
private theorem box27031_13_gram386_checked : box27031_13_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram386_run (by decide +kernel)

private def box27031_13_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram385_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974))).map Grid.toRows)
private def box27031_13_gram387_run0 : Option (Grid 12) := box27031_13_gram387_run0Rows.map Grid.ofRows
private theorem box27031_13_gram387_run0_eq : (box27031_13_gram385_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974)) = box27031_13_gram387_run0 := by decide +kernel

private theorem box27031_13_gram387_run : box27031_13_gram385_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974) = box27031_13_gram387_run0 :=
  box27031_13_gram387_run0_eq

def box27031_13_gram387 : Tree 12 := .close 4 0x907292a790a4a974
private theorem box27031_13_gram387_checked : box27031_13_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram387_run (by decide +kernel)

def box27031_13_gram385 : Tree 12 := .split 2 0xa270a430 4 7 (-186300274118918) box27031_13_gram386 box27031_13_gram387
private theorem box27031_13_gram385_checked : box27031_13_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram384_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram385_run box27031_13_gram385_left_eq box27031_13_gram385_right_eq box27031_13_gram386_checked box27031_13_gram387_checked

private def box27031_13_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram384_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a270a450a430))).map Grid.toRows)
private def box27031_13_gram388_run0 : Option (Grid 12) := box27031_13_gram388_run0Rows.map Grid.ofRows
private theorem box27031_13_gram388_run0_eq : (box27031_13_gram384_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a270a450a430)) = box27031_13_gram388_run0 := by decide +kernel

private theorem box27031_13_gram388_run : box27031_13_gram384_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a270a450a430) = box27031_13_gram388_run0 :=
  box27031_13_gram388_run0_eq

def box27031_13_gram388 : Tree 12 := .close 11 0xa42042a992a4a974a05474a054a042a0a270a450a430
private theorem box27031_13_gram388_checked : box27031_13_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram384_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram388_run (by decide +kernel)

def box27031_13_gram384 : Tree 12 := .split 12 0x541050a4541050a4541050a49041541050a49174713073a0 0 10 (47173649805494) box27031_13_gram385 box27031_13_gram388
private theorem box27031_13_gram384_checked : box27031_13_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram378_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram384_run box27031_13_gram384_left_eq box27031_13_gram384_right_eq box27031_13_gram385_checked box27031_13_gram388_checked

def box27031_13_gram378 : Tree 12 := .split 3 0x54a1a140a497 0 7 (60335683466179) box27031_13_gram379 box27031_13_gram384
private theorem box27031_13_gram378_checked : box27031_13_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram377_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram378_run box27031_13_gram378_left_eq box27031_13_gram378_right_eq box27031_13_gram379_checked box27031_13_gram384_checked

private theorem box27031_13_gram389_run : box27031_13_gram377_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram377_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram377_right

private def box27031_13_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram377_right 0 0 0 7 (60335683466179) false).map Grid.toRows)
private def box27031_13_gram389_left : Option (Grid 12) := box27031_13_gram389_leftRows.map Grid.ofRows
private theorem box27031_13_gram389_left_eq : splitChild? row27031Orientation.signs box27031_13_gram377_right 0 0 0 7 (60335683466179) false = box27031_13_gram389_left := by decide +kernel

private def box27031_13_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram377_right 0 0 0 7 (60335683466179) true).map Grid.toRows)
private def box27031_13_gram389_right : Option (Grid 12) := box27031_13_gram389_rightRows.map Grid.ofRows
private theorem box27031_13_gram389_right_eq : splitChild? row27031Orientation.signs box27031_13_gram377_right 0 0 0 7 (60335683466179) true = box27031_13_gram389_right := by decide +kernel

private def box27031_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram389_left.bind (run row27031Orientation.signs 15 0x321021303210213032102130321090412130917490723270734071407130))).map Grid.toRows)
private def box27031_13_gram390_run0 : Option (Grid 12) := box27031_13_gram390_run0Rows.map Grid.ofRows
private theorem box27031_13_gram390_run0_eq : (box27031_13_gram389_left.bind (run row27031Orientation.signs 15 0x321021303210213032102130321090412130917490723270734071407130)) = box27031_13_gram390_run0 := by decide +kernel

private theorem box27031_13_gram390_run : box27031_13_gram389_left.bind (run row27031Orientation.signs 15 0x321021303210213032102130321090412130917490723270734071407130) = box27031_13_gram390_run0 :=
  box27031_13_gram390_run0_eq

private def box27031_13_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram390_run0 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram390_left : Option (Grid 12) := box27031_13_gram390_leftRows.map Grid.ofRows
private theorem box27031_13_gram390_left_eq : splitChild? row27031Orientation.signs box27031_13_gram390_run0 0 0 0 10 (47173649805494) false = box27031_13_gram390_left := by decide +kernel

private def box27031_13_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram390_run0 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram390_right : Option (Grid 12) := box27031_13_gram390_rightRows.map Grid.ofRows
private theorem box27031_13_gram390_right_eq : splitChild? row27031Orientation.signs box27031_13_gram390_run0 0 0 0 10 (47173649805494) true = box27031_13_gram390_right := by decide +kernel

private theorem box27031_13_gram391_run : box27031_13_gram390_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram390_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram390_left

private def box27031_13_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram390_left 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram391_left : Option (Grid 12) := box27031_13_gram391_leftRows.map Grid.ofRows
private theorem box27031_13_gram391_left_eq : splitChild? row27031Orientation.signs box27031_13_gram390_left 0 0 4 7 (-140980850685607) false = box27031_13_gram391_left := by decide +kernel

private def box27031_13_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram390_left 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram391_right : Option (Grid 12) := box27031_13_gram391_rightRows.map Grid.ofRows
private theorem box27031_13_gram391_right_eq : splitChild? row27031Orientation.signs box27031_13_gram390_left 0 0 4 7 (-140980850685607) true = box27031_13_gram391_right := by decide +kernel

private def box27031_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram391_left.bind (run row27031Orientation.signs 9 0x40a7a497709490749041a940a4979174a470))).map Grid.toRows)
private def box27031_13_gram392_run0 : Option (Grid 12) := box27031_13_gram392_run0Rows.map Grid.ofRows
private theorem box27031_13_gram392_run0_eq : (box27031_13_gram391_left.bind (run row27031Orientation.signs 9 0x40a7a497709490749041a940a4979174a470)) = box27031_13_gram392_run0 := by decide +kernel

private theorem box27031_13_gram392_run : box27031_13_gram391_left.bind (run row27031Orientation.signs 9 0x40a7a497709490749041a940a4979174a470) = box27031_13_gram392_run0 :=
  box27031_13_gram392_run0_eq

def box27031_13_gram392 : Tree 12 := .close 9 0x40a7a497709490749041a940a4979174a470
private theorem box27031_13_gram392_checked : box27031_13_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram391_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram392_run (by decide +kernel)

private def box27031_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram391_right.bind (run row27031Orientation.signs 11 0x429792a44231a9709270213090a4a974a47032707340))).map Grid.toRows)
private def box27031_13_gram393_run0 : Option (Grid 12) := box27031_13_gram393_run0Rows.map Grid.ofRows
private theorem box27031_13_gram393_run0_eq : (box27031_13_gram391_right.bind (run row27031Orientation.signs 11 0x429792a44231a9709270213090a4a974a47032707340)) = box27031_13_gram393_run0 := by decide +kernel

private theorem box27031_13_gram393_run : box27031_13_gram391_right.bind (run row27031Orientation.signs 11 0x429792a44231a9709270213090a4a974a47032707340) = box27031_13_gram393_run0 :=
  box27031_13_gram393_run0_eq

def box27031_13_gram393 : Tree 12 := .close 11 0x429792a44231a9709270213090a4a974a47032707340
private theorem box27031_13_gram393_checked : box27031_13_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram391_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram393_run (by decide +kernel)

def box27031_13_gram391 : Tree 12 := .split 0 0x0 4 7 (-140980850685607) box27031_13_gram392 box27031_13_gram393
private theorem box27031_13_gram391_checked : box27031_13_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram390_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram391_run box27031_13_gram391_left_eq box27031_13_gram391_right_eq box27031_13_gram392_checked box27031_13_gram393_checked

private def box27031_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram390_right.bind (run row27031Orientation.signs 2 0x4231a230))).map Grid.toRows)
private def box27031_13_gram394_run0 : Option (Grid 12) := box27031_13_gram394_run0Rows.map Grid.ofRows
private theorem box27031_13_gram394_run0_eq : (box27031_13_gram390_right.bind (run row27031Orientation.signs 2 0x4231a230)) = box27031_13_gram394_run0 := by decide +kernel

private theorem box27031_13_gram394_run : box27031_13_gram390_right.bind (run row27031Orientation.signs 2 0x4231a230) = box27031_13_gram394_run0 :=
  box27031_13_gram394_run0_eq

private def box27031_13_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram394_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram394_left : Option (Grid 12) := box27031_13_gram394_leftRows.map Grid.ofRows
private theorem box27031_13_gram394_left_eq : splitChild? row27031Orientation.signs box27031_13_gram394_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram394_left := by decide +kernel

private def box27031_13_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram394_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram394_right : Option (Grid 12) := box27031_13_gram394_rightRows.map Grid.ofRows
private theorem box27031_13_gram394_right_eq : splitChild? row27031Orientation.signs box27031_13_gram394_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram394_right := by decide +kernel

private def box27031_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram394_left.bind (run row27031Orientation.signs 15 0x32404297329793a492a493a0a970a34092a7a49790a4a974a47042707340))).map Grid.toRows)
private def box27031_13_gram395_run0 : Option (Grid 12) := box27031_13_gram395_run0Rows.map Grid.ofRows
private theorem box27031_13_gram395_run0_eq : (box27031_13_gram394_left.bind (run row27031Orientation.signs 15 0x32404297329793a492a493a0a970a34092a7a49790a4a974a47042707340)) = box27031_13_gram395_run0 := by decide +kernel

private theorem box27031_13_gram395_run : box27031_13_gram394_left.bind (run row27031Orientation.signs 15 0x32404297329793a492a493a0a970a34092a7a49790a4a974a47042707340) = box27031_13_gram395_run0 :=
  box27031_13_gram395_run0_eq

def box27031_13_gram395 : Tree 12 := .close 15 0x32404297329793a492a493a0a970a34092a7a49790a4a974a47042707340
private theorem box27031_13_gram395_checked : box27031_13_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram395_run (by decide +kernel)

private def box27031_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram394_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14050a45471a4707140))).map Grid.toRows)
private def box27031_13_gram396_run0 : Option (Grid 12) := box27031_13_gram396_run0Rows.map Grid.ofRows
private theorem box27031_13_gram396_run0_eq : (box27031_13_gram394_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14050a45471a4707140)) = box27031_13_gram396_run0 := by decide +kernel

private theorem box27031_13_gram396_run : box27031_13_gram394_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14050a45471a4707140) = box27031_13_gram396_run0 :=
  box27031_13_gram396_run0_eq

def box27031_13_gram396 : Tree 12 := .close 8 0xa051504154a0a14050a45471a4707140
private theorem box27031_13_gram396_checked : box27031_13_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram396_run (by decide +kernel)

def box27031_13_gram394 : Tree 12 := .split 2 0x4231a230 4 7 (-140980850685607) box27031_13_gram395 box27031_13_gram396
private theorem box27031_13_gram394_checked : box27031_13_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram390_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram394_run box27031_13_gram394_left_eq box27031_13_gram394_right_eq box27031_13_gram395_checked box27031_13_gram396_checked

def box27031_13_gram390 : Tree 12 := .split 15 0x321021303210213032102130321090412130917490723270734071407130 0 10 (47173649805494) box27031_13_gram391 box27031_13_gram394
private theorem box27031_13_gram390_checked : box27031_13_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram389_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram390_run box27031_13_gram390_left_eq box27031_13_gram390_right_eq box27031_13_gram391_checked box27031_13_gram394_checked

private def box27031_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram389_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_13_gram397_run0 : Option (Grid 12) := box27031_13_gram397_run0Rows.map Grid.ofRows
private theorem box27031_13_gram397_run0_eq : (box27031_13_gram389_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_13_gram397_run0 := by decide +kernel

private theorem box27031_13_gram397_run : box27031_13_gram389_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_13_gram397_run0 :=
  box27031_13_gram397_run0_eq

private def box27031_13_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram397_run0 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram397_left : Option (Grid 12) := box27031_13_gram397_leftRows.map Grid.ofRows
private theorem box27031_13_gram397_left_eq : splitChild? row27031Orientation.signs box27031_13_gram397_run0 0 0 0 10 (47173649805494) false = box27031_13_gram397_left := by decide +kernel

private def box27031_13_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram397_run0 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram397_right : Option (Grid 12) := box27031_13_gram397_rightRows.map Grid.ofRows
private theorem box27031_13_gram397_right_eq : splitChild? row27031Orientation.signs box27031_13_gram397_run0 0 0 0 10 (47173649805494) true = box27031_13_gram397_right := by decide +kernel

private def box27031_13_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram397_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram398_run0 : Option (Grid 12) := box27031_13_gram398_run0Rows.map Grid.ofRows
private theorem box27031_13_gram398_run0_eq : (box27031_13_gram397_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram398_run0 := by decide +kernel

private theorem box27031_13_gram398_run : box27031_13_gram397_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram398_run0 :=
  box27031_13_gram398_run0_eq

private def box27031_13_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram398_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram398_left : Option (Grid 12) := box27031_13_gram398_leftRows.map Grid.ofRows
private theorem box27031_13_gram398_left_eq : splitChild? row27031Orientation.signs box27031_13_gram398_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram398_left := by decide +kernel

private def box27031_13_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram398_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram398_right : Option (Grid 12) := box27031_13_gram398_rightRows.map Grid.ofRows
private theorem box27031_13_gram398_right_eq : splitChild? row27031Orientation.signs box27031_13_gram398_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram398_right := by decide +kernel

private def box27031_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram398_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram399_run0 : Option (Grid 12) := box27031_13_gram399_run0Rows.map Grid.ofRows
private theorem box27031_13_gram399_run0_eq : (box27031_13_gram398_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470)) = box27031_13_gram399_run0 := by decide +kernel

private theorem box27031_13_gram399_run : box27031_13_gram398_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470) = box27031_13_gram399_run0 :=
  box27031_13_gram399_run0_eq

def box27031_13_gram399 : Tree 12 := .close 8 0x9074907292a0a97092a790a4a974a470
private theorem box27031_13_gram399_checked : box27031_13_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram398_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram399_run (by decide +kernel)

private def box27031_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram398_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram400_run0 : Option (Grid 12) := box27031_13_gram400_run0Rows.map Grid.ofRows
private theorem box27031_13_gram400_run0_eq : (box27031_13_gram398_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_13_gram400_run0 := by decide +kernel

private theorem box27031_13_gram400_run : box27031_13_gram398_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_13_gram400_run0 :=
  box27031_13_gram400_run0_eq

def box27031_13_gram400 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_13_gram400_checked : box27031_13_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram398_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram400_run (by decide +kernel)

def box27031_13_gram398 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram399 box27031_13_gram400
private theorem box27031_13_gram398_checked : box27031_13_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram397_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram398_run box27031_13_gram398_left_eq box27031_13_gram398_right_eq box27031_13_gram399_checked box27031_13_gram400_checked

private def box27031_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram397_right.bind (run row27031Orientation.signs 7 0x429792a7a97442a0a470a270a430))).map Grid.toRows)
private def box27031_13_gram401_run0 : Option (Grid 12) := box27031_13_gram401_run0Rows.map Grid.ofRows
private theorem box27031_13_gram401_run0_eq : (box27031_13_gram397_right.bind (run row27031Orientation.signs 7 0x429792a7a97442a0a470a270a430)) = box27031_13_gram401_run0 := by decide +kernel

private theorem box27031_13_gram401_run : box27031_13_gram397_right.bind (run row27031Orientation.signs 7 0x429792a7a97442a0a470a270a430) = box27031_13_gram401_run0 :=
  box27031_13_gram401_run0_eq

private def box27031_13_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram401_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram401_left : Option (Grid 12) := box27031_13_gram401_leftRows.map Grid.ofRows
private theorem box27031_13_gram401_left_eq : splitChild? row27031Orientation.signs box27031_13_gram401_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram401_left := by decide +kernel

private def box27031_13_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram401_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram401_right : Option (Grid 12) := box27031_13_gram401_rightRows.map Grid.ofRows
private theorem box27031_13_gram401_right_eq : splitChild? row27031Orientation.signs box27031_13_gram401_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram401_right := by decide +kernel

private def box27031_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram401_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270))).map Grid.toRows)
private def box27031_13_gram402_run0 : Option (Grid 12) := box27031_13_gram402_run0Rows.map Grid.ofRows
private theorem box27031_13_gram402_run0_eq : (box27031_13_gram401_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270)) = box27031_13_gram402_run0 := by decide +kernel

private theorem box27031_13_gram402_run : box27031_13_gram401_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270) = box27031_13_gram402_run0 :=
  box27031_13_gram402_run0_eq

def box27031_13_gram402 : Tree 12 := .close 5 0x429792a4a974a4704270
private theorem box27031_13_gram402_checked : box27031_13_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram401_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram402_run (by decide +kernel)

private def box27031_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram401_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974))).map Grid.toRows)
private def box27031_13_gram403_run0 : Option (Grid 12) := box27031_13_gram403_run0Rows.map Grid.ofRows
private theorem box27031_13_gram403_run0_eq : (box27031_13_gram401_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974)) = box27031_13_gram403_run0 := by decide +kernel

private theorem box27031_13_gram403_run : box27031_13_gram401_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974) = box27031_13_gram403_run0 :=
  box27031_13_gram403_run0_eq

def box27031_13_gram403 : Tree 12 := .close 5 0x9074907292a790a4a974
private theorem box27031_13_gram403_checked : box27031_13_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram401_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram403_run (by decide +kernel)

def box27031_13_gram401 : Tree 12 := .split 7 0x429792a7a97442a0a470a270a430 4 7 (-140980850685607) box27031_13_gram402 box27031_13_gram403
private theorem box27031_13_gram401_checked : box27031_13_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram397_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram401_run box27031_13_gram401_left_eq box27031_13_gram401_right_eq box27031_13_gram402_checked box27031_13_gram403_checked

def box27031_13_gram397 : Tree 12 := .split 4 0x9041917471407130 0 10 (47173649805494) box27031_13_gram398 box27031_13_gram401
private theorem box27031_13_gram397_checked : box27031_13_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram389_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram397_run box27031_13_gram397_left_eq box27031_13_gram397_right_eq box27031_13_gram398_checked box27031_13_gram401_checked

def box27031_13_gram389 : Tree 12 := .split 0 0x0 0 7 (60335683466179) box27031_13_gram390 box27031_13_gram397
private theorem box27031_13_gram389_checked : box27031_13_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram377_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram389_run box27031_13_gram389_left_eq box27031_13_gram389_right_eq box27031_13_gram390_checked box27031_13_gram397_checked

def box27031_13_gram377 : Tree 12 := .split 4 0x42a773a0a270a430 4 7 (-163640562402262) box27031_13_gram378 box27031_13_gram389
private theorem box27031_13_gram377_checked : box27031_13_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram355_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram377_run box27031_13_gram377_left_eq box27031_13_gram377_right_eq box27031_13_gram378_checked box27031_13_gram389_checked

def box27031_13_gram355 : Tree 12 := .split 2 0x90727340 0 10 (23888773838124) box27031_13_gram356 box27031_13_gram377
private theorem box27031_13_gram355_checked : box27031_13_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram354_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram355_run box27031_13_gram355_left_eq box27031_13_gram355_right_eq box27031_13_gram356_checked box27031_13_gram377_checked

private theorem box27031_13_gram404_run : box27031_13_gram354_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram354_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram354_right

private def box27031_13_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram354_right 0 0 0 10 (23888773838124) false).map Grid.toRows)
private def box27031_13_gram404_left : Option (Grid 12) := box27031_13_gram404_leftRows.map Grid.ofRows
private theorem box27031_13_gram404_left_eq : splitChild? row27031Orientation.signs box27031_13_gram354_right 0 0 0 10 (23888773838124) false = box27031_13_gram404_left := by decide +kernel

private def box27031_13_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram354_right 0 0 0 10 (23888773838124) true).map Grid.toRows)
private def box27031_13_gram404_right : Option (Grid 12) := box27031_13_gram404_rightRows.map Grid.ofRows
private theorem box27031_13_gram404_right_eq : splitChild? row27031Orientation.signs box27031_13_gram354_right 0 0 0 10 (23888773838124) true = box27031_13_gram404_right := by decide +kernel

private def box27031_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram404_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_13_gram405_run0 : Option (Grid 12) := box27031_13_gram405_run0Rows.map Grid.ofRows
private theorem box27031_13_gram405_run0_eq : (box27031_13_gram404_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_13_gram405_run0 := by decide +kernel

private theorem box27031_13_gram405_run : box27031_13_gram404_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_13_gram405_run0 :=
  box27031_13_gram405_run0_eq

private def box27031_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram405_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram405_left : Option (Grid 12) := box27031_13_gram405_leftRows.map Grid.ofRows
private theorem box27031_13_gram405_left_eq : splitChild? row27031Orientation.signs box27031_13_gram405_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram405_left := by decide +kernel

private def box27031_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram405_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram405_right : Option (Grid 12) := box27031_13_gram405_rightRows.map Grid.ofRows
private theorem box27031_13_gram405_right_eq : splitChild? row27031Orientation.signs box27031_13_gram405_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram405_right := by decide +kernel

private def box27031_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram405_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_13_gram406_run0 : Option (Grid 12) := box27031_13_gram406_run0Rows.map Grid.ofRows
private theorem box27031_13_gram406_run0_eq : (box27031_13_gram405_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_13_gram406_run0 := by decide +kernel

private theorem box27031_13_gram406_run : box27031_13_gram405_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_13_gram406_run0 :=
  box27031_13_gram406_run0_eq

private def box27031_13_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram406_run0 0 0 0 7 (125086555062117) false).map Grid.toRows)
private def box27031_13_gram406_left : Option (Grid 12) := box27031_13_gram406_leftRows.map Grid.ofRows
private theorem box27031_13_gram406_left_eq : splitChild? row27031Orientation.signs box27031_13_gram406_run0 0 0 0 7 (125086555062117) false = box27031_13_gram406_left := by decide +kernel

private def box27031_13_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram406_run0 0 0 0 7 (125086555062117) true).map Grid.toRows)
private def box27031_13_gram406_right : Option (Grid 12) := box27031_13_gram406_rightRows.map Grid.ofRows
private theorem box27031_13_gram406_right_eq : splitChild? row27031Orientation.signs box27031_13_gram406_run0 0 0 0 7 (125086555062117) true = box27031_13_gram406_right := by decide +kernel

private def box27031_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram406_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_13_gram407_run0 : Option (Grid 12) := box27031_13_gram407_run0Rows.map Grid.ofRows
private theorem box27031_13_gram407_run0_eq : (box27031_13_gram406_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_13_gram407_run0 := by decide +kernel

private theorem box27031_13_gram407_run : box27031_13_gram406_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_13_gram407_run0 :=
  box27031_13_gram407_run0_eq

private def box27031_13_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram407_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram407_left : Option (Grid 12) := box27031_13_gram407_leftRows.map Grid.ofRows
private theorem box27031_13_gram407_left_eq : splitChild? row27031Orientation.signs box27031_13_gram407_run0 0 0 0 10 (603897870754) false = box27031_13_gram407_left := by decide +kernel

private def box27031_13_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram407_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram407_right : Option (Grid 12) := box27031_13_gram407_rightRows.map Grid.ofRows
private theorem box27031_13_gram407_right_eq : splitChild? row27031Orientation.signs box27031_13_gram407_run0 0 0 0 10 (603897870754) true = box27031_13_gram407_right := by decide +kernel

private def box27031_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram407_left.bind (run row27031Orientation.signs 4 0x90a742a0a270a430))).map Grid.toRows)
private def box27031_13_gram408_run0 : Option (Grid 12) := box27031_13_gram408_run0Rows.map Grid.ofRows
private theorem box27031_13_gram408_run0_eq : (box27031_13_gram407_left.bind (run row27031Orientation.signs 4 0x90a742a0a270a430)) = box27031_13_gram408_run0 := by decide +kernel

private theorem box27031_13_gram408_run : box27031_13_gram407_left.bind (run row27031Orientation.signs 4 0x90a742a0a270a430) = box27031_13_gram408_run0 :=
  box27031_13_gram408_run0_eq

private def box27031_13_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram408_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram408_left : Option (Grid 12) := box27031_13_gram408_leftRows.map Grid.ofRows
private theorem box27031_13_gram408_left_eq : splitChild? row27031Orientation.signs box27031_13_gram408_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram408_left := by decide +kernel

private def box27031_13_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram408_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram408_right : Option (Grid 12) := box27031_13_gram408_rightRows.map Grid.ofRows
private theorem box27031_13_gram408_right_eq : splitChild? row27031Orientation.signs box27031_13_gram408_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram408_right := by decide +kernel

private def box27031_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram408_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_13_gram409_run0 : Option (Grid 12) := box27031_13_gram409_run0Rows.map Grid.ofRows
private theorem box27031_13_gram409_run0_eq : (box27031_13_gram408_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_13_gram409_run0 := by decide +kernel

private theorem box27031_13_gram409_run : box27031_13_gram408_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_13_gram409_run0 :=
  box27031_13_gram409_run0_eq

def box27031_13_gram409 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_13_gram409_checked : box27031_13_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram408_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram409_run (by decide +kernel)

private def box27031_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram408_right.bind (run row27031Orientation.signs 8 0xa430a4204297a094907292a790a7a974))).map Grid.toRows)
private def box27031_13_gram410_run0 : Option (Grid 12) := box27031_13_gram410_run0Rows.map Grid.ofRows
private theorem box27031_13_gram410_run0_eq : (box27031_13_gram408_right.bind (run row27031Orientation.signs 8 0xa430a4204297a094907292a790a7a974)) = box27031_13_gram410_run0 := by decide +kernel

private theorem box27031_13_gram410_run : box27031_13_gram408_right.bind (run row27031Orientation.signs 8 0xa430a4204297a094907292a790a7a974) = box27031_13_gram410_run0 :=
  box27031_13_gram410_run0_eq

def box27031_13_gram410 : Tree 12 := .close 8 0xa430a4204297a094907292a790a7a974
private theorem box27031_13_gram410_checked : box27031_13_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram408_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram410_run (by decide +kernel)

def box27031_13_gram408 : Tree 12 := .split 4 0x90a742a0a270a430 4 7 (-186300274118918) box27031_13_gram409 box27031_13_gram410
private theorem box27031_13_gram408_checked : box27031_13_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram407_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram408_run box27031_13_gram408_left_eq box27031_13_gram408_right_eq box27031_13_gram409_checked box27031_13_gram410_checked

private def box27031_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram407_right.bind (run row27031Orientation.signs 11 0xa0949072a970924090a490a7a97442a0a470a270a430))).map Grid.toRows)
private def box27031_13_gram411_run0 : Option (Grid 12) := box27031_13_gram411_run0Rows.map Grid.ofRows
private theorem box27031_13_gram411_run0_eq : (box27031_13_gram407_right.bind (run row27031Orientation.signs 11 0xa0949072a970924090a490a7a97442a0a470a270a430)) = box27031_13_gram411_run0 := by decide +kernel

private theorem box27031_13_gram411_run : box27031_13_gram407_right.bind (run row27031Orientation.signs 11 0xa0949072a970924090a490a7a97442a0a470a270a430) = box27031_13_gram411_run0 :=
  box27031_13_gram411_run0_eq

def box27031_13_gram411 : Tree 12 := .close 11 0xa0949072a970924090a490a7a97442a0a470a270a430
private theorem box27031_13_gram411_checked : box27031_13_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram407_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram411_run (by decide +kernel)

def box27031_13_gram407 : Tree 12 := .split 1 0x9072 0 10 (603897870754) box27031_13_gram408 box27031_13_gram411
private theorem box27031_13_gram407_checked : box27031_13_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram406_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram407_run box27031_13_gram407_left_eq box27031_13_gram407_right_eq box27031_13_gram408_checked box27031_13_gram411_checked

private def box27031_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram406_right.bind (run row27031Orientation.signs 25 0xa094907292a09240907242a0924090a4a974a27373a042a03270a340a27370a2a470a2703270a340734070a2907173a0a470))).map Grid.toRows)
private def box27031_13_gram412_run0 : Option (Grid 12) := box27031_13_gram412_run0Rows.map Grid.ofRows
private theorem box27031_13_gram412_run0_eq : (box27031_13_gram406_right.bind (run row27031Orientation.signs 25 0xa094907292a09240907242a0924090a4a974a27373a042a03270a340a27370a2a470a2703270a340734070a2907173a0a470)) = box27031_13_gram412_run0 := by decide +kernel

private theorem box27031_13_gram412_run : box27031_13_gram406_right.bind (run row27031Orientation.signs 25 0xa094907292a09240907242a0924090a4a974a27373a042a03270a340a27370a2a470a2703270a340734070a2907173a0a470) = box27031_13_gram412_run0 :=
  box27031_13_gram412_run0_eq

def box27031_13_gram412 : Tree 12 := .close 25 0xa094907292a09240907242a0924090a4a974a27373a042a03270a340a27370a2a470a2703270a340734070a2907173a0a470
private theorem box27031_13_gram412_checked : box27031_13_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram406_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram412_run (by decide +kernel)

def box27031_13_gram406 : Tree 12 := .split 5 0x917442a7a49771947140 0 7 (125086555062117) box27031_13_gram407 box27031_13_gram412
private theorem box27031_13_gram406_checked : box27031_13_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram405_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram406_run box27031_13_gram406_left_eq box27031_13_gram406_right_eq box27031_13_gram407_checked box27031_13_gram412_checked

private theorem box27031_13_gram413_run : box27031_13_gram405_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram405_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram405_right

private def box27031_13_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram405_right 0 0 0 7 (125086555062117) false).map Grid.toRows)
private def box27031_13_gram413_left : Option (Grid 12) := box27031_13_gram413_leftRows.map Grid.ofRows
private theorem box27031_13_gram413_left_eq : splitChild? row27031Orientation.signs box27031_13_gram405_right 0 0 0 7 (125086555062117) false = box27031_13_gram413_left := by decide +kernel

private def box27031_13_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram405_right 0 0 0 7 (125086555062117) true).map Grid.toRows)
private def box27031_13_gram413_right : Option (Grid 12) := box27031_13_gram413_rightRows.map Grid.ofRows
private theorem box27031_13_gram413_right_eq : splitChild? row27031Orientation.signs box27031_13_gram405_right 0 0 0 7 (125086555062117) true = box27031_13_gram413_right := by decide +kernel

private def box27031_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram413_left.bind (run row27031Orientation.signs 3 0x917471307340))).map Grid.toRows)
private def box27031_13_gram414_run0 : Option (Grid 12) := box27031_13_gram414_run0Rows.map Grid.ofRows
private theorem box27031_13_gram414_run0_eq : (box27031_13_gram413_left.bind (run row27031Orientation.signs 3 0x917471307340)) = box27031_13_gram414_run0 := by decide +kernel

private theorem box27031_13_gram414_run : box27031_13_gram413_left.bind (run row27031Orientation.signs 3 0x917471307340) = box27031_13_gram414_run0 :=
  box27031_13_gram414_run0_eq

private def box27031_13_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram414_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram414_left : Option (Grid 12) := box27031_13_gram414_leftRows.map Grid.ofRows
private theorem box27031_13_gram414_left_eq : splitChild? row27031Orientation.signs box27031_13_gram414_run0 0 0 0 10 (603897870754) false = box27031_13_gram414_left := by decide +kernel

private def box27031_13_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram414_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram414_right : Option (Grid 12) := box27031_13_gram414_rightRows.map Grid.ofRows
private theorem box27031_13_gram414_right_eq : splitChild? row27031Orientation.signs box27031_13_gram414_run0 0 0 0 10 (603897870754) true = box27031_13_gram414_right := by decide +kernel

private def box27031_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram414_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram415_run0 : Option (Grid 12) := box27031_13_gram415_run0Rows.map Grid.ofRows
private theorem box27031_13_gram415_run0_eq : (box27031_13_gram414_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram415_run0 := by decide +kernel

private theorem box27031_13_gram415_run : box27031_13_gram414_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram415_run0 :=
  box27031_13_gram415_run0_eq

private def box27031_13_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram415_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram415_left : Option (Grid 12) := box27031_13_gram415_leftRows.map Grid.ofRows
private theorem box27031_13_gram415_left_eq : splitChild? row27031Orientation.signs box27031_13_gram415_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram415_left := by decide +kernel

private def box27031_13_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram415_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram415_right : Option (Grid 12) := box27031_13_gram415_rightRows.map Grid.ofRows
private theorem box27031_13_gram415_right_eq : splitChild? row27031Orientation.signs box27031_13_gram415_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram415_right := by decide +kernel

private def box27031_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram415_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140))).map Grid.toRows)
private def box27031_13_gram416_run0 : Option (Grid 12) := box27031_13_gram416_run0Rows.map Grid.ofRows
private theorem box27031_13_gram416_run0_eq : (box27031_13_gram415_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140)) = box27031_13_gram416_run0 := by decide +kernel

private theorem box27031_13_gram416_run : box27031_13_gram415_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140) = box27031_13_gram416_run0 :=
  box27031_13_gram416_run0_eq

def box27031_13_gram416 : Tree 12 := .close 9 0x90749072924090a4a974907142a0a4707140
private theorem box27031_13_gram416_checked : box27031_13_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram415_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram416_run (by decide +kernel)

private def box27031_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram415_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140))).map Grid.toRows)
private def box27031_13_gram417_run0 : Option (Grid 12) := box27031_13_gram417_run0Rows.map Grid.ofRows
private theorem box27031_13_gram417_run0_eq : (box27031_13_gram415_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140)) = box27031_13_gram417_run0 := by decide +kernel

private theorem box27031_13_gram417_run : box27031_13_gram415_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140) = box27031_13_gram417_run0 :=
  box27031_13_gram417_run0_eq

def box27031_13_gram417 : Tree 12 := .close 9 0x9074907292a0a97090a4a9749071a4707140
private theorem box27031_13_gram417_checked : box27031_13_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram415_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram417_run (by decide +kernel)

def box27031_13_gram415 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram416 box27031_13_gram417
private theorem box27031_13_gram415_checked : box27031_13_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram414_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram415_run box27031_13_gram415_left_eq box27031_13_gram415_right_eq box27031_13_gram416_checked box27031_13_gram417_checked

private def box27031_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram414_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram418_run0 : Option (Grid 12) := box27031_13_gram418_run0Rows.map Grid.ofRows
private theorem box27031_13_gram418_run0_eq : (box27031_13_gram414_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram418_run0 := by decide +kernel

private theorem box27031_13_gram418_run : box27031_13_gram414_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram418_run0 :=
  box27031_13_gram418_run0_eq

private def box27031_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram418_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram418_left : Option (Grid 12) := box27031_13_gram418_leftRows.map Grid.ofRows
private theorem box27031_13_gram418_left_eq : splitChild? row27031Orientation.signs box27031_13_gram418_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram418_left := by decide +kernel

private def box27031_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram418_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram418_right : Option (Grid 12) := box27031_13_gram418_rightRows.map Grid.ofRows
private theorem box27031_13_gram418_right_eq : splitChild? row27031Orientation.signs box27031_13_gram418_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram418_right := by decide +kernel

private def box27031_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram418_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_13_gram419_run0 : Option (Grid 12) := box27031_13_gram419_run0Rows.map Grid.ofRows
private theorem box27031_13_gram419_run0_eq : (box27031_13_gram418_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_13_gram419_run0 := by decide +kernel

private theorem box27031_13_gram419_run : box27031_13_gram418_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_13_gram419_run0 :=
  box27031_13_gram419_run0_eq

def box27031_13_gram419 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_13_gram419_checked : box27031_13_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram418_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram419_run (by decide +kernel)

private def box27031_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram418_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_13_gram420_run0 : Option (Grid 12) := box27031_13_gram420_run0Rows.map Grid.ofRows
private theorem box27031_13_gram420_run0_eq : (box27031_13_gram418_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_13_gram420_run0 := by decide +kernel

private theorem box27031_13_gram420_run : box27031_13_gram418_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_13_gram420_run0 :=
  box27031_13_gram420_run0_eq

def box27031_13_gram420 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_13_gram420_checked : box27031_13_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram418_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram420_run (by decide +kernel)

def box27031_13_gram418 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram419 box27031_13_gram420
private theorem box27031_13_gram418_checked : box27031_13_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram414_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram418_run box27031_13_gram418_left_eq box27031_13_gram418_right_eq box27031_13_gram419_checked box27031_13_gram420_checked

def box27031_13_gram414 : Tree 12 := .split 3 0x917471307340 0 10 (603897870754) box27031_13_gram415 box27031_13_gram418
private theorem box27031_13_gram414_checked : box27031_13_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram413_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram414_run box27031_13_gram414_left_eq box27031_13_gram414_right_eq box27031_13_gram415_checked box27031_13_gram418_checked

private def box27031_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram413_right.bind (run row27031Orientation.signs 5 0x90a7a974a470427070a2))).map Grid.toRows)
private def box27031_13_gram421_run0 : Option (Grid 12) := box27031_13_gram421_run0Rows.map Grid.ofRows
private theorem box27031_13_gram421_run0_eq : (box27031_13_gram413_right.bind (run row27031Orientation.signs 5 0x90a7a974a470427070a2)) = box27031_13_gram421_run0 := by decide +kernel

private theorem box27031_13_gram421_run : box27031_13_gram413_right.bind (run row27031Orientation.signs 5 0x90a7a974a470427070a2) = box27031_13_gram421_run0 :=
  box27031_13_gram421_run0_eq

private def box27031_13_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram421_run0 0 0 0 10 (603897870754) false).map Grid.toRows)
private def box27031_13_gram421_left : Option (Grid 12) := box27031_13_gram421_leftRows.map Grid.ofRows
private theorem box27031_13_gram421_left_eq : splitChild? row27031Orientation.signs box27031_13_gram421_run0 0 0 0 10 (603897870754) false = box27031_13_gram421_left := by decide +kernel

private def box27031_13_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram421_run0 0 0 0 10 (603897870754) true).map Grid.toRows)
private def box27031_13_gram421_right : Option (Grid 12) := box27031_13_gram421_rightRows.map Grid.ofRows
private theorem box27031_13_gram421_right_eq : splitChild? row27031Orientation.signs box27031_13_gram421_run0 0 0 0 10 (603897870754) true = box27031_13_gram421_right := by decide +kernel

private def box27031_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram421_left.bind (run row27031Orientation.signs 3 0x907270a2a270))).map Grid.toRows)
private def box27031_13_gram422_run0 : Option (Grid 12) := box27031_13_gram422_run0Rows.map Grid.ofRows
private theorem box27031_13_gram422_run0_eq : (box27031_13_gram421_left.bind (run row27031Orientation.signs 3 0x907270a2a270)) = box27031_13_gram422_run0 := by decide +kernel

private theorem box27031_13_gram422_run : box27031_13_gram421_left.bind (run row27031Orientation.signs 3 0x907270a2a270) = box27031_13_gram422_run0 :=
  box27031_13_gram422_run0_eq

private def box27031_13_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram422_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram422_left : Option (Grid 12) := box27031_13_gram422_leftRows.map Grid.ofRows
private theorem box27031_13_gram422_left_eq : splitChild? row27031Orientation.signs box27031_13_gram422_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram422_left := by decide +kernel

private def box27031_13_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram422_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram422_right : Option (Grid 12) := box27031_13_gram422_rightRows.map Grid.ofRows
private theorem box27031_13_gram422_right_eq : splitChild? row27031Orientation.signs box27031_13_gram422_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram422_right := by decide +kernel

private def box27031_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram422_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram423_run0 : Option (Grid 12) := box27031_13_gram423_run0Rows.map Grid.ofRows
private theorem box27031_13_gram423_run0_eq : (box27031_13_gram422_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470)) = box27031_13_gram423_run0 := by decide +kernel

private theorem box27031_13_gram423_run : box27031_13_gram422_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470) = box27031_13_gram423_run0 :=
  box27031_13_gram423_run0_eq

def box27031_13_gram423 : Tree 12 := .close 7 0x9074907292a092a790a4a974a470
private theorem box27031_13_gram423_checked : box27031_13_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram422_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram423_run (by decide +kernel)

private def box27031_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram422_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_13_gram424_run0 : Option (Grid 12) := box27031_13_gram424_run0Rows.map Grid.ofRows
private theorem box27031_13_gram424_run0_eq : (box27031_13_gram422_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470)) = box27031_13_gram424_run0 := by decide +kernel

private theorem box27031_13_gram424_run : box27031_13_gram422_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470) = box27031_13_gram424_run0 :=
  box27031_13_gram424_run0_eq

def box27031_13_gram424 : Tree 12 := .close 6 0x7420429792a7a97442a0a470
private theorem box27031_13_gram424_checked : box27031_13_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram422_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram424_run (by decide +kernel)

def box27031_13_gram422 : Tree 12 := .split 3 0x907270a2a270 4 7 (-140980850685607) box27031_13_gram423 box27031_13_gram424
private theorem box27031_13_gram422_checked : box27031_13_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram421_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram422_run box27031_13_gram422_left_eq box27031_13_gram422_right_eq box27031_13_gram423_checked box27031_13_gram424_checked

private def box27031_13_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram421_right.bind (run row27031Orientation.signs 13 0x907292a0a970a270907470a2907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_13_gram425_run0 : Option (Grid 12) := box27031_13_gram425_run0Rows.map Grid.ofRows
private theorem box27031_13_gram425_run0_eq : (box27031_13_gram421_right.bind (run row27031Orientation.signs 13 0x907292a0a970a270907470a2907292a790a4a974a470a270a430)) = box27031_13_gram425_run0 := by decide +kernel

private theorem box27031_13_gram425_run : box27031_13_gram421_right.bind (run row27031Orientation.signs 13 0x907292a0a970a270907470a2907292a790a4a974a470a270a430) = box27031_13_gram425_run0 :=
  box27031_13_gram425_run0_eq

def box27031_13_gram425 : Tree 12 := .close 13 0x907292a0a970a270907470a2907292a790a4a974a470a270a430
private theorem box27031_13_gram425_checked : box27031_13_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram421_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram425_run (by decide +kernel)

def box27031_13_gram421 : Tree 12 := .split 5 0x90a7a974a470427070a2 0 10 (603897870754) box27031_13_gram422 box27031_13_gram425
private theorem box27031_13_gram421_checked : box27031_13_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram413_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram421_run box27031_13_gram421_left_eq box27031_13_gram421_right_eq box27031_13_gram422_checked box27031_13_gram425_checked

def box27031_13_gram413 : Tree 12 := .split 0 0x0 0 7 (125086555062117) box27031_13_gram414 box27031_13_gram421
private theorem box27031_13_gram413_checked : box27031_13_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram405_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram413_run box27031_13_gram413_left_eq box27031_13_gram413_right_eq box27031_13_gram414_checked box27031_13_gram421_checked

def box27031_13_gram405 : Tree 12 := .split 2 0x73a0a430 4 7 (-163640562402262) box27031_13_gram406 box27031_13_gram413
private theorem box27031_13_gram405_checked : box27031_13_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram404_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram405_run box27031_13_gram405_left_eq box27031_13_gram405_right_eq box27031_13_gram406_checked box27031_13_gram413_checked

private def box27031_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram404_right.bind (run row27031Orientation.signs 8 0x90a73270734070a273a0a470a430a230))).map Grid.toRows)
private def box27031_13_gram426_run0 : Option (Grid 12) := box27031_13_gram426_run0Rows.map Grid.ofRows
private theorem box27031_13_gram426_run0_eq : (box27031_13_gram404_right.bind (run row27031Orientation.signs 8 0x90a73270734070a273a0a470a430a230)) = box27031_13_gram426_run0 := by decide +kernel

private theorem box27031_13_gram426_run : box27031_13_gram404_right.bind (run row27031Orientation.signs 8 0x90a73270734070a273a0a470a430a230) = box27031_13_gram426_run0 :=
  box27031_13_gram426_run0_eq

private def box27031_13_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram426_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram426_left : Option (Grid 12) := box27031_13_gram426_leftRows.map Grid.ofRows
private theorem box27031_13_gram426_left_eq : splitChild? row27031Orientation.signs box27031_13_gram426_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram426_left := by decide +kernel

private def box27031_13_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram426_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram426_right : Option (Grid 12) := box27031_13_gram426_rightRows.map Grid.ofRows
private theorem box27031_13_gram426_right_eq : splitChild? row27031Orientation.signs box27031_13_gram426_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram426_right := by decide +kernel

private def box27031_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram426_left.bind (run row27031Orientation.signs 12 0xa420429792a3a27393a0a34090a4a974a043a47032707340))).map Grid.toRows)
private def box27031_13_gram427_run0 : Option (Grid 12) := box27031_13_gram427_run0Rows.map Grid.ofRows
private theorem box27031_13_gram427_run0_eq : (box27031_13_gram426_left.bind (run row27031Orientation.signs 12 0xa420429792a3a27393a0a34090a4a974a043a47032707340)) = box27031_13_gram427_run0 := by decide +kernel

private theorem box27031_13_gram427_run : box27031_13_gram426_left.bind (run row27031Orientation.signs 12 0xa420429792a3a27393a0a34090a4a974a043a47032707340) = box27031_13_gram427_run0 :=
  box27031_13_gram427_run0_eq

def box27031_13_gram427 : Tree 12 := .close 12 0xa420429792a3a27393a0a34090a4a974a043a47032707340
private theorem box27031_13_gram427_checked : box27031_13_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram426_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram427_run (by decide +kernel)

private theorem box27031_13_gram428_run : box27031_13_gram426_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram426_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram426_right

private def box27031_13_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram426_right 0 0 0 10 (47173649805494) false).map Grid.toRows)
private def box27031_13_gram428_left : Option (Grid 12) := box27031_13_gram428_leftRows.map Grid.ofRows
private theorem box27031_13_gram428_left_eq : splitChild? row27031Orientation.signs box27031_13_gram426_right 0 0 0 10 (47173649805494) false = box27031_13_gram428_left := by decide +kernel

private def box27031_13_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram426_right 0 0 0 10 (47173649805494) true).map Grid.toRows)
private def box27031_13_gram428_right : Option (Grid 12) := box27031_13_gram428_rightRows.map Grid.ofRows
private theorem box27031_13_gram428_right_eq : splitChild? row27031Orientation.signs box27031_13_gram426_right 0 0 0 10 (47173649805494) true = box27031_13_gram428_right := by decide +kernel

private def box27031_13_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram428_left.bind (run row27031Orientation.signs 13 0x90a4a9744231a470a2704270213090a7a97470a232a0a270a430))).map Grid.toRows)
private def box27031_13_gram429_run0 : Option (Grid 12) := box27031_13_gram429_run0Rows.map Grid.ofRows
private theorem box27031_13_gram429_run0_eq : (box27031_13_gram428_left.bind (run row27031Orientation.signs 13 0x90a4a9744231a470a2704270213090a7a97470a232a0a270a430)) = box27031_13_gram429_run0 := by decide +kernel

private theorem box27031_13_gram429_run : box27031_13_gram428_left.bind (run row27031Orientation.signs 13 0x90a4a9744231a470a2704270213090a7a97470a232a0a270a430) = box27031_13_gram429_run0 :=
  box27031_13_gram429_run0_eq

private def box27031_13_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram429_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram429_left : Option (Grid 12) := box27031_13_gram429_leftRows.map Grid.ofRows
private theorem box27031_13_gram429_left_eq : splitChild? row27031Orientation.signs box27031_13_gram429_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram429_left := by decide +kernel

private def box27031_13_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram429_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram429_right : Option (Grid 12) := box27031_13_gram429_rightRows.map Grid.ofRows
private theorem box27031_13_gram429_right_eq : splitChild? row27031Orientation.signs box27031_13_gram429_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram429_right := by decide +kernel

private def box27031_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram429_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram430_run0 : Option (Grid 12) := box27031_13_gram430_run0Rows.map Grid.ofRows
private theorem box27031_13_gram430_run0_eq : (box27031_13_gram429_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470)) = box27031_13_gram430_run0 := by decide +kernel

private theorem box27031_13_gram430_run : box27031_13_gram429_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470) = box27031_13_gram430_run0 :=
  box27031_13_gram430_run0_eq

def box27031_13_gram430 : Tree 12 := .close 5 0x907292a790a4a974a470
private theorem box27031_13_gram430_checked : box27031_13_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram429_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram430_run (by decide +kernel)

private def box27031_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram429_right.bind (run row27031Orientation.signs 4 0x9072924090744270))).map Grid.toRows)
private def box27031_13_gram431_run0 : Option (Grid 12) := box27031_13_gram431_run0Rows.map Grid.ofRows
private theorem box27031_13_gram431_run0_eq : (box27031_13_gram429_right.bind (run row27031Orientation.signs 4 0x9072924090744270)) = box27031_13_gram431_run0 := by decide +kernel

private theorem box27031_13_gram431_run : box27031_13_gram429_right.bind (run row27031Orientation.signs 4 0x9072924090744270) = box27031_13_gram431_run0 :=
  box27031_13_gram431_run0_eq

def box27031_13_gram431 : Tree 12 := .close 4 0x9072924090744270
private theorem box27031_13_gram431_checked : box27031_13_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram429_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram431_run (by decide +kernel)

def box27031_13_gram429 : Tree 12 := .split 13 0x90a4a9744231a470a2704270213090a7a97470a232a0a270a430 4 7 (-140980850685607) box27031_13_gram430 box27031_13_gram431
private theorem box27031_13_gram429_checked : box27031_13_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram428_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram429_run box27031_13_gram429_left_eq box27031_13_gram429_right_eq box27031_13_gram430_checked box27031_13_gram431_checked

private def box27031_13_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram428_right.bind (run row27031Orientation.signs 13 0x709470a2907292a790a4a974a27370a273a032a0a470a340a430))).map Grid.toRows)
private def box27031_13_gram432_run0 : Option (Grid 12) := box27031_13_gram432_run0Rows.map Grid.ofRows
private theorem box27031_13_gram432_run0_eq : (box27031_13_gram428_right.bind (run row27031Orientation.signs 13 0x709470a2907292a790a4a974a27370a273a032a0a470a340a430)) = box27031_13_gram432_run0 := by decide +kernel

private theorem box27031_13_gram432_run : box27031_13_gram428_right.bind (run row27031Orientation.signs 13 0x709470a2907292a790a4a974a27370a273a032a0a470a340a430) = box27031_13_gram432_run0 :=
  box27031_13_gram432_run0_eq

def box27031_13_gram432 : Tree 12 := .close 13 0x709470a2907292a790a4a974a27370a273a032a0a470a340a430
private theorem box27031_13_gram432_checked : box27031_13_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram428_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram432_run (by decide +kernel)

def box27031_13_gram428 : Tree 12 := .split 0 0x0 0 10 (47173649805494) box27031_13_gram429 box27031_13_gram432
private theorem box27031_13_gram428_checked : box27031_13_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram426_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram428_run box27031_13_gram428_left_eq box27031_13_gram428_right_eq box27031_13_gram429_checked box27031_13_gram432_checked

def box27031_13_gram426 : Tree 12 := .split 8 0x90a73270734070a273a0a470a430a230 4 7 (-163640562402262) box27031_13_gram427 box27031_13_gram428
private theorem box27031_13_gram426_checked : box27031_13_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram404_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram426_run box27031_13_gram426_left_eq box27031_13_gram426_right_eq box27031_13_gram427_checked box27031_13_gram428_checked

def box27031_13_gram404 : Tree 12 := .split 0 0x0 0 10 (23888773838124) box27031_13_gram405 box27031_13_gram426
private theorem box27031_13_gram404_checked : box27031_13_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram354_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram404_run box27031_13_gram404_left_eq box27031_13_gram404_right_eq box27031_13_gram405_checked box27031_13_gram426_checked

def box27031_13_gram354 : Tree 12 := .split 1 0xa497 0 7 (92989074830030) box27031_13_gram355 box27031_13_gram404
theorem box27031_13_gram354_checked : box27031_13_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram353_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram354_run box27031_13_gram354_left_eq box27031_13_gram354_right_eq box27031_13_gram355_checked box27031_13_gram404_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
