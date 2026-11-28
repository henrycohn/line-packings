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
private def box27031_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram207_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram208_run0 : Option (Grid 12) := box27031_13_gram208_run0Rows.map Grid.ofRows
private theorem box27031_13_gram208_run0_eq : (box27031_13_gram207_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram208_run0 := by decide +kernel

private theorem box27031_13_gram208_run : box27031_13_gram207_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram208_run0 :=
  box27031_13_gram208_run0_eq

private def box27031_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram208_run0 0 0 0 10 (-69250730031355) false).map Grid.toRows)
private def box27031_13_gram208_left : Option (Grid 12) := box27031_13_gram208_leftRows.map Grid.ofRows
private theorem box27031_13_gram208_left_eq : splitChild? row27031Orientation.signs box27031_13_gram208_run0 0 0 0 10 (-69250730031355) false = box27031_13_gram208_left := by decide +kernel

private def box27031_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram208_run0 0 0 0 10 (-69250730031355) true).map Grid.toRows)
private def box27031_13_gram208_right : Option (Grid 12) := box27031_13_gram208_rightRows.map Grid.ofRows
private theorem box27031_13_gram208_right_eq : splitChild? row27031Orientation.signs box27031_13_gram208_run0 0 0 0 10 (-69250730031355) true = box27031_13_gram208_right := by decide +kernel

private theorem box27031_13_gram209_run : box27031_13_gram208_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram208_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram208_left

private def box27031_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram208_left 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27031_13_gram209_left : Option (Grid 12) := box27031_13_gram209_leftRows.map Grid.ofRows
private theorem box27031_13_gram209_left_eq : splitChild? row27031Orientation.signs box27031_13_gram208_left 0 0 0 7 (163640562402261) false = box27031_13_gram209_left := by decide +kernel

private def box27031_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram208_left 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27031_13_gram209_right : Option (Grid 12) := box27031_13_gram209_rightRows.map Grid.ofRows
private theorem box27031_13_gram209_right_eq : splitChild? row27031Orientation.signs box27031_13_gram208_left 0 0 0 7 (163640562402261) true = box27031_13_gram209_right := by decide +kernel

private theorem box27031_13_gram210_run : box27031_13_gram209_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram209_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram209_left

private def box27031_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram209_left 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram210_left : Option (Grid 12) := box27031_13_gram210_leftRows.map Grid.ofRows
private theorem box27031_13_gram210_left_eq : splitChild? row27031Orientation.signs box27031_13_gram209_left 0 0 4 7 (-163640562402262) false = box27031_13_gram210_left := by decide +kernel

private def box27031_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram209_left 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram210_right : Option (Grid 12) := box27031_13_gram210_rightRows.map Grid.ofRows
private theorem box27031_13_gram210_right_eq : splitChild? row27031Orientation.signs box27031_13_gram209_left 0 0 4 7 (-163640562402262) true = box27031_13_gram210_right := by decide +kernel

private def box27031_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram210_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram211_run0 : Option (Grid 12) := box27031_13_gram211_run0Rows.map Grid.ofRows
private theorem box27031_13_gram211_run0_eq : (box27031_13_gram210_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram211_run0 := by decide +kernel

private theorem box27031_13_gram211_run : box27031_13_gram210_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram211_run0 :=
  box27031_13_gram211_run0_eq

private def box27031_13_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram211_run0 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram211_left : Option (Grid 12) := box27031_13_gram211_leftRows.map Grid.ofRows
private theorem box27031_13_gram211_left_eq : splitChild? row27031Orientation.signs box27031_13_gram211_run0 0 0 0 10 (-92535605998725) false = box27031_13_gram211_left := by decide +kernel

private def box27031_13_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram211_run0 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram211_right : Option (Grid 12) := box27031_13_gram211_rightRows.map Grid.ofRows
private theorem box27031_13_gram211_right_eq : splitChild? row27031Orientation.signs box27031_13_gram211_run0 0 0 0 10 (-92535605998725) true = box27031_13_gram211_right := by decide +kernel

private def box27031_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram211_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_13_gram212_run0 : Option (Grid 12) := box27031_13_gram212_run0Rows.map Grid.ofRows
private theorem box27031_13_gram212_run0_eq : (box27031_13_gram211_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_13_gram212_run0 := by decide +kernel

private theorem box27031_13_gram212_run : box27031_13_gram211_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_13_gram212_run0 :=
  box27031_13_gram212_run0_eq

private def box27031_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram212_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram212_left : Option (Grid 12) := box27031_13_gram212_leftRows.map Grid.ofRows
private theorem box27031_13_gram212_left_eq : splitChild? row27031Orientation.signs box27031_13_gram212_run0 0 0 0 7 (140980850685605) false = box27031_13_gram212_left := by decide +kernel

private def box27031_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram212_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram212_right : Option (Grid 12) := box27031_13_gram212_rightRows.map Grid.ofRows
private theorem box27031_13_gram212_right_eq : splitChild? row27031Orientation.signs box27031_13_gram212_run0 0 0 0 7 (140980850685605) true = box27031_13_gram212_right := by decide +kernel

private def box27031_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram212_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram213_run0 : Option (Grid 12) := box27031_13_gram213_run0Rows.map Grid.ofRows
private theorem box27031_13_gram213_run0_eq : (box27031_13_gram212_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram213_run0 := by decide +kernel

private theorem box27031_13_gram213_run : box27031_13_gram212_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram213_run0 :=
  box27031_13_gram213_run0_eq

private def box27031_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram213_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram213_left : Option (Grid 12) := box27031_13_gram213_leftRows.map Grid.ofRows
private theorem box27031_13_gram213_left_eq : splitChild? row27031Orientation.signs box27031_13_gram213_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram213_left := by decide +kernel

private def box27031_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram213_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram213_right : Option (Grid 12) := box27031_13_gram213_rightRows.map Grid.ofRows
private theorem box27031_13_gram213_right_eq : splitChild? row27031Orientation.signs box27031_13_gram213_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram213_right := by decide +kernel

private def box27031_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram213_left.bind (run row27031Orientation.signs 14 0x90439372907292a1a97190719341a1302130917432a0719473407140))).map Grid.toRows)
private def box27031_13_gram214_run0 : Option (Grid 12) := box27031_13_gram214_run0Rows.map Grid.ofRows
private theorem box27031_13_gram214_run0_eq : (box27031_13_gram213_left.bind (run row27031Orientation.signs 14 0x90439372907292a1a97190719341a1302130917432a0719473407140)) = box27031_13_gram214_run0 := by decide +kernel

private theorem box27031_13_gram214_run : box27031_13_gram213_left.bind (run row27031Orientation.signs 14 0x90439372907292a1a97190719341a1302130917432a0719473407140) = box27031_13_gram214_run0 :=
  box27031_13_gram214_run0_eq

def box27031_13_gram214 : Tree 12 := .close 14 0x90439372907292a1a97190719341a1302130917432a0719473407140
private theorem box27031_13_gram214_checked : box27031_13_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram214_run (by decide +kernel)

private def box27031_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram213_right.bind (run row27031Orientation.signs 15 0x931090a49074907292a1a9719341a430a1302130917432a0a37073407140))).map Grid.toRows)
private def box27031_13_gram215_run0 : Option (Grid 12) := box27031_13_gram215_run0Rows.map Grid.ofRows
private theorem box27031_13_gram215_run0_eq : (box27031_13_gram213_right.bind (run row27031Orientation.signs 15 0x931090a49074907292a1a9719341a430a1302130917432a0a37073407140)) = box27031_13_gram215_run0 := by decide +kernel

private theorem box27031_13_gram215_run : box27031_13_gram213_right.bind (run row27031Orientation.signs 15 0x931090a49074907292a1a9719341a430a1302130917432a0a37073407140) = box27031_13_gram215_run0 :=
  box27031_13_gram215_run0_eq

def box27031_13_gram215 : Tree 12 := .close 15 0x931090a49074907292a1a9719341a430a1302130917432a0a37073407140
private theorem box27031_13_gram215_checked : box27031_13_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram215_run (by decide +kernel)

def box27031_13_gram213 : Tree 12 := .split 1 0xa270 4 7 (-186300274118918) box27031_13_gram214 box27031_13_gram215
private theorem box27031_13_gram213_checked : box27031_13_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram213_run box27031_13_gram213_left_eq box27031_13_gram213_right_eq box27031_13_gram214_checked box27031_13_gram215_checked

private def box27031_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram212_right.bind (run row27031Orientation.signs 32 0x9043934193409140904393729072934132a0a34092a491a44231a4902130429790a4907292a1a971907132a0a430a13071302130a320917432a0a370a270734071407320))).map Grid.toRows)
private def box27031_13_gram216_run0 : Option (Grid 12) := box27031_13_gram216_run0Rows.map Grid.ofRows
private theorem box27031_13_gram216_run0_eq : (box27031_13_gram212_right.bind (run row27031Orientation.signs 32 0x9043934193409140904393729072934132a0a34092a491a44231a4902130429790a4907292a1a971907132a0a430a13071302130a320917432a0a370a270734071407320)) = box27031_13_gram216_run0 := by decide +kernel

private def box27031_13_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram216_run0.bind (run row27031Orientation.signs 2 0x90439341))).map Grid.toRows)
private def box27031_13_gram216_run32 : Option (Grid 12) := box27031_13_gram216_run32Rows.map Grid.ofRows
private theorem box27031_13_gram216_run32_eq : (box27031_13_gram216_run0.bind (run row27031Orientation.signs 2 0x90439341)) = box27031_13_gram216_run32 := by decide +kernel

private theorem box27031_13_gram216_run : box27031_13_gram212_right.bind (run row27031Orientation.signs 34 0x9043934193409140904393729072934132a0a34092a491a44231a4902130429790a4907292a1a971907132a0a430a13071302130a320917432a0a370a270734071407320) = box27031_13_gram216_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x9043934193409140904393729072934132a0a34092a491a44231a4902130429790a4907292a1a971907132a0a430a13071302130a320917432a0a370a270734071407320 box27031_13_gram216_run0_eq (box27031_13_gram216_run32_eq)

def box27031_13_gram216 : Tree 12 := .close 34 0x9043934193409140904393729072934132a0a34092a491a44231a4902130429790a4907292a1a971907132a0a430a13071302130a320917432a0a370a270734071407320
private theorem box27031_13_gram216_checked : box27031_13_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram212_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram216_run (by decide +kernel)

def box27031_13_gram212 : Tree 12 := .split 1 0xa340 0 7 (140980850685605) box27031_13_gram213 box27031_13_gram216
private theorem box27031_13_gram212_checked : box27031_13_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram211_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram212_run box27031_13_gram212_left_eq box27031_13_gram212_right_eq box27031_13_gram213_checked box27031_13_gram216_checked

private def box27031_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram211_right.bind (run row27031Orientation.signs 5 0x4230a13032a0a270a340))).map Grid.toRows)
private def box27031_13_gram217_run0 : Option (Grid 12) := box27031_13_gram217_run0Rows.map Grid.ofRows
private theorem box27031_13_gram217_run0_eq : (box27031_13_gram211_right.bind (run row27031Orientation.signs 5 0x4230a13032a0a270a340)) = box27031_13_gram217_run0 := by decide +kernel

private theorem box27031_13_gram217_run : box27031_13_gram211_right.bind (run row27031Orientation.signs 5 0x4230a13032a0a270a340) = box27031_13_gram217_run0 :=
  box27031_13_gram217_run0_eq

private def box27031_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram217_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram217_left : Option (Grid 12) := box27031_13_gram217_leftRows.map Grid.ofRows
private theorem box27031_13_gram217_left_eq : splitChild? row27031Orientation.signs box27031_13_gram217_run0 0 0 0 7 (140980850685605) false = box27031_13_gram217_left := by decide +kernel

private def box27031_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram217_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram217_right : Option (Grid 12) := box27031_13_gram217_rightRows.map Grid.ofRows
private theorem box27031_13_gram217_right_eq : splitChild? row27031Orientation.signs box27031_13_gram217_run0 0 0 0 7 (140980850685605) true = box27031_13_gram217_right := by decide +kernel

private def box27031_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram217_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270))).map Grid.toRows)
private def box27031_13_gram218_run0 : Option (Grid 12) := box27031_13_gram218_run0Rows.map Grid.ofRows
private theorem box27031_13_gram218_run0_eq : (box27031_13_gram217_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270)) = box27031_13_gram218_run0 := by decide +kernel

private theorem box27031_13_gram218_run : box27031_13_gram217_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270) = box27031_13_gram218_run0 :=
  box27031_13_gram218_run0_eq

private def box27031_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram218_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram218_left : Option (Grid 12) := box27031_13_gram218_leftRows.map Grid.ofRows
private theorem box27031_13_gram218_left_eq : splitChild? row27031Orientation.signs box27031_13_gram218_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram218_left := by decide +kernel

private def box27031_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram218_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram218_right : Option (Grid 12) := box27031_13_gram218_rightRows.map Grid.ofRows
private theorem box27031_13_gram218_right_eq : splitChild? row27031Orientation.signs box27031_13_gram218_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram218_right := by decide +kernel

private def box27031_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram218_left.bind (run row27031Orientation.signs 14 0x904393729072934192a09174907292a1a97190717194917473407140))).map Grid.toRows)
private def box27031_13_gram219_run0 : Option (Grid 12) := box27031_13_gram219_run0Rows.map Grid.ofRows
private theorem box27031_13_gram219_run0_eq : (box27031_13_gram218_left.bind (run row27031Orientation.signs 14 0x904393729072934192a09174907292a1a97190717194917473407140)) = box27031_13_gram219_run0 := by decide +kernel

private theorem box27031_13_gram219_run : box27031_13_gram218_left.bind (run row27031Orientation.signs 14 0x904393729072934192a09174907292a1a97190717194917473407140) = box27031_13_gram219_run0 :=
  box27031_13_gram219_run0_eq

def box27031_13_gram219 : Tree 12 := .close 14 0x904393729072934192a09174907292a1a97190717194917473407140
private theorem box27031_13_gram219_checked : box27031_13_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram218_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram219_run (by decide +kernel)

private def box27031_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram218_right.bind (run row27031Orientation.signs 7 0x7240429792a1a971917442707140))).map Grid.toRows)
private def box27031_13_gram220_run0 : Option (Grid 12) := box27031_13_gram220_run0Rows.map Grid.ofRows
private theorem box27031_13_gram220_run0_eq : (box27031_13_gram218_right.bind (run row27031Orientation.signs 7 0x7240429792a1a971917442707140)) = box27031_13_gram220_run0 := by decide +kernel

private theorem box27031_13_gram220_run : box27031_13_gram218_right.bind (run row27031Orientation.signs 7 0x7240429792a1a971917442707140) = box27031_13_gram220_run0 :=
  box27031_13_gram220_run0_eq

def box27031_13_gram220 : Tree 12 := .close 7 0x7240429792a1a971917442707140
private theorem box27031_13_gram220_checked : box27031_13_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram218_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram220_run (by decide +kernel)

def box27031_13_gram218 : Tree 12 := .split 4 0x4231213032a0a270 4 7 (-186300274118918) box27031_13_gram219 box27031_13_gram220
private theorem box27031_13_gram218_checked : box27031_13_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram217_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram218_run box27031_13_gram218_left_eq box27031_13_gram218_right_eq box27031_13_gram219_checked box27031_13_gram220_checked

private def box27031_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram217_right.bind (run row27031Orientation.signs 10 0x92a09072907192a7a9712130917432a0a2707140))).map Grid.toRows)
private def box27031_13_gram221_run0 : Option (Grid 12) := box27031_13_gram221_run0Rows.map Grid.ofRows
private theorem box27031_13_gram221_run0_eq : (box27031_13_gram217_right.bind (run row27031Orientation.signs 10 0x92a09072907192a7a9712130917432a0a2707140)) = box27031_13_gram221_run0 := by decide +kernel

private theorem box27031_13_gram221_run : box27031_13_gram217_right.bind (run row27031Orientation.signs 10 0x92a09072907192a7a9712130917432a0a2707140) = box27031_13_gram221_run0 :=
  box27031_13_gram221_run0_eq

private def box27031_13_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram221_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram221_left : Option (Grid 12) := box27031_13_gram221_leftRows.map Grid.ofRows
private theorem box27031_13_gram221_left_eq : splitChild? row27031Orientation.signs box27031_13_gram221_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram221_left := by decide +kernel

private def box27031_13_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram221_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram221_right : Option (Grid 12) := box27031_13_gram221_rightRows.map Grid.ofRows
private theorem box27031_13_gram221_right_eq : splitChild? row27031Orientation.signs box27031_13_gram221_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram221_right := by decide +kernel

private def box27031_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram221_left.bind (run row27031Orientation.signs 2 0x72107194))).map Grid.toRows)
private def box27031_13_gram222_run0 : Option (Grid 12) := box27031_13_gram222_run0Rows.map Grid.ofRows
private theorem box27031_13_gram222_run0_eq : (box27031_13_gram221_left.bind (run row27031Orientation.signs 2 0x72107194)) = box27031_13_gram222_run0 := by decide +kernel

private theorem box27031_13_gram222_run : box27031_13_gram221_left.bind (run row27031Orientation.signs 2 0x72107194) = box27031_13_gram222_run0 :=
  box27031_13_gram222_run0_eq

def box27031_13_gram222 : Tree 12 := .close 2 0x72107194
private theorem box27031_13_gram222_checked : box27031_13_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram221_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram222_run (by decide +kernel)

private def box27031_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram221_right.bind (run row27031Orientation.signs 12 0x42104297214392a1a971423132a0a340a420429791747140))).map Grid.toRows)
private def box27031_13_gram223_run0 : Option (Grid 12) := box27031_13_gram223_run0Rows.map Grid.ofRows
private theorem box27031_13_gram223_run0_eq : (box27031_13_gram221_right.bind (run row27031Orientation.signs 12 0x42104297214392a1a971423132a0a340a420429791747140)) = box27031_13_gram223_run0 := by decide +kernel

private theorem box27031_13_gram223_run : box27031_13_gram221_right.bind (run row27031Orientation.signs 12 0x42104297214392a1a971423132a0a340a420429791747140) = box27031_13_gram223_run0 :=
  box27031_13_gram223_run0_eq

def box27031_13_gram223 : Tree 12 := .close 12 0x42104297214392a1a971423132a0a340a420429791747140
private theorem box27031_13_gram223_checked : box27031_13_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram221_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram223_run (by decide +kernel)

def box27031_13_gram221 : Tree 12 := .split 10 0x92a09072907192a7a9712130917432a0a2707140 4 7 (-186300274118918) box27031_13_gram222 box27031_13_gram223
private theorem box27031_13_gram221_checked : box27031_13_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram217_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram221_run box27031_13_gram221_left_eq box27031_13_gram221_right_eq box27031_13_gram222_checked box27031_13_gram223_checked

def box27031_13_gram217 : Tree 12 := .split 5 0x4230a13032a0a270a340 0 7 (140980850685605) box27031_13_gram218 box27031_13_gram221
private theorem box27031_13_gram217_checked : box27031_13_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram211_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram217_run box27031_13_gram217_left_eq box27031_13_gram217_right_eq box27031_13_gram218_checked box27031_13_gram221_checked

def box27031_13_gram211 : Tree 12 := .split 2 0xa4977194 0 10 (-92535605998725) box27031_13_gram212 box27031_13_gram217
private theorem box27031_13_gram211_checked : box27031_13_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram210_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram211_run box27031_13_gram211_left_eq box27031_13_gram211_right_eq box27031_13_gram212_checked box27031_13_gram217_checked

private theorem box27031_13_gram224_run : box27031_13_gram210_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram210_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram210_right

private def box27031_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram210_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram224_left : Option (Grid 12) := box27031_13_gram224_leftRows.map Grid.ofRows
private theorem box27031_13_gram224_left_eq : splitChild? row27031Orientation.signs box27031_13_gram210_right 0 0 0 10 (-92535605998725) false = box27031_13_gram224_left := by decide +kernel

private def box27031_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram210_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram224_right : Option (Grid 12) := box27031_13_gram224_rightRows.map Grid.ofRows
private theorem box27031_13_gram224_right_eq : splitChild? row27031Orientation.signs box27031_13_gram210_right 0 0 0 10 (-92535605998725) true = box27031_13_gram224_right := by decide +kernel

private def box27031_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram224_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310))).map Grid.toRows)
private def box27031_13_gram225_run0 : Option (Grid 12) := box27031_13_gram225_run0Rows.map Grid.ofRows
private theorem box27031_13_gram225_run0_eq : (box27031_13_gram224_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310)) = box27031_13_gram225_run0 := by decide +kernel

private theorem box27031_13_gram225_run : box27031_13_gram224_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310) = box27031_13_gram225_run0 :=
  box27031_13_gram225_run0_eq

private def box27031_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram225_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram225_left : Option (Grid 12) := box27031_13_gram225_leftRows.map Grid.ofRows
private theorem box27031_13_gram225_left_eq : splitChild? row27031Orientation.signs box27031_13_gram225_run0 0 0 0 7 (140980850685605) false = box27031_13_gram225_left := by decide +kernel

private def box27031_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram225_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram225_right : Option (Grid 12) := box27031_13_gram225_rightRows.map Grid.ofRows
private theorem box27031_13_gram225_right_eq : splitChild? row27031Orientation.signs box27031_13_gram225_run0 0 0 0 7 (140980850685605) true = box27031_13_gram225_right := by decide +kernel

private def box27031_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram225_left.bind (run row27031Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box27031_13_gram226_run0 : Option (Grid 12) := box27031_13_gram226_run0Rows.map Grid.ofRows
private theorem box27031_13_gram226_run0_eq : (box27031_13_gram225_left.bind (run row27031Orientation.signs 2 0x71307340)) = box27031_13_gram226_run0 := by decide +kernel

private theorem box27031_13_gram226_run : box27031_13_gram225_left.bind (run row27031Orientation.signs 2 0x71307340) = box27031_13_gram226_run0 :=
  box27031_13_gram226_run0_eq

private def box27031_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram226_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram226_left : Option (Grid 12) := box27031_13_gram226_leftRows.map Grid.ofRows
private theorem box27031_13_gram226_left_eq : splitChild? row27031Orientation.signs box27031_13_gram226_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram226_left := by decide +kernel

private def box27031_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram226_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram226_right : Option (Grid 12) := box27031_13_gram226_rightRows.map Grid.ofRows
private theorem box27031_13_gram226_right_eq : splitChild? row27031Orientation.signs box27031_13_gram226_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram226_right := by decide +kernel

private def box27031_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram226_left.bind (run row27031Orientation.signs 18 0xa094a974907292a1a9719071a4707140a430a13071302130a4979174a370327073407140))).map Grid.toRows)
private def box27031_13_gram227_run0 : Option (Grid 12) := box27031_13_gram227_run0Rows.map Grid.ofRows
private theorem box27031_13_gram227_run0_eq : (box27031_13_gram226_left.bind (run row27031Orientation.signs 18 0xa094a974907292a1a9719071a4707140a430a13071302130a4979174a370327073407140)) = box27031_13_gram227_run0 := by decide +kernel

private theorem box27031_13_gram227_run : box27031_13_gram226_left.bind (run row27031Orientation.signs 18 0xa094a974907292a1a9719071a4707140a430a13071302130a4979174a370327073407140) = box27031_13_gram227_run0 :=
  box27031_13_gram227_run0_eq

def box27031_13_gram227 : Tree 12 := .close 18 0xa094a974907292a1a9719071a4707140a430a13071302130a4979174a370327073407140
private theorem box27031_13_gram227_checked : box27031_13_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram226_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram227_run (by decide +kernel)

private def box27031_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram226_right.bind (run row27031Orientation.signs 12 0x9074907292a1a9719031a130937491749074a37073407140))).map Grid.toRows)
private def box27031_13_gram228_run0 : Option (Grid 12) := box27031_13_gram228_run0Rows.map Grid.ofRows
private theorem box27031_13_gram228_run0_eq : (box27031_13_gram226_right.bind (run row27031Orientation.signs 12 0x9074907292a1a9719031a130937491749074a37073407140)) = box27031_13_gram228_run0 := by decide +kernel

private theorem box27031_13_gram228_run : box27031_13_gram226_right.bind (run row27031Orientation.signs 12 0x9074907292a1a9719031a130937491749074a37073407140) = box27031_13_gram228_run0 :=
  box27031_13_gram228_run0_eq

def box27031_13_gram228 : Tree 12 := .close 12 0x9074907292a1a9719031a130937491749074a37073407140
private theorem box27031_13_gram228_checked : box27031_13_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram226_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram228_run (by decide +kernel)

def box27031_13_gram226 : Tree 12 := .split 2 0x71307340 4 7 (-140980850685607) box27031_13_gram227 box27031_13_gram228
private theorem box27031_13_gram226_checked : box27031_13_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram225_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram226_run box27031_13_gram226_left_eq box27031_13_gram226_right_eq box27031_13_gram227_checked box27031_13_gram228_checked

private def box27031_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram225_right.bind (run row27031Orientation.signs 7 0x4231a4302130a32090a732a0a270))).map Grid.toRows)
private def box27031_13_gram229_run0 : Option (Grid 12) := box27031_13_gram229_run0Rows.map Grid.ofRows
private theorem box27031_13_gram229_run0_eq : (box27031_13_gram225_right.bind (run row27031Orientation.signs 7 0x4231a4302130a32090a732a0a270)) = box27031_13_gram229_run0 := by decide +kernel

private theorem box27031_13_gram229_run : box27031_13_gram225_right.bind (run row27031Orientation.signs 7 0x4231a4302130a32090a732a0a270) = box27031_13_gram229_run0 :=
  box27031_13_gram229_run0_eq

private def box27031_13_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram229_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram229_left : Option (Grid 12) := box27031_13_gram229_leftRows.map Grid.ofRows
private theorem box27031_13_gram229_left_eq : splitChild? row27031Orientation.signs box27031_13_gram229_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram229_left := by decide +kernel

private def box27031_13_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram229_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram229_right : Option (Grid 12) := box27031_13_gram229_rightRows.map Grid.ofRows
private theorem box27031_13_gram229_right_eq : splitChild? row27031Orientation.signs box27031_13_gram229_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram229_right := by decide +kernel

private def box27031_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram229_left.bind (run row27031Orientation.signs 8 0x429792a1a9719174a130719442707140))).map Grid.toRows)
private def box27031_13_gram230_run0 : Option (Grid 12) := box27031_13_gram230_run0Rows.map Grid.ofRows
private theorem box27031_13_gram230_run0_eq : (box27031_13_gram229_left.bind (run row27031Orientation.signs 8 0x429792a1a9719174a130719442707140)) = box27031_13_gram230_run0 := by decide +kernel

private theorem box27031_13_gram230_run : box27031_13_gram229_left.bind (run row27031Orientation.signs 8 0x429792a1a9719174a130719442707140) = box27031_13_gram230_run0 :=
  box27031_13_gram230_run0_eq

def box27031_13_gram230 : Tree 12 := .close 8 0x429792a1a9719174a130719442707140
private theorem box27031_13_gram230_checked : box27031_13_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram229_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram230_run (by decide +kernel)

private def box27031_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram229_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_13_gram231_run0 : Option (Grid 12) := box27031_13_gram231_run0Rows.map Grid.ofRows
private theorem box27031_13_gram231_run0_eq : (box27031_13_gram229_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_13_gram231_run0 := by decide +kernel

private theorem box27031_13_gram231_run : box27031_13_gram229_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_13_gram231_run0 :=
  box27031_13_gram231_run0_eq

def box27031_13_gram231 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_13_gram231_checked : box27031_13_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram229_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram231_run (by decide +kernel)

def box27031_13_gram229 : Tree 12 := .split 7 0x4231a4302130a32090a732a0a270 4 7 (-140980850685607) box27031_13_gram230 box27031_13_gram231
private theorem box27031_13_gram229_checked : box27031_13_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram225_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram229_run box27031_13_gram229_left_eq box27031_13_gram229_right_eq box27031_13_gram230_checked box27031_13_gram231_checked

def box27031_13_gram225 : Tree 12 := .split 5 0x423032a0a270a410a310 0 7 (140980850685605) box27031_13_gram226 box27031_13_gram229
private theorem box27031_13_gram225_checked : box27031_13_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram224_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram225_run box27031_13_gram225_left_eq box27031_13_gram225_right_eq box27031_13_gram226_checked box27031_13_gram229_checked

private def box27031_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram224_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram232_run0 : Option (Grid 12) := box27031_13_gram232_run0Rows.map Grid.ofRows
private theorem box27031_13_gram232_run0_eq : (box27031_13_gram224_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram232_run0 := by decide +kernel

private theorem box27031_13_gram232_run : box27031_13_gram224_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram232_run0 :=
  box27031_13_gram232_run0_eq

private def box27031_13_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram232_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram232_left : Option (Grid 12) := box27031_13_gram232_leftRows.map Grid.ofRows
private theorem box27031_13_gram232_left_eq : splitChild? row27031Orientation.signs box27031_13_gram232_run0 0 0 0 7 (140980850685605) false = box27031_13_gram232_left := by decide +kernel

private def box27031_13_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram232_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram232_right : Option (Grid 12) := box27031_13_gram232_rightRows.map Grid.ofRows
private theorem box27031_13_gram232_right_eq : splitChild? row27031Orientation.signs box27031_13_gram232_run0 0 0 0 7 (140980850685605) true = box27031_13_gram232_right := by decide +kernel

private def box27031_13_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram232_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram233_run0 : Option (Grid 12) := box27031_13_gram233_run0Rows.map Grid.ofRows
private theorem box27031_13_gram233_run0_eq : (box27031_13_gram232_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram233_run0 := by decide +kernel

private theorem box27031_13_gram233_run : box27031_13_gram232_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram233_run0 :=
  box27031_13_gram233_run0_eq

private def box27031_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram233_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram233_left : Option (Grid 12) := box27031_13_gram233_leftRows.map Grid.ofRows
private theorem box27031_13_gram233_left_eq : splitChild? row27031Orientation.signs box27031_13_gram233_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram233_left := by decide +kernel

private def box27031_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram233_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram233_right : Option (Grid 12) := box27031_13_gram233_rightRows.map Grid.ofRows
private theorem box27031_13_gram233_right_eq : splitChild? row27031Orientation.signs box27031_13_gram233_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram233_right := by decide +kernel

private def box27031_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram233_left.bind (run row27031Orientation.signs 15 0xa094a974907292a1a971a1407140214090a7a4977194917442a0a4707140))).map Grid.toRows)
private def box27031_13_gram234_run0 : Option (Grid 12) := box27031_13_gram234_run0Rows.map Grid.ofRows
private theorem box27031_13_gram234_run0_eq : (box27031_13_gram233_left.bind (run row27031Orientation.signs 15 0xa094a974907292a1a971a1407140214090a7a4977194917442a0a4707140)) = box27031_13_gram234_run0 := by decide +kernel

private theorem box27031_13_gram234_run : box27031_13_gram233_left.bind (run row27031Orientation.signs 15 0xa094a974907292a1a971a1407140214090a7a4977194917442a0a4707140) = box27031_13_gram234_run0 :=
  box27031_13_gram234_run0_eq

def box27031_13_gram234 : Tree 12 := .close 15 0xa094a974907292a1a971a1407140214090a7a4977194917442a0a4707140
private theorem box27031_13_gram234_checked : box27031_13_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram233_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram234_run (by decide +kernel)

private def box27031_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram233_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_13_gram235_run0 : Option (Grid 12) := box27031_13_gram235_run0Rows.map Grid.ofRows
private theorem box27031_13_gram235_run0_eq : (box27031_13_gram233_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_13_gram235_run0 := by decide +kernel

private theorem box27031_13_gram235_run : box27031_13_gram233_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_13_gram235_run0 :=
  box27031_13_gram235_run0_eq

def box27031_13_gram235 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_13_gram235_checked : box27031_13_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram233_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram235_run (by decide +kernel)

def box27031_13_gram233 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram234 box27031_13_gram235
private theorem box27031_13_gram233_checked : box27031_13_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram232_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram233_run box27031_13_gram233_left_eq box27031_13_gram233_right_eq box27031_13_gram234_checked box27031_13_gram235_checked

private def box27031_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram232_right.bind (run row27031Orientation.signs 4 0x42a0a27042707320))).map Grid.toRows)
private def box27031_13_gram236_run0 : Option (Grid 12) := box27031_13_gram236_run0Rows.map Grid.ofRows
private theorem box27031_13_gram236_run0_eq : (box27031_13_gram232_right.bind (run row27031Orientation.signs 4 0x42a0a27042707320)) = box27031_13_gram236_run0 := by decide +kernel

private theorem box27031_13_gram236_run : box27031_13_gram232_right.bind (run row27031Orientation.signs 4 0x42a0a27042707320) = box27031_13_gram236_run0 :=
  box27031_13_gram236_run0_eq

private def box27031_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram236_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram236_left : Option (Grid 12) := box27031_13_gram236_leftRows.map Grid.ofRows
private theorem box27031_13_gram236_left_eq : splitChild? row27031Orientation.signs box27031_13_gram236_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram236_left := by decide +kernel

private def box27031_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram236_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram236_right : Option (Grid 12) := box27031_13_gram236_rightRows.map Grid.ofRows
private theorem box27031_13_gram236_right_eq : splitChild? row27031Orientation.signs box27031_13_gram236_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram236_right := by decide +kernel

private def box27031_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram236_left.bind (run row27031Orientation.signs 12 0x7420429792a1a9712130917432a0a3407140a13071944270))).map Grid.toRows)
private def box27031_13_gram237_run0 : Option (Grid 12) := box27031_13_gram237_run0Rows.map Grid.ofRows
private theorem box27031_13_gram237_run0_eq : (box27031_13_gram236_left.bind (run row27031Orientation.signs 12 0x7420429792a1a9712130917432a0a3407140a13071944270)) = box27031_13_gram237_run0 := by decide +kernel

private theorem box27031_13_gram237_run : box27031_13_gram236_left.bind (run row27031Orientation.signs 12 0x7420429792a1a9712130917432a0a3407140a13071944270) = box27031_13_gram237_run0 :=
  box27031_13_gram237_run0_eq

def box27031_13_gram237 : Tree 12 := .close 12 0x7420429792a1a9712130917432a0a3407140a13071944270
private theorem box27031_13_gram237_checked : box27031_13_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram236_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram237_run (by decide +kernel)

private def box27031_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram236_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140))).map Grid.toRows)
private def box27031_13_gram238_run0 : Option (Grid 12) := box27031_13_gram238_run0Rows.map Grid.ofRows
private theorem box27031_13_gram238_run0_eq : (box27031_13_gram236_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140)) = box27031_13_gram238_run0 := by decide +kernel

private theorem box27031_13_gram238_run : box27031_13_gram236_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140) = box27031_13_gram238_run0 :=
  box27031_13_gram238_run0_eq

def box27031_13_gram238 : Tree 12 := .close 11 0xa0949074907292a1a971a430a1309174a37073407140
private theorem box27031_13_gram238_checked : box27031_13_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram238_run (by decide +kernel)

def box27031_13_gram236 : Tree 12 := .split 4 0x42a0a27042707320 4 7 (-140980850685607) box27031_13_gram237 box27031_13_gram238
private theorem box27031_13_gram236_checked : box27031_13_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram232_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram236_run box27031_13_gram236_left_eq box27031_13_gram236_right_eq box27031_13_gram237_checked box27031_13_gram238_checked

def box27031_13_gram232 : Tree 12 := .split 1 0xa430 0 7 (140980850685605) box27031_13_gram233 box27031_13_gram236
private theorem box27031_13_gram232_checked : box27031_13_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram224_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram232_run box27031_13_gram232_left_eq box27031_13_gram232_right_eq box27031_13_gram233_checked box27031_13_gram236_checked

def box27031_13_gram224 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram225 box27031_13_gram232
private theorem box27031_13_gram224_checked : box27031_13_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram210_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram224_run box27031_13_gram224_left_eq box27031_13_gram224_right_eq box27031_13_gram225_checked box27031_13_gram232_checked

def box27031_13_gram210 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram211 box27031_13_gram224
private theorem box27031_13_gram210_checked : box27031_13_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram209_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram210_run box27031_13_gram210_left_eq box27031_13_gram210_right_eq box27031_13_gram211_checked box27031_13_gram224_checked

private def box27031_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram209_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_13_gram239_run0 : Option (Grid 12) := box27031_13_gram239_run0Rows.map Grid.ofRows
private theorem box27031_13_gram239_run0_eq : (box27031_13_gram209_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_13_gram239_run0 := by decide +kernel

private theorem box27031_13_gram239_run : box27031_13_gram209_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_13_gram239_run0 :=
  box27031_13_gram239_run0_eq

private def box27031_13_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram239_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram239_left : Option (Grid 12) := box27031_13_gram239_leftRows.map Grid.ofRows
private theorem box27031_13_gram239_left_eq : splitChild? row27031Orientation.signs box27031_13_gram239_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram239_left := by decide +kernel

private def box27031_13_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram239_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram239_right : Option (Grid 12) := box27031_13_gram239_rightRows.map Grid.ofRows
private theorem box27031_13_gram239_right_eq : splitChild? row27031Orientation.signs box27031_13_gram239_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram239_right := by decide +kernel

private def box27031_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram239_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_13_gram240_run0 : Option (Grid 12) := box27031_13_gram240_run0Rows.map Grid.ofRows
private theorem box27031_13_gram240_run0_eq : (box27031_13_gram239_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_13_gram240_run0 := by decide +kernel

private theorem box27031_13_gram240_run : box27031_13_gram239_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_13_gram240_run0 :=
  box27031_13_gram240_run0_eq

def box27031_13_gram240 : Tree 12 := .close 1 0x7043
private theorem box27031_13_gram240_checked : box27031_13_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram239_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram240_run (by decide +kernel)

private theorem box27031_13_gram241_run : box27031_13_gram239_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram239_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram239_right

private def box27031_13_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram239_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram241_left : Option (Grid 12) := box27031_13_gram241_leftRows.map Grid.ofRows
private theorem box27031_13_gram241_left_eq : splitChild? row27031Orientation.signs box27031_13_gram239_right 0 0 0 10 (-92535605998725) false = box27031_13_gram241_left := by decide +kernel

private def box27031_13_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram239_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram241_right : Option (Grid 12) := box27031_13_gram241_rightRows.map Grid.ofRows
private theorem box27031_13_gram241_right_eq : splitChild? row27031Orientation.signs box27031_13_gram239_right 0 0 0 10 (-92535605998725) true = box27031_13_gram241_right := by decide +kernel

private def box27031_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram241_left.bind (run row27031Orientation.signs 3 0x427332a0a270))).map Grid.toRows)
private def box27031_13_gram242_run0 : Option (Grid 12) := box27031_13_gram242_run0Rows.map Grid.ofRows
private theorem box27031_13_gram242_run0_eq : (box27031_13_gram241_left.bind (run row27031Orientation.signs 3 0x427332a0a270)) = box27031_13_gram242_run0 := by decide +kernel

private theorem box27031_13_gram242_run : box27031_13_gram241_left.bind (run row27031Orientation.signs 3 0x427332a0a270) = box27031_13_gram242_run0 :=
  box27031_13_gram242_run0_eq

private def box27031_13_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram242_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram242_left : Option (Grid 12) := box27031_13_gram242_leftRows.map Grid.ofRows
private theorem box27031_13_gram242_left_eq : splitChild? row27031Orientation.signs box27031_13_gram242_run0 0 0 0 7 (186300274118917) false = box27031_13_gram242_left := by decide +kernel

private def box27031_13_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram242_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram242_right : Option (Grid 12) := box27031_13_gram242_rightRows.map Grid.ofRows
private theorem box27031_13_gram242_right_eq : splitChild? row27031Orientation.signs box27031_13_gram242_run0 0 0 0 7 (186300274118917) true = box27031_13_gram242_right := by decide +kernel

private def box27031_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram242_left.bind (run row27031Orientation.signs 7 0x213042a032a0a430a130a320a270))).map Grid.toRows)
private def box27031_13_gram243_run0 : Option (Grid 12) := box27031_13_gram243_run0Rows.map Grid.ofRows
private theorem box27031_13_gram243_run0_eq : (box27031_13_gram242_left.bind (run row27031Orientation.signs 7 0x213042a032a0a430a130a320a270)) = box27031_13_gram243_run0 := by decide +kernel

private theorem box27031_13_gram243_run : box27031_13_gram242_left.bind (run row27031Orientation.signs 7 0x213042a032a0a430a130a320a270) = box27031_13_gram243_run0 :=
  box27031_13_gram243_run0_eq

private def box27031_13_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram243_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram243_left : Option (Grid 12) := box27031_13_gram243_leftRows.map Grid.ofRows
private theorem box27031_13_gram243_left_eq : splitChild? row27031Orientation.signs box27031_13_gram243_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram243_left := by decide +kernel

private def box27031_13_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram243_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram243_right : Option (Grid 12) := box27031_13_gram243_rightRows.map Grid.ofRows
private theorem box27031_13_gram243_right_eq : splitChild? row27031Orientation.signs box27031_13_gram243_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram243_right := by decide +kernel

private def box27031_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram243_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140))).map Grid.toRows)
private def box27031_13_gram244_run0 : Option (Grid 12) := box27031_13_gram244_run0Rows.map Grid.ofRows
private theorem box27031_13_gram244_run0_eq : (box27031_13_gram243_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140)) = box27031_13_gram244_run0 := by decide +kernel

private theorem box27031_13_gram244_run : box27031_13_gram243_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140) = box27031_13_gram244_run0 :=
  box27031_13_gram244_run0_eq

def box27031_13_gram244 : Tree 12 := .close 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140
private theorem box27031_13_gram244_checked : box27031_13_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram243_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram244_run (by decide +kernel)

private def box27031_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram243_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_13_gram245_run0 : Option (Grid 12) := box27031_13_gram245_run0Rows.map Grid.ofRows
private theorem box27031_13_gram245_run0_eq : (box27031_13_gram243_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_13_gram245_run0 := by decide +kernel

private theorem box27031_13_gram245_run : box27031_13_gram243_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_13_gram245_run0 :=
  box27031_13_gram245_run0_eq

def box27031_13_gram245 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_13_gram245_checked : box27031_13_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram243_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram245_run (by decide +kernel)

def box27031_13_gram243 : Tree 12 := .split 7 0x213042a032a0a430a130a320a270 4 7 (-140980850685607) box27031_13_gram244 box27031_13_gram245
private theorem box27031_13_gram243_checked : box27031_13_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram242_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram243_run box27031_13_gram243_left_eq box27031_13_gram243_right_eq box27031_13_gram244_checked box27031_13_gram245_checked

private def box27031_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram242_right.bind (run row27031Orientation.signs 4 0x2130327073407320))).map Grid.toRows)
private def box27031_13_gram246_run0 : Option (Grid 12) := box27031_13_gram246_run0Rows.map Grid.ofRows
private theorem box27031_13_gram246_run0_eq : (box27031_13_gram242_right.bind (run row27031Orientation.signs 4 0x2130327073407320)) = box27031_13_gram246_run0 := by decide +kernel

private theorem box27031_13_gram246_run : box27031_13_gram242_right.bind (run row27031Orientation.signs 4 0x2130327073407320) = box27031_13_gram246_run0 :=
  box27031_13_gram246_run0_eq

private def box27031_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram246_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram246_left : Option (Grid 12) := box27031_13_gram246_leftRows.map Grid.ofRows
private theorem box27031_13_gram246_left_eq : splitChild? row27031Orientation.signs box27031_13_gram246_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram246_left := by decide +kernel

private def box27031_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram246_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram246_right : Option (Grid 12) := box27031_13_gram246_rightRows.map Grid.ofRows
private theorem box27031_13_gram246_right_eq : splitChild? row27031Orientation.signs box27031_13_gram246_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram246_right := by decide +kernel

private def box27031_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram246_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_13_gram247_run0 : Option (Grid 12) := box27031_13_gram247_run0Rows.map Grid.ofRows
private theorem box27031_13_gram247_run0_eq : (box27031_13_gram246_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_13_gram247_run0 := by decide +kernel

private theorem box27031_13_gram247_run : box27031_13_gram246_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_13_gram247_run0 :=
  box27031_13_gram247_run0_eq

def box27031_13_gram247 : Tree 12 := .close 1 0x7043
private theorem box27031_13_gram247_checked : box27031_13_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram246_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram247_run (by decide +kernel)

private def box27031_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram246_right.bind (run row27031Orientation.signs 9 0x421042972197923142319374917421737140))).map Grid.toRows)
private def box27031_13_gram248_run0 : Option (Grid 12) := box27031_13_gram248_run0Rows.map Grid.ofRows
private theorem box27031_13_gram248_run0_eq : (box27031_13_gram246_right.bind (run row27031Orientation.signs 9 0x421042972197923142319374917421737140)) = box27031_13_gram248_run0 := by decide +kernel

private theorem box27031_13_gram248_run : box27031_13_gram246_right.bind (run row27031Orientation.signs 9 0x421042972197923142319374917421737140) = box27031_13_gram248_run0 :=
  box27031_13_gram248_run0_eq

def box27031_13_gram248 : Tree 12 := .close 9 0x421042972197923142319374917421737140
private theorem box27031_13_gram248_checked : box27031_13_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram246_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram248_run (by decide +kernel)

def box27031_13_gram246 : Tree 12 := .split 4 0x2130327073407320 4 7 (-140980850685607) box27031_13_gram247 box27031_13_gram248
private theorem box27031_13_gram246_checked : box27031_13_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram242_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram246_run box27031_13_gram246_left_eq box27031_13_gram246_right_eq box27031_13_gram247_checked box27031_13_gram248_checked

def box27031_13_gram242 : Tree 12 := .split 3 0x427332a0a270 0 7 (186300274118917) box27031_13_gram243 box27031_13_gram246
private theorem box27031_13_gram242_checked : box27031_13_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram241_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram242_run box27031_13_gram242_left_eq box27031_13_gram242_right_eq box27031_13_gram243_checked box27031_13_gram246_checked

private def box27031_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram241_right.bind (run row27031Orientation.signs 5 0x427332a0a270a340a130))).map Grid.toRows)
private def box27031_13_gram249_run0 : Option (Grid 12) := box27031_13_gram249_run0Rows.map Grid.ofRows
private theorem box27031_13_gram249_run0_eq : (box27031_13_gram241_right.bind (run row27031Orientation.signs 5 0x427332a0a270a340a130)) = box27031_13_gram249_run0 := by decide +kernel

private theorem box27031_13_gram249_run : box27031_13_gram241_right.bind (run row27031Orientation.signs 5 0x427332a0a270a340a130) = box27031_13_gram249_run0 :=
  box27031_13_gram249_run0_eq

private def box27031_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram249_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram249_left : Option (Grid 12) := box27031_13_gram249_leftRows.map Grid.ofRows
private theorem box27031_13_gram249_left_eq : splitChild? row27031Orientation.signs box27031_13_gram249_run0 0 0 0 7 (186300274118917) false = box27031_13_gram249_left := by decide +kernel

private def box27031_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram249_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram249_right : Option (Grid 12) := box27031_13_gram249_rightRows.map Grid.ofRows
private theorem box27031_13_gram249_right_eq : splitChild? row27031Orientation.signs box27031_13_gram249_run0 0 0 0 7 (186300274118917) true = box27031_13_gram249_right := by decide +kernel

private def box27031_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram249_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270))).map Grid.toRows)
private def box27031_13_gram250_run0 : Option (Grid 12) := box27031_13_gram250_run0Rows.map Grid.ofRows
private theorem box27031_13_gram250_run0_eq : (box27031_13_gram249_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270)) = box27031_13_gram250_run0 := by decide +kernel

private theorem box27031_13_gram250_run : box27031_13_gram249_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270) = box27031_13_gram250_run0 :=
  box27031_13_gram250_run0_eq

private def box27031_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram250_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram250_left : Option (Grid 12) := box27031_13_gram250_leftRows.map Grid.ofRows
private theorem box27031_13_gram250_left_eq : splitChild? row27031Orientation.signs box27031_13_gram250_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram250_left := by decide +kernel

private def box27031_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram250_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram250_right : Option (Grid 12) := box27031_13_gram250_rightRows.map Grid.ofRows
private theorem box27031_13_gram250_right_eq : splitChild? row27031Orientation.signs box27031_13_gram250_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram250_right := by decide +kernel

private def box27031_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram250_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_13_gram251_run0 : Option (Grid 12) := box27031_13_gram251_run0Rows.map Grid.ofRows
private theorem box27031_13_gram251_run0_eq : (box27031_13_gram250_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140)) = box27031_13_gram251_run0 := by decide +kernel

private theorem box27031_13_gram251_run : box27031_13_gram250_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140) = box27031_13_gram251_run0 :=
  box27031_13_gram251_run0_eq

def box27031_13_gram251 : Tree 12 := .close 12 0x42104297219792a1a9712130917432a0a3407194a4707140
private theorem box27031_13_gram251_checked : box27031_13_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram250_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram251_run (by decide +kernel)

private def box27031_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram250_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140))).map Grid.toRows)
private def box27031_13_gram252_run0 : Option (Grid 12) := box27031_13_gram252_run0Rows.map Grid.ofRows
private theorem box27031_13_gram252_run0_eq : (box27031_13_gram250_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140)) = box27031_13_gram252_run0 := by decide +kernel

private theorem box27031_13_gram252_run : box27031_13_gram250_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140) = box27031_13_gram252_run0 :=
  box27031_13_gram252_run0_eq

def box27031_13_gram252 : Tree 12 := .close 7 0x7420429792a1a971917442707140
private theorem box27031_13_gram252_checked : box27031_13_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram250_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram252_run (by decide +kernel)

def box27031_13_gram250 : Tree 12 := .split 4 0x4231213032a0a270 4 7 (-140980850685607) box27031_13_gram251 box27031_13_gram252
private theorem box27031_13_gram250_checked : box27031_13_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram249_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram250_run box27031_13_gram250_left_eq box27031_13_gram250_right_eq box27031_13_gram251_checked box27031_13_gram252_checked

private def box27031_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram249_right.bind (run row27031Orientation.signs 32 0x719491727132923132402140213042103210429721439231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320))).map Grid.toRows)
private def box27031_13_gram253_run0 : Option (Grid 12) := box27031_13_gram253_run0Rows.map Grid.ofRows
private theorem box27031_13_gram253_run0_eq : (box27031_13_gram249_right.bind (run row27031Orientation.signs 32 0x719491727132923132402140213042103210429721439231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320)) = box27031_13_gram253_run0 := by decide +kernel

private theorem box27031_13_gram253_run : box27031_13_gram249_right.bind (run row27031Orientation.signs 32 0x719491727132923132402140213042103210429721439231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320) = box27031_13_gram253_run0 :=
  box27031_13_gram253_run0_eq

def box27031_13_gram253 : Tree 12 := .close 32 0x719491727132923132402140213042103210429721439231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320
private theorem box27031_13_gram253_checked : box27031_13_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram249_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram253_run (by decide +kernel)

def box27031_13_gram249 : Tree 12 := .split 5 0x427332a0a270a340a130 0 7 (186300274118917) box27031_13_gram250 box27031_13_gram253
private theorem box27031_13_gram249_checked : box27031_13_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram241_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram249_run box27031_13_gram249_left_eq box27031_13_gram249_right_eq box27031_13_gram250_checked box27031_13_gram253_checked

def box27031_13_gram241 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram242 box27031_13_gram249
private theorem box27031_13_gram241_checked : box27031_13_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram239_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram241_run box27031_13_gram241_left_eq box27031_13_gram241_right_eq box27031_13_gram242_checked box27031_13_gram249_checked

def box27031_13_gram239 : Tree 12 := .split 1 0x7320 4 7 (-163640562402262) box27031_13_gram240 box27031_13_gram241
private theorem box27031_13_gram239_checked : box27031_13_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram209_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram239_run box27031_13_gram239_left_eq box27031_13_gram239_right_eq box27031_13_gram240_checked box27031_13_gram241_checked

def box27031_13_gram209 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box27031_13_gram210 box27031_13_gram239
private theorem box27031_13_gram209_checked : box27031_13_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram208_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram209_run box27031_13_gram209_left_eq box27031_13_gram209_right_eq box27031_13_gram210_checked box27031_13_gram239_checked

private theorem box27031_13_gram254_run : box27031_13_gram208_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram208_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram208_right

private def box27031_13_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram208_right 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27031_13_gram254_left : Option (Grid 12) := box27031_13_gram254_leftRows.map Grid.ofRows
private theorem box27031_13_gram254_left_eq : splitChild? row27031Orientation.signs box27031_13_gram208_right 0 0 0 7 (163640562402261) false = box27031_13_gram254_left := by decide +kernel

private def box27031_13_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram208_right 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27031_13_gram254_right : Option (Grid 12) := box27031_13_gram254_rightRows.map Grid.ofRows
private theorem box27031_13_gram254_right_eq : splitChild? row27031Orientation.signs box27031_13_gram208_right 0 0 0 7 (163640562402261) true = box27031_13_gram254_right := by decide +kernel

private theorem box27031_13_gram255_run : box27031_13_gram254_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram254_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram254_left

private def box27031_13_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram254_left 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram255_left : Option (Grid 12) := box27031_13_gram255_leftRows.map Grid.ofRows
private theorem box27031_13_gram255_left_eq : splitChild? row27031Orientation.signs box27031_13_gram254_left 0 0 4 7 (-163640562402262) false = box27031_13_gram255_left := by decide +kernel

private def box27031_13_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram254_left 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram255_right : Option (Grid 12) := box27031_13_gram255_rightRows.map Grid.ofRows
private theorem box27031_13_gram255_right_eq : splitChild? row27031Orientation.signs box27031_13_gram254_left 0 0 4 7 (-163640562402262) true = box27031_13_gram255_right := by decide +kernel

private def box27031_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram255_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_13_gram256_run0 : Option (Grid 12) := box27031_13_gram256_run0Rows.map Grid.ofRows
private theorem box27031_13_gram256_run0_eq : (box27031_13_gram255_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_13_gram256_run0 := by decide +kernel

private theorem box27031_13_gram256_run : box27031_13_gram255_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_13_gram256_run0 :=
  box27031_13_gram256_run0_eq

private def box27031_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram256_run0 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram256_left : Option (Grid 12) := box27031_13_gram256_leftRows.map Grid.ofRows
private theorem box27031_13_gram256_left_eq : splitChild? row27031Orientation.signs box27031_13_gram256_run0 0 0 0 10 (-45965854063985) false = box27031_13_gram256_left := by decide +kernel

private def box27031_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram256_run0 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram256_right : Option (Grid 12) := box27031_13_gram256_rightRows.map Grid.ofRows
private theorem box27031_13_gram256_right_eq : splitChild? row27031Orientation.signs box27031_13_gram256_run0 0 0 0 10 (-45965854063985) true = box27031_13_gram256_right := by decide +kernel

private def box27031_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram256_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_13_gram257_run0 : Option (Grid 12) := box27031_13_gram257_run0Rows.map Grid.ofRows
private theorem box27031_13_gram257_run0_eq : (box27031_13_gram256_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_13_gram257_run0 := by decide +kernel

private theorem box27031_13_gram257_run : box27031_13_gram256_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_13_gram257_run0 :=
  box27031_13_gram257_run0_eq

private def box27031_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram257_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram257_left : Option (Grid 12) := box27031_13_gram257_leftRows.map Grid.ofRows
private theorem box27031_13_gram257_left_eq : splitChild? row27031Orientation.signs box27031_13_gram257_run0 0 0 0 7 (140980850685605) false = box27031_13_gram257_left := by decide +kernel

private def box27031_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram257_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram257_right : Option (Grid 12) := box27031_13_gram257_rightRows.map Grid.ofRows
private theorem box27031_13_gram257_right_eq : splitChild? row27031Orientation.signs box27031_13_gram257_run0 0 0 0 7 (140980850685605) true = box27031_13_gram257_right := by decide +kernel

private def box27031_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram257_left.bind (run row27031Orientation.signs 3 0x90a7a971a270))).map Grid.toRows)
private def box27031_13_gram258_run0 : Option (Grid 12) := box27031_13_gram258_run0Rows.map Grid.ofRows
private theorem box27031_13_gram258_run0_eq : (box27031_13_gram257_left.bind (run row27031Orientation.signs 3 0x90a7a971a270)) = box27031_13_gram258_run0 := by decide +kernel

private theorem box27031_13_gram258_run : box27031_13_gram257_left.bind (run row27031Orientation.signs 3 0x90a7a971a270) = box27031_13_gram258_run0 :=
  box27031_13_gram258_run0_eq

private def box27031_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram258_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram258_left : Option (Grid 12) := box27031_13_gram258_leftRows.map Grid.ofRows
private theorem box27031_13_gram258_left_eq : splitChild? row27031Orientation.signs box27031_13_gram258_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram258_left := by decide +kernel

private def box27031_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram258_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram258_right : Option (Grid 12) := box27031_13_gram258_rightRows.map Grid.ofRows
private theorem box27031_13_gram258_right_eq : splitChild? row27031Orientation.signs box27031_13_gram258_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram258_right := by decide +kernel

private def box27031_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram258_left.bind (run row27031Orientation.signs 15 0x904393729072934192a092a790a49174a97132a0a340a497719473407140))).map Grid.toRows)
private def box27031_13_gram259_run0 : Option (Grid 12) := box27031_13_gram259_run0Rows.map Grid.ofRows
private theorem box27031_13_gram259_run0_eq : (box27031_13_gram258_left.bind (run row27031Orientation.signs 15 0x904393729072934192a092a790a49174a97132a0a340a497719473407140)) = box27031_13_gram259_run0 := by decide +kernel

private theorem box27031_13_gram259_run : box27031_13_gram258_left.bind (run row27031Orientation.signs 15 0x904393729072934192a092a790a49174a97132a0a340a497719473407140) = box27031_13_gram259_run0 :=
  box27031_13_gram259_run0_eq

def box27031_13_gram259 : Tree 12 := .close 15 0x904393729072934192a092a790a49174a97132a0a340a497719473407140
private theorem box27031_13_gram259_checked : box27031_13_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram258_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram259_run (by decide +kernel)

private def box27031_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram258_right.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram260_run0 : Option (Grid 12) := box27031_13_gram260_run0Rows.map Grid.ofRows
private theorem box27031_13_gram260_run0_eq : (box27031_13_gram258_right.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470)) = box27031_13_gram260_run0 := by decide +kernel

private theorem box27031_13_gram260_run : box27031_13_gram258_right.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470) = box27031_13_gram260_run0 :=
  box27031_13_gram260_run0_eq

def box27031_13_gram260 : Tree 12 := .close 7 0x9074907292a092a790a4a974a470
private theorem box27031_13_gram260_checked : box27031_13_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram258_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram260_run (by decide +kernel)

def box27031_13_gram258 : Tree 12 := .split 3 0x90a7a971a270 4 7 (-186300274118918) box27031_13_gram259 box27031_13_gram260
private theorem box27031_13_gram258_checked : box27031_13_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram257_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram258_run box27031_13_gram258_left_eq box27031_13_gram258_right_eq box27031_13_gram259_checked box27031_13_gram260_checked

private def box27031_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram257_right.bind (run row27031Orientation.signs 30 0x90439072934193a092a0a940a3409140a4204297904393729072934192a090a49072a971907132a0a340713092a79174a971a470a270734071407320))).map Grid.toRows)
private def box27031_13_gram261_run0 : Option (Grid 12) := box27031_13_gram261_run0Rows.map Grid.ofRows
private theorem box27031_13_gram261_run0_eq : (box27031_13_gram257_right.bind (run row27031Orientation.signs 30 0x90439072934193a092a0a940a3409140a4204297904393729072934192a090a49072a971907132a0a340713092a79174a971a470a270734071407320)) = box27031_13_gram261_run0 := by decide +kernel

private theorem box27031_13_gram261_run : box27031_13_gram257_right.bind (run row27031Orientation.signs 30 0x90439072934193a092a0a940a3409140a4204297904393729072934192a090a49072a971907132a0a340713092a79174a971a470a270734071407320) = box27031_13_gram261_run0 :=
  box27031_13_gram261_run0_eq

def box27031_13_gram261 : Tree 12 := .close 30 0x90439072934193a092a0a940a3409140a4204297904393729072934192a090a49072a971907132a0a340713092a79174a971a470a270734071407320
private theorem box27031_13_gram261_checked : box27031_13_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram257_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram261_run (by decide +kernel)

def box27031_13_gram257 : Tree 12 := .split 3 0xa130a340a430 0 7 (140980850685605) box27031_13_gram258 box27031_13_gram261
private theorem box27031_13_gram257_checked : box27031_13_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram256_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram257_run box27031_13_gram257_left_eq box27031_13_gram257_right_eq box27031_13_gram258_checked box27031_13_gram261_checked

private def box27031_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram256_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram262_run0 : Option (Grid 12) := box27031_13_gram262_run0Rows.map Grid.ofRows
private theorem box27031_13_gram262_run0_eq : (box27031_13_gram256_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram262_run0 := by decide +kernel

private theorem box27031_13_gram262_run : box27031_13_gram256_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram262_run0 :=
  box27031_13_gram262_run0_eq

private def box27031_13_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram262_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram262_left : Option (Grid 12) := box27031_13_gram262_leftRows.map Grid.ofRows
private theorem box27031_13_gram262_left_eq : splitChild? row27031Orientation.signs box27031_13_gram262_run0 0 0 0 7 (140980850685605) false = box27031_13_gram262_left := by decide +kernel

private def box27031_13_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram262_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram262_right : Option (Grid 12) := box27031_13_gram262_rightRows.map Grid.ofRows
private theorem box27031_13_gram262_right_eq : splitChild? row27031Orientation.signs box27031_13_gram262_run0 0 0 0 7 (140980850685605) true = box27031_13_gram262_right := by decide +kernel

private def box27031_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram262_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_13_gram263_run0 : Option (Grid 12) := box27031_13_gram263_run0Rows.map Grid.ofRows
private theorem box27031_13_gram263_run0_eq : (box27031_13_gram262_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_13_gram263_run0 := by decide +kernel

private theorem box27031_13_gram263_run : box27031_13_gram262_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_13_gram263_run0 :=
  box27031_13_gram263_run0_eq

private def box27031_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram263_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram263_left : Option (Grid 12) := box27031_13_gram263_leftRows.map Grid.ofRows
private theorem box27031_13_gram263_left_eq : splitChild? row27031Orientation.signs box27031_13_gram263_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram263_left := by decide +kernel

private def box27031_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram263_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram263_right : Option (Grid 12) := box27031_13_gram263_rightRows.map Grid.ofRows
private theorem box27031_13_gram263_right_eq : splitChild? row27031Orientation.signs box27031_13_gram263_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram263_right := by decide +kernel

private def box27031_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram263_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470))).map Grid.toRows)
private def box27031_13_gram264_run0 : Option (Grid 12) := box27031_13_gram264_run0Rows.map Grid.ofRows
private theorem box27031_13_gram264_run0_eq : (box27031_13_gram263_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470)) = box27031_13_gram264_run0 := by decide +kernel

private theorem box27031_13_gram264_run : box27031_13_gram263_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470) = box27031_13_gram264_run0 :=
  box27031_13_gram264_run0_eq

def box27031_13_gram264 : Tree 12 := .close 5 0xa094907292a7a974a470
private theorem box27031_13_gram264_checked : box27031_13_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram263_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram264_run (by decide +kernel)

private def box27031_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram263_right.bind (run row27031Orientation.signs 4 0x7240429792a7a974))).map Grid.toRows)
private def box27031_13_gram265_run0 : Option (Grid 12) := box27031_13_gram265_run0Rows.map Grid.ofRows
private theorem box27031_13_gram265_run0_eq : (box27031_13_gram263_right.bind (run row27031Orientation.signs 4 0x7240429792a7a974)) = box27031_13_gram265_run0 := by decide +kernel

private theorem box27031_13_gram265_run : box27031_13_gram263_right.bind (run row27031Orientation.signs 4 0x7240429792a7a974) = box27031_13_gram265_run0 :=
  box27031_13_gram265_run0_eq

def box27031_13_gram265 : Tree 12 := .close 4 0x7240429792a7a974
private theorem box27031_13_gram265_checked : box27031_13_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram263_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram265_run (by decide +kernel)

def box27031_13_gram263 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-186300274118918) box27031_13_gram264 box27031_13_gram265
private theorem box27031_13_gram263_checked : box27031_13_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram262_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram263_run box27031_13_gram263_left_eq box27031_13_gram263_right_eq box27031_13_gram264_checked box27031_13_gram265_checked

private def box27031_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram262_right.bind (run row27031Orientation.signs 16 0x974292a042a0a940a240a420429792a4907292a790a4a974907142a0a470a270))).map Grid.toRows)
private def box27031_13_gram266_run0 : Option (Grid 12) := box27031_13_gram266_run0Rows.map Grid.ofRows
private theorem box27031_13_gram266_run0_eq : (box27031_13_gram262_right.bind (run row27031Orientation.signs 16 0x974292a042a0a940a240a420429792a4907292a790a4a974907142a0a470a270)) = box27031_13_gram266_run0 := by decide +kernel

private theorem box27031_13_gram266_run : box27031_13_gram262_right.bind (run row27031Orientation.signs 16 0x974292a042a0a940a240a420429792a4907292a790a4a974907142a0a470a270) = box27031_13_gram266_run0 :=
  box27031_13_gram266_run0_eq

def box27031_13_gram266 : Tree 12 := .close 16 0x974292a042a0a940a240a420429792a4907292a790a4a974907142a0a470a270
private theorem box27031_13_gram266_checked : box27031_13_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram262_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram266_run (by decide +kernel)

def box27031_13_gram262 : Tree 12 := .split 1 0xa430 0 7 (140980850685605) box27031_13_gram263 box27031_13_gram266
private theorem box27031_13_gram262_checked : box27031_13_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram256_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram262_run box27031_13_gram262_left_eq box27031_13_gram262_right_eq box27031_13_gram263_checked box27031_13_gram266_checked

def box27031_13_gram256 : Tree 12 := .split 5 0x917442a7a49771947140 0 10 (-45965854063985) box27031_13_gram257 box27031_13_gram262
private theorem box27031_13_gram256_checked : box27031_13_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram255_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram256_run box27031_13_gram256_left_eq box27031_13_gram256_right_eq box27031_13_gram257_checked box27031_13_gram262_checked

private theorem box27031_13_gram267_run : box27031_13_gram255_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram255_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram255_right

private def box27031_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram255_right 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram267_left : Option (Grid 12) := box27031_13_gram267_leftRows.map Grid.ofRows
private theorem box27031_13_gram267_left_eq : splitChild? row27031Orientation.signs box27031_13_gram255_right 0 0 0 10 (-45965854063985) false = box27031_13_gram267_left := by decide +kernel

private def box27031_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram255_right 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram267_right : Option (Grid 12) := box27031_13_gram267_rightRows.map Grid.ofRows
private theorem box27031_13_gram267_right_eq : splitChild? row27031Orientation.signs box27031_13_gram255_right 0 0 0 10 (-45965854063985) true = box27031_13_gram267_right := by decide +kernel

private def box27031_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram267_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram268_run0 : Option (Grid 12) := box27031_13_gram268_run0Rows.map Grid.ofRows
private theorem box27031_13_gram268_run0_eq : (box27031_13_gram267_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram268_run0 := by decide +kernel

private theorem box27031_13_gram268_run : box27031_13_gram267_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram268_run0 :=
  box27031_13_gram268_run0_eq

private def box27031_13_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram268_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram268_left : Option (Grid 12) := box27031_13_gram268_leftRows.map Grid.ofRows
private theorem box27031_13_gram268_left_eq : splitChild? row27031Orientation.signs box27031_13_gram268_run0 0 0 0 7 (140980850685605) false = box27031_13_gram268_left := by decide +kernel

private def box27031_13_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram268_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram268_right : Option (Grid 12) := box27031_13_gram268_rightRows.map Grid.ofRows
private theorem box27031_13_gram268_right_eq : splitChild? row27031Orientation.signs box27031_13_gram268_run0 0 0 0 7 (140980850685605) true = box27031_13_gram268_right := by decide +kernel

private def box27031_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram268_left.bind (run row27031Orientation.signs 14 0x429792a1a971917471407130734073a0a340a140214042a0a470a270))).map Grid.toRows)
private def box27031_13_gram269_run0 : Option (Grid 12) := box27031_13_gram269_run0Rows.map Grid.ofRows
private theorem box27031_13_gram269_run0_eq : (box27031_13_gram268_left.bind (run row27031Orientation.signs 14 0x429792a1a971917471407130734073a0a340a140214042a0a470a270)) = box27031_13_gram269_run0 := by decide +kernel

private theorem box27031_13_gram269_run : box27031_13_gram268_left.bind (run row27031Orientation.signs 14 0x429792a1a971917471407130734073a0a340a140214042a0a470a270) = box27031_13_gram269_run0 :=
  box27031_13_gram269_run0_eq

def box27031_13_gram269 : Tree 12 := .close 14 0x429792a1a971917471407130734073a0a340a140214042a0a470a270
private theorem box27031_13_gram269_checked : box27031_13_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram268_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram269_run (by decide +kernel)

private def box27031_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram268_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram270_run0 : Option (Grid 12) := box27031_13_gram270_run0Rows.map Grid.ofRows
private theorem box27031_13_gram270_run0_eq : (box27031_13_gram268_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram270_run0 := by decide +kernel

private theorem box27031_13_gram270_run : box27031_13_gram268_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram270_run0 :=
  box27031_13_gram270_run0_eq

private def box27031_13_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram270_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram270_left : Option (Grid 12) := box27031_13_gram270_leftRows.map Grid.ofRows
private theorem box27031_13_gram270_left_eq : splitChild? row27031Orientation.signs box27031_13_gram270_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram270_left := by decide +kernel

private def box27031_13_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram270_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram270_right : Option (Grid 12) := box27031_13_gram270_rightRows.map Grid.ofRows
private theorem box27031_13_gram270_right_eq : splitChild? row27031Orientation.signs box27031_13_gram270_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram270_right := by decide +kernel

private def box27031_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram270_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470))).map Grid.toRows)
private def box27031_13_gram271_run0 : Option (Grid 12) := box27031_13_gram271_run0Rows.map Grid.ofRows
private theorem box27031_13_gram271_run0_eq : (box27031_13_gram270_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470)) = box27031_13_gram271_run0 := by decide +kernel

private theorem box27031_13_gram271_run : box27031_13_gram270_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470) = box27031_13_gram271_run0 :=
  box27031_13_gram271_run0_eq

def box27031_13_gram271 : Tree 12 := .close 6 0x7240429792a7a97442a0a470
private theorem box27031_13_gram271_checked : box27031_13_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram270_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram271_run (by decide +kernel)

private def box27031_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram270_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140))).map Grid.toRows)
private def box27031_13_gram272_run0 : Option (Grid 12) := box27031_13_gram272_run0Rows.map Grid.ofRows
private theorem box27031_13_gram272_run0_eq : (box27031_13_gram270_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140)) = box27031_13_gram272_run0 := by decide +kernel

private theorem box27031_13_gram272_run : box27031_13_gram270_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140) = box27031_13_gram272_run0 :=
  box27031_13_gram272_run0_eq

def box27031_13_gram272 : Tree 12 := .close 10 0xa094907292a1a971a1402140917442a0a4707140
private theorem box27031_13_gram272_checked : box27031_13_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram270_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram272_run (by decide +kernel)

def box27031_13_gram270 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram271 box27031_13_gram272
private theorem box27031_13_gram270_checked : box27031_13_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram268_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram270_run box27031_13_gram270_left_eq box27031_13_gram270_right_eq box27031_13_gram271_checked box27031_13_gram272_checked

def box27031_13_gram268 : Tree 12 := .split 1 0xa430 0 7 (140980850685605) box27031_13_gram269 box27031_13_gram270
private theorem box27031_13_gram268_checked : box27031_13_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram267_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram268_run box27031_13_gram268_left_eq box27031_13_gram268_right_eq box27031_13_gram269_checked box27031_13_gram270_checked

private def box27031_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram267_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram273_run0 : Option (Grid 12) := box27031_13_gram273_run0Rows.map Grid.ofRows
private theorem box27031_13_gram273_run0_eq : (box27031_13_gram267_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram273_run0 := by decide +kernel

private theorem box27031_13_gram273_run : box27031_13_gram267_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram273_run0 :=
  box27031_13_gram273_run0_eq

private def box27031_13_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram273_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram273_left : Option (Grid 12) := box27031_13_gram273_leftRows.map Grid.ofRows
private theorem box27031_13_gram273_left_eq : splitChild? row27031Orientation.signs box27031_13_gram273_run0 0 0 0 7 (140980850685605) false = box27031_13_gram273_left := by decide +kernel

private def box27031_13_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram273_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram273_right : Option (Grid 12) := box27031_13_gram273_rightRows.map Grid.ofRows
private theorem box27031_13_gram273_right_eq : splitChild? row27031Orientation.signs box27031_13_gram273_run0 0 0 0 7 (140980850685605) true = box27031_13_gram273_right := by decide +kernel

private def box27031_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram273_left.bind (run row27031Orientation.signs 20 0x72407420429792a0907292a1a97190719174714071307340a13073a0a340a140214042a0a470a270))).map Grid.toRows)
private def box27031_13_gram274_run0 : Option (Grid 12) := box27031_13_gram274_run0Rows.map Grid.ofRows
private theorem box27031_13_gram274_run0_eq : (box27031_13_gram273_left.bind (run row27031Orientation.signs 20 0x72407420429792a0907292a1a97190719174714071307340a13073a0a340a140214042a0a470a270)) = box27031_13_gram274_run0 := by decide +kernel

private theorem box27031_13_gram274_run : box27031_13_gram273_left.bind (run row27031Orientation.signs 20 0x72407420429792a0907292a1a97190719174714071307340a13073a0a340a140214042a0a470a270) = box27031_13_gram274_run0 :=
  box27031_13_gram274_run0_eq

def box27031_13_gram274 : Tree 12 := .close 20 0x72407420429792a0907292a1a97190719174714071307340a13073a0a340a140214042a0a470a270
private theorem box27031_13_gram274_checked : box27031_13_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram273_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram274_run (by decide +kernel)

private def box27031_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram273_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram275_run0 : Option (Grid 12) := box27031_13_gram275_run0Rows.map Grid.ofRows
private theorem box27031_13_gram275_run0_eq : (box27031_13_gram273_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram275_run0 := by decide +kernel

private theorem box27031_13_gram275_run : box27031_13_gram273_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram275_run0 :=
  box27031_13_gram275_run0_eq

private def box27031_13_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram275_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram275_left : Option (Grid 12) := box27031_13_gram275_leftRows.map Grid.ofRows
private theorem box27031_13_gram275_left_eq : splitChild? row27031Orientation.signs box27031_13_gram275_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram275_left := by decide +kernel

private def box27031_13_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram275_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram275_right : Option (Grid 12) := box27031_13_gram275_rightRows.map Grid.ofRows
private theorem box27031_13_gram275_right_eq : splitChild? row27031Orientation.signs box27031_13_gram275_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram275_right := by decide +kernel

private def box27031_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram275_left.bind (run row27031Orientation.signs 9 0xa0949074907292a092a790a4a9749074a470))).map Grid.toRows)
private def box27031_13_gram276_run0 : Option (Grid 12) := box27031_13_gram276_run0Rows.map Grid.ofRows
private theorem box27031_13_gram276_run0_eq : (box27031_13_gram275_left.bind (run row27031Orientation.signs 9 0xa0949074907292a092a790a4a9749074a470)) = box27031_13_gram276_run0 := by decide +kernel

private theorem box27031_13_gram276_run : box27031_13_gram275_left.bind (run row27031Orientation.signs 9 0xa0949074907292a092a790a4a9749074a470) = box27031_13_gram276_run0 :=
  box27031_13_gram276_run0_eq

def box27031_13_gram276 : Tree 12 := .close 9 0xa0949074907292a092a790a4a9749074a470
private theorem box27031_13_gram276_checked : box27031_13_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram275_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram276_run (by decide +kernel)

private def box27031_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram275_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a9749074a470))).map Grid.toRows)
private def box27031_13_gram277_run0 : Option (Grid 12) := box27031_13_gram277_run0Rows.map Grid.ofRows
private theorem box27031_13_gram277_run0_eq : (box27031_13_gram275_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a9749074a470)) = box27031_13_gram277_run0 := by decide +kernel

private theorem box27031_13_gram277_run : box27031_13_gram275_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a9749074a470) = box27031_13_gram277_run0 :=
  box27031_13_gram277_run0_eq

def box27031_13_gram277 : Tree 12 := .close 8 0x9074907292a092a790a4a9749074a470
private theorem box27031_13_gram277_checked : box27031_13_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram275_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram277_run (by decide +kernel)

def box27031_13_gram275 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram276 box27031_13_gram277
private theorem box27031_13_gram275_checked : box27031_13_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram273_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram275_run box27031_13_gram275_left_eq box27031_13_gram275_right_eq box27031_13_gram276_checked box27031_13_gram277_checked

def box27031_13_gram273 : Tree 12 := .split 1 0xa430 0 7 (140980850685605) box27031_13_gram274 box27031_13_gram275
private theorem box27031_13_gram273_checked : box27031_13_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram267_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram273_run box27031_13_gram273_left_eq box27031_13_gram273_right_eq box27031_13_gram274_checked box27031_13_gram275_checked

def box27031_13_gram267 : Tree 12 := .split 0 0x0 0 10 (-45965854063985) box27031_13_gram268 box27031_13_gram273
private theorem box27031_13_gram267_checked : box27031_13_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram255_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram267_run box27031_13_gram267_left_eq box27031_13_gram267_right_eq box27031_13_gram268_checked box27031_13_gram273_checked

def box27031_13_gram255 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram256 box27031_13_gram267
private theorem box27031_13_gram255_checked : box27031_13_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram254_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram255_run box27031_13_gram255_left_eq box27031_13_gram255_right_eq box27031_13_gram256_checked box27031_13_gram267_checked

private def box27031_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram254_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_13_gram278_run0 : Option (Grid 12) := box27031_13_gram278_run0Rows.map Grid.ofRows
private theorem box27031_13_gram278_run0_eq : (box27031_13_gram254_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_13_gram278_run0 := by decide +kernel

private theorem box27031_13_gram278_run : box27031_13_gram254_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_13_gram278_run0 :=
  box27031_13_gram278_run0_eq

private def box27031_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram278_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram278_left : Option (Grid 12) := box27031_13_gram278_leftRows.map Grid.ofRows
private theorem box27031_13_gram278_left_eq : splitChild? row27031Orientation.signs box27031_13_gram278_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram278_left := by decide +kernel

private def box27031_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram278_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram278_right : Option (Grid 12) := box27031_13_gram278_rightRows.map Grid.ofRows
private theorem box27031_13_gram278_right_eq : splitChild? row27031Orientation.signs box27031_13_gram278_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram278_right := by decide +kernel

private def box27031_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram278_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_13_gram279_run0 : Option (Grid 12) := box27031_13_gram279_run0Rows.map Grid.ofRows
private theorem box27031_13_gram279_run0_eq : (box27031_13_gram278_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_13_gram279_run0 := by decide +kernel

private theorem box27031_13_gram279_run : box27031_13_gram278_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_13_gram279_run0 :=
  box27031_13_gram279_run0_eq

def box27031_13_gram279 : Tree 12 := .close 1 0x7043
private theorem box27031_13_gram279_checked : box27031_13_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram278_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram279_run (by decide +kernel)

private theorem box27031_13_gram280_run : box27031_13_gram278_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram278_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram278_right

private def box27031_13_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram278_right 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram280_left : Option (Grid 12) := box27031_13_gram280_leftRows.map Grid.ofRows
private theorem box27031_13_gram280_left_eq : splitChild? row27031Orientation.signs box27031_13_gram278_right 0 0 0 7 (186300274118917) false = box27031_13_gram280_left := by decide +kernel

private def box27031_13_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram278_right 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram280_right : Option (Grid 12) := box27031_13_gram280_rightRows.map Grid.ofRows
private theorem box27031_13_gram280_right_eq : splitChild? row27031Orientation.signs box27031_13_gram278_right 0 0 0 7 (186300274118917) true = box27031_13_gram280_right := by decide +kernel

private def box27031_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram280_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304273a072a27032707340))).map Grid.toRows)
private def box27031_13_gram281_run0 : Option (Grid 12) := box27031_13_gram281_run0Rows.map Grid.ofRows
private theorem box27031_13_gram281_run0_eq : (box27031_13_gram280_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304273a072a27032707340)) = box27031_13_gram281_run0 := by decide +kernel

private theorem box27031_13_gram281_run : box27031_13_gram280_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304273a072a27032707340) = box27031_13_gram281_run0 :=
  box27031_13_gram281_run0_eq

private def box27031_13_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram281_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram281_left : Option (Grid 12) := box27031_13_gram281_leftRows.map Grid.ofRows
private theorem box27031_13_gram281_left_eq : splitChild? row27031Orientation.signs box27031_13_gram281_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram281_left := by decide +kernel

private def box27031_13_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram281_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram281_right : Option (Grid 12) := box27031_13_gram281_rightRows.map Grid.ofRows
private theorem box27031_13_gram281_right_eq : splitChild? row27031Orientation.signs box27031_13_gram281_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram281_right := by decide +kernel

private def box27031_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram281_left.bind (run row27031Orientation.signs 13 0x214021304297219792a09174907292a790a77194a974a4707140))).map Grid.toRows)
private def box27031_13_gram282_run0 : Option (Grid 12) := box27031_13_gram282_run0Rows.map Grid.ofRows
private theorem box27031_13_gram282_run0_eq : (box27031_13_gram281_left.bind (run row27031Orientation.signs 13 0x214021304297219792a09174907292a790a77194a974a4707140)) = box27031_13_gram282_run0 := by decide +kernel

private theorem box27031_13_gram282_run : box27031_13_gram281_left.bind (run row27031Orientation.signs 13 0x214021304297219792a09174907292a790a77194a974a4707140) = box27031_13_gram282_run0 :=
  box27031_13_gram282_run0_eq

def box27031_13_gram282 : Tree 12 := .close 13 0x214021304297219792a09174907292a790a77194a974a4707140
private theorem box27031_13_gram282_checked : box27031_13_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram281_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram282_run (by decide +kernel)

private def box27031_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram281_right.bind (run row27031Orientation.signs 7 0x7240429792319341213091747140))).map Grid.toRows)
private def box27031_13_gram283_run0 : Option (Grid 12) := box27031_13_gram283_run0Rows.map Grid.ofRows
private theorem box27031_13_gram283_run0_eq : (box27031_13_gram281_right.bind (run row27031Orientation.signs 7 0x7240429792319341213091747140)) = box27031_13_gram283_run0 := by decide +kernel

private theorem box27031_13_gram283_run : box27031_13_gram281_right.bind (run row27031Orientation.signs 7 0x7240429792319341213091747140) = box27031_13_gram283_run0 :=
  box27031_13_gram283_run0_eq

def box27031_13_gram283 : Tree 12 := .close 7 0x7240429792319341213091747140
private theorem box27031_13_gram283_checked : box27031_13_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram281_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram283_run (by decide +kernel)

def box27031_13_gram281 : Tree 12 := .split 8 0x42a0a270a4304273a072a27032707340 4 7 (-140980850685607) box27031_13_gram282 box27031_13_gram283
private theorem box27031_13_gram281_checked : box27031_13_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram280_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram281_run box27031_13_gram281_left_eq box27031_13_gram281_right_eq box27031_13_gram282_checked box27031_13_gram283_checked

private def box27031_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram280_right.bind (run row27031Orientation.signs 16 0x429792a4a97442a0a470a270a430743070a2a072a270734070a2a072a2707320))).map Grid.toRows)
private def box27031_13_gram284_run0 : Option (Grid 12) := box27031_13_gram284_run0Rows.map Grid.ofRows
private theorem box27031_13_gram284_run0_eq : (box27031_13_gram280_right.bind (run row27031Orientation.signs 16 0x429792a4a97442a0a470a270a430743070a2a072a270734070a2a072a2707320)) = box27031_13_gram284_run0 := by decide +kernel

private theorem box27031_13_gram284_run : box27031_13_gram280_right.bind (run row27031Orientation.signs 16 0x429792a4a97442a0a470a270a430743070a2a072a270734070a2a072a2707320) = box27031_13_gram284_run0 :=
  box27031_13_gram284_run0_eq

def box27031_13_gram284 : Tree 12 := .close 16 0x429792a4a97442a0a470a270a430743070a2a072a270734070a2a072a2707320
private theorem box27031_13_gram284_checked : box27031_13_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram280_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram284_run (by decide +kernel)

def box27031_13_gram280 : Tree 12 := .split 0 0x0 0 7 (186300274118917) box27031_13_gram281 box27031_13_gram284
private theorem box27031_13_gram280_checked : box27031_13_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram278_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram280_run box27031_13_gram280_left_eq box27031_13_gram280_right_eq box27031_13_gram281_checked box27031_13_gram284_checked

def box27031_13_gram278 : Tree 12 := .split 1 0x7320 4 7 (-163640562402262) box27031_13_gram279 box27031_13_gram280
private theorem box27031_13_gram278_checked : box27031_13_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram254_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram278_run box27031_13_gram278_left_eq box27031_13_gram278_right_eq box27031_13_gram279_checked box27031_13_gram280_checked

def box27031_13_gram254 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box27031_13_gram255 box27031_13_gram278
private theorem box27031_13_gram254_checked : box27031_13_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram208_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram254_run box27031_13_gram254_left_eq box27031_13_gram254_right_eq box27031_13_gram255_checked box27031_13_gram278_checked

def box27031_13_gram208 : Tree 12 := .split 2 0xa4977194 0 10 (-69250730031355) box27031_13_gram209 box27031_13_gram254
theorem box27031_13_gram208_checked : box27031_13_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram208_run box27031_13_gram208_left_eq box27031_13_gram208_right_eq box27031_13_gram209_checked box27031_13_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
