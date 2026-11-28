module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram203_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_14_gram204_run0 : Option (Grid 12) := box27031_14_gram204_run0Rows.map Grid.ofRows
private theorem box27031_14_gram204_run0_eq : (box27031_14_gram203_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_14_gram204_run0 := by decide +kernel

private theorem box27031_14_gram204_run : box27031_14_gram203_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_14_gram204_run0 :=
  box27031_14_gram204_run0_eq

private def box27031_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram204_run0 0 0 0 10 (-69947537724179) false).map Grid.toRows)
private def box27031_14_gram204_left : Option (Grid 12) := box27031_14_gram204_leftRows.map Grid.ofRows
private theorem box27031_14_gram204_left_eq : splitChild? row27031Orientation.signs box27031_14_gram204_run0 0 0 0 10 (-69947537724179) false = box27031_14_gram204_left := by decide +kernel

private def box27031_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram204_run0 0 0 0 10 (-69947537724179) true).map Grid.toRows)
private def box27031_14_gram204_right : Option (Grid 12) := box27031_14_gram204_rightRows.map Grid.ofRows
private theorem box27031_14_gram204_right_eq : splitChild? row27031Orientation.signs box27031_14_gram204_run0 0 0 0 10 (-69947537724179) true = box27031_14_gram204_right := by decide +kernel

private theorem box27031_14_gram205_run : box27031_14_gram204_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram204_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram204_left

private def box27031_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram204_left 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box27031_14_gram205_left : Option (Grid 12) := box27031_14_gram205_leftRows.map Grid.ofRows
private theorem box27031_14_gram205_left_eq : splitChild? row27031Orientation.signs box27031_14_gram204_left 0 0 0 7 (164191656871557) false = box27031_14_gram205_left := by decide +kernel

private def box27031_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram204_left 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box27031_14_gram205_right : Option (Grid 12) := box27031_14_gram205_rightRows.map Grid.ofRows
private theorem box27031_14_gram205_right_eq : splitChild? row27031Orientation.signs box27031_14_gram204_left 0 0 0 7 (164191656871557) true = box27031_14_gram205_right := by decide +kernel

private theorem box27031_14_gram206_run : box27031_14_gram205_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram205_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram205_left

private def box27031_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram205_left 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram206_left : Option (Grid 12) := box27031_14_gram206_leftRows.map Grid.ofRows
private theorem box27031_14_gram206_left_eq : splitChild? row27031Orientation.signs box27031_14_gram205_left 0 0 4 7 (-164191656871557) false = box27031_14_gram206_left := by decide +kernel

private def box27031_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram205_left 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram206_right : Option (Grid 12) := box27031_14_gram206_rightRows.map Grid.ofRows
private theorem box27031_14_gram206_right_eq : splitChild? row27031Orientation.signs box27031_14_gram205_left 0 0 4 7 (-164191656871557) true = box27031_14_gram206_right := by decide +kernel

private def box27031_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram206_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_14_gram207_run0 : Option (Grid 12) := box27031_14_gram207_run0Rows.map Grid.ofRows
private theorem box27031_14_gram207_run0_eq : (box27031_14_gram206_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_14_gram207_run0 := by decide +kernel

private theorem box27031_14_gram207_run : box27031_14_gram206_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_14_gram207_run0 :=
  box27031_14_gram207_run0_eq

private def box27031_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram207_run0 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram207_left : Option (Grid 12) := box27031_14_gram207_leftRows.map Grid.ofRows
private theorem box27031_14_gram207_left_eq : splitChild? row27031Orientation.signs box27031_14_gram207_run0 0 0 0 10 (-93177851727234) false = box27031_14_gram207_left := by decide +kernel

private def box27031_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram207_run0 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram207_right : Option (Grid 12) := box27031_14_gram207_rightRows.map Grid.ofRows
private theorem box27031_14_gram207_right_eq : splitChild? row27031Orientation.signs box27031_14_gram207_run0 0 0 0 10 (-93177851727234) true = box27031_14_gram207_right := by decide +kernel

private def box27031_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram207_left.bind (run row27031Orientation.signs 2 0xa340a430))).map Grid.toRows)
private def box27031_14_gram208_run0 : Option (Grid 12) := box27031_14_gram208_run0Rows.map Grid.ofRows
private theorem box27031_14_gram208_run0_eq : (box27031_14_gram207_left.bind (run row27031Orientation.signs 2 0xa340a430)) = box27031_14_gram208_run0 := by decide +kernel

private theorem box27031_14_gram208_run : box27031_14_gram207_left.bind (run row27031Orientation.signs 2 0xa340a430) = box27031_14_gram208_run0 :=
  box27031_14_gram208_run0_eq

private def box27031_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram208_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram208_left : Option (Grid 12) := box27031_14_gram208_leftRows.map Grid.ofRows
private theorem box27031_14_gram208_left_eq : splitChild? row27031Orientation.signs box27031_14_gram208_run0 0 0 0 7 (141622774436082) false = box27031_14_gram208_left := by decide +kernel

private def box27031_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram208_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram208_right : Option (Grid 12) := box27031_14_gram208_rightRows.map Grid.ofRows
private theorem box27031_14_gram208_right_eq : splitChild? row27031Orientation.signs box27031_14_gram208_run0 0 0 0 7 (141622774436082) true = box27031_14_gram208_right := by decide +kernel

private def box27031_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram208_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_14_gram209_run0 : Option (Grid 12) := box27031_14_gram209_run0Rows.map Grid.ofRows
private theorem box27031_14_gram209_run0_eq : (box27031_14_gram208_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_14_gram209_run0 := by decide +kernel

private theorem box27031_14_gram209_run : box27031_14_gram208_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_14_gram209_run0 :=
  box27031_14_gram209_run0_eq

private def box27031_14_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram209_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram209_left : Option (Grid 12) := box27031_14_gram209_leftRows.map Grid.ofRows
private theorem box27031_14_gram209_left_eq : splitChild? row27031Orientation.signs box27031_14_gram209_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram209_left := by decide +kernel

private def box27031_14_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram209_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram209_right : Option (Grid 12) := box27031_14_gram209_rightRows.map Grid.ofRows
private theorem box27031_14_gram209_right_eq : splitChild? row27031Orientation.signs box27031_14_gram209_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram209_right := by decide +kernel

private def box27031_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram209_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341917432a0719473407140))).map Grid.toRows)
private def box27031_14_gram210_run0 : Option (Grid 12) := box27031_14_gram210_run0Rows.map Grid.ofRows
private theorem box27031_14_gram210_run0_eq : (box27031_14_gram209_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341917432a0719473407140)) = box27031_14_gram210_run0 := by decide +kernel

private theorem box27031_14_gram210_run : box27031_14_gram209_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341917432a0719473407140) = box27031_14_gram210_run0 :=
  box27031_14_gram210_run0_eq

def box27031_14_gram210 : Tree 12 := .close 12 0x90439372907292a1a97190719341917432a0719473407140
private theorem box27031_14_gram210_checked : box27031_14_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram209_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram210_run (by decide +kernel)

private def box27031_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram209_right.bind (run row27031Orientation.signs 10 0x913093109074907292a1a9719071934191747140))).map Grid.toRows)
private def box27031_14_gram211_run0 : Option (Grid 12) := box27031_14_gram211_run0Rows.map Grid.ofRows
private theorem box27031_14_gram211_run0_eq : (box27031_14_gram209_right.bind (run row27031Orientation.signs 10 0x913093109074907292a1a9719071934191747140)) = box27031_14_gram211_run0 := by decide +kernel

private theorem box27031_14_gram211_run : box27031_14_gram209_right.bind (run row27031Orientation.signs 10 0x913093109074907292a1a9719071934191747140) = box27031_14_gram211_run0 :=
  box27031_14_gram211_run0_eq

def box27031_14_gram211 : Tree 12 := .close 10 0x913093109074907292a1a9719071934191747140
private theorem box27031_14_gram211_checked : box27031_14_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram209_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram211_run (by decide +kernel)

def box27031_14_gram209 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-186760539307032) box27031_14_gram210 box27031_14_gram211
private theorem box27031_14_gram209_checked : box27031_14_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram208_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram209_run box27031_14_gram209_left_eq box27031_14_gram209_right_eq box27031_14_gram210_checked box27031_14_gram211_checked

private def box27031_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram208_right.bind (run row27031Orientation.signs 32 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340429792a491a490a421434231a4902130429792a490a4907292a1a97190719341423132a0a430a13071302130a3204297917442a032a0a370a270734071407320))).map Grid.toRows)
private def box27031_14_gram212_run0 : Option (Grid 12) := box27031_14_gram212_run0Rows.map Grid.ofRows
private theorem box27031_14_gram212_run0_eq : (box27031_14_gram208_right.bind (run row27031Orientation.signs 32 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340429792a491a490a421434231a4902130429792a490a4907292a1a97190719341423132a0a430a13071302130a3204297917442a032a0a370a270734071407320)) = box27031_14_gram212_run0 := by decide +kernel

private def box27031_14_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram212_run0.bind (run row27031Orientation.signs 21 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340))).map Grid.toRows)
private def box27031_14_gram212_run32 : Option (Grid 12) := box27031_14_gram212_run32Rows.map Grid.ofRows
private theorem box27031_14_gram212_run32_eq : (box27031_14_gram212_run0.bind (run row27031Orientation.signs 21 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340)) = box27031_14_gram212_run32 := by decide +kernel

private theorem box27031_14_gram212_run : box27031_14_gram208_right.bind (run row27031Orientation.signs 53 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340429792a491a490a421434231a4902130429792a490a4907292a1a97190719341423132a0a430a13071302130a3204297917442a032a0a370a270734071407320) = box27031_14_gram212_run32 :=
  run_from_eq row27031Orientation.signs 32 21 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340429792a491a490a421434231a4902130429792a490a4907292a1a97190719341423132a0a430a13071302130a3204297917442a032a0a370a270734071407320 box27031_14_gram212_run0_eq (box27031_14_gram212_run32_eq)

def box27031_14_gram212 : Tree 12 := .close 53 0x319493729172713292a1a971324091402140213042103210429792a42143904393729072423132a0a340429792a491a490a421434231a4902130429792a490a4907292a1a97190719341423132a0a430a13071302130a3204297917442a032a0a370a270734071407320
private theorem box27031_14_gram212_checked : box27031_14_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram212_run (by decide +kernel)

def box27031_14_gram208 : Tree 12 := .split 2 0xa340a430 0 7 (141622774436082) box27031_14_gram209 box27031_14_gram212
private theorem box27031_14_gram208_checked : box27031_14_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram207_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram208_run box27031_14_gram208_left_eq box27031_14_gram208_right_eq box27031_14_gram209_checked box27031_14_gram212_checked

private def box27031_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram207_right.bind (run row27031Orientation.signs 6 0x4230a13032a0a270a340a430))).map Grid.toRows)
private def box27031_14_gram213_run0 : Option (Grid 12) := box27031_14_gram213_run0Rows.map Grid.ofRows
private theorem box27031_14_gram213_run0_eq : (box27031_14_gram207_right.bind (run row27031Orientation.signs 6 0x4230a13032a0a270a340a430)) = box27031_14_gram213_run0 := by decide +kernel

private theorem box27031_14_gram213_run : box27031_14_gram207_right.bind (run row27031Orientation.signs 6 0x4230a13032a0a270a340a430) = box27031_14_gram213_run0 :=
  box27031_14_gram213_run0_eq

private def box27031_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram213_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram213_left : Option (Grid 12) := box27031_14_gram213_leftRows.map Grid.ofRows
private theorem box27031_14_gram213_left_eq : splitChild? row27031Orientation.signs box27031_14_gram213_run0 0 0 0 7 (141622774436082) false = box27031_14_gram213_left := by decide +kernel

private def box27031_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram213_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram213_right : Option (Grid 12) := box27031_14_gram213_rightRows.map Grid.ofRows
private theorem box27031_14_gram213_right_eq : splitChild? row27031Orientation.signs box27031_14_gram213_run0 0 0 0 7 (141622774436082) true = box27031_14_gram213_right := by decide +kernel

private def box27031_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram213_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270))).map Grid.toRows)
private def box27031_14_gram214_run0 : Option (Grid 12) := box27031_14_gram214_run0Rows.map Grid.ofRows
private theorem box27031_14_gram214_run0_eq : (box27031_14_gram213_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270)) = box27031_14_gram214_run0 := by decide +kernel

private theorem box27031_14_gram214_run : box27031_14_gram213_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270) = box27031_14_gram214_run0 :=
  box27031_14_gram214_run0_eq

private def box27031_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram214_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram214_left : Option (Grid 12) := box27031_14_gram214_leftRows.map Grid.ofRows
private theorem box27031_14_gram214_left_eq : splitChild? row27031Orientation.signs box27031_14_gram214_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram214_left := by decide +kernel

private def box27031_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram214_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram214_right : Option (Grid 12) := box27031_14_gram214_rightRows.map Grid.ofRows
private theorem box27031_14_gram214_right_eq : splitChild? row27031Orientation.signs box27031_14_gram214_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram214_right := by decide +kernel

private def box27031_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram214_left.bind (run row27031Orientation.signs 14 0x904393729072934192a09174907292a1a97190717194917473407140))).map Grid.toRows)
private def box27031_14_gram215_run0 : Option (Grid 12) := box27031_14_gram215_run0Rows.map Grid.ofRows
private theorem box27031_14_gram215_run0_eq : (box27031_14_gram214_left.bind (run row27031Orientation.signs 14 0x904393729072934192a09174907292a1a97190717194917473407140)) = box27031_14_gram215_run0 := by decide +kernel

private theorem box27031_14_gram215_run : box27031_14_gram214_left.bind (run row27031Orientation.signs 14 0x904393729072934192a09174907292a1a97190717194917473407140) = box27031_14_gram215_run0 :=
  box27031_14_gram215_run0_eq

def box27031_14_gram215 : Tree 12 := .close 14 0x904393729072934192a09174907292a1a97190717194917473407140
private theorem box27031_14_gram215_checked : box27031_14_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram214_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram215_run (by decide +kernel)

private def box27031_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram214_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140))).map Grid.toRows)
private def box27031_14_gram216_run0 : Option (Grid 12) := box27031_14_gram216_run0Rows.map Grid.ofRows
private theorem box27031_14_gram216_run0_eq : (box27031_14_gram214_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140)) = box27031_14_gram216_run0 := by decide +kernel

private theorem box27031_14_gram216_run : box27031_14_gram214_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140) = box27031_14_gram216_run0 :=
  box27031_14_gram216_run0_eq

def box27031_14_gram216 : Tree 12 := .close 7 0x43212140429792a1a97191747140
private theorem box27031_14_gram216_checked : box27031_14_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram214_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram216_run (by decide +kernel)

def box27031_14_gram214 : Tree 12 := .split 4 0x4231213032a0a270 4 7 (-186760539307032) box27031_14_gram215 box27031_14_gram216
private theorem box27031_14_gram214_checked : box27031_14_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram214_run box27031_14_gram214_left_eq box27031_14_gram214_right_eq box27031_14_gram215_checked box27031_14_gram216_checked

private def box27031_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram213_right.bind (run row27031Orientation.signs 32 0x312021404297924321439372423132a0a340429792a44231a4902143907292a04297a9719071934192a091749072a97190717130213092a79174a97132a0a270734071407320))).map Grid.toRows)
private def box27031_14_gram217_run0 : Option (Grid 12) := box27031_14_gram217_run0Rows.map Grid.ofRows
private theorem box27031_14_gram217_run0_eq : (box27031_14_gram213_right.bind (run row27031Orientation.signs 32 0x312021404297924321439372423132a0a340429792a44231a4902143907292a04297a9719071934192a091749072a97190717130213092a79174a97132a0a270734071407320)) = box27031_14_gram217_run0 := by decide +kernel

private def box27031_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram217_run0.bind (run row27031Orientation.signs 3 0x312021404297))).map Grid.toRows)
private def box27031_14_gram217_run32 : Option (Grid 12) := box27031_14_gram217_run32Rows.map Grid.ofRows
private theorem box27031_14_gram217_run32_eq : (box27031_14_gram217_run0.bind (run row27031Orientation.signs 3 0x312021404297)) = box27031_14_gram217_run32 := by decide +kernel

private theorem box27031_14_gram217_run : box27031_14_gram213_right.bind (run row27031Orientation.signs 35 0x312021404297924321439372423132a0a340429792a44231a4902143907292a04297a9719071934192a091749072a97190717130213092a79174a97132a0a270734071407320) = box27031_14_gram217_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x312021404297924321439372423132a0a340429792a44231a4902143907292a04297a9719071934192a091749072a97190717130213092a79174a97132a0a270734071407320 box27031_14_gram217_run0_eq (box27031_14_gram217_run32_eq)

def box27031_14_gram217 : Tree 12 := .close 35 0x312021404297924321439372423132a0a340429792a44231a4902143907292a04297a9719071934192a091749072a97190717130213092a79174a97132a0a270734071407320
private theorem box27031_14_gram217_checked : box27031_14_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram217_run (by decide +kernel)

def box27031_14_gram213 : Tree 12 := .split 6 0x4230a13032a0a270a340a430 0 7 (141622774436082) box27031_14_gram214 box27031_14_gram217
private theorem box27031_14_gram213_checked : box27031_14_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram207_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram213_run box27031_14_gram213_left_eq box27031_14_gram213_right_eq box27031_14_gram214_checked box27031_14_gram217_checked

def box27031_14_gram207 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-93177851727234) box27031_14_gram208 box27031_14_gram213
private theorem box27031_14_gram207_checked : box27031_14_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram206_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram207_run box27031_14_gram207_left_eq box27031_14_gram207_right_eq box27031_14_gram208_checked box27031_14_gram213_checked

private theorem box27031_14_gram218_run : box27031_14_gram206_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram206_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram206_right

private def box27031_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram206_right 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram218_left : Option (Grid 12) := box27031_14_gram218_leftRows.map Grid.ofRows
private theorem box27031_14_gram218_left_eq : splitChild? row27031Orientation.signs box27031_14_gram206_right 0 0 0 10 (-93177851727234) false = box27031_14_gram218_left := by decide +kernel

private def box27031_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram206_right 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram218_right : Option (Grid 12) := box27031_14_gram218_rightRows.map Grid.ofRows
private theorem box27031_14_gram218_right_eq : splitChild? row27031Orientation.signs box27031_14_gram206_right 0 0 0 10 (-93177851727234) true = box27031_14_gram218_right := by decide +kernel

private def box27031_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram218_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310))).map Grid.toRows)
private def box27031_14_gram219_run0 : Option (Grid 12) := box27031_14_gram219_run0Rows.map Grid.ofRows
private theorem box27031_14_gram219_run0_eq : (box27031_14_gram218_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310)) = box27031_14_gram219_run0 := by decide +kernel

private theorem box27031_14_gram219_run : box27031_14_gram218_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310) = box27031_14_gram219_run0 :=
  box27031_14_gram219_run0_eq

private def box27031_14_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram219_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram219_left : Option (Grid 12) := box27031_14_gram219_leftRows.map Grid.ofRows
private theorem box27031_14_gram219_left_eq : splitChild? row27031Orientation.signs box27031_14_gram219_run0 0 0 0 7 (141622774436082) false = box27031_14_gram219_left := by decide +kernel

private def box27031_14_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram219_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram219_right : Option (Grid 12) := box27031_14_gram219_rightRows.map Grid.ofRows
private theorem box27031_14_gram219_right_eq : splitChild? row27031Orientation.signs box27031_14_gram219_run0 0 0 0 7 (141622774436082) true = box27031_14_gram219_right := by decide +kernel

private def box27031_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram219_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram220_run0 : Option (Grid 12) := box27031_14_gram220_run0Rows.map Grid.ofRows
private theorem box27031_14_gram220_run0_eq : (box27031_14_gram219_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram220_run0 := by decide +kernel

private theorem box27031_14_gram220_run : box27031_14_gram219_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram220_run0 :=
  box27031_14_gram220_run0_eq

private def box27031_14_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram220_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram220_left : Option (Grid 12) := box27031_14_gram220_leftRows.map Grid.ofRows
private theorem box27031_14_gram220_left_eq : splitChild? row27031Orientation.signs box27031_14_gram220_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram220_left := by decide +kernel

private def box27031_14_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram220_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram220_right : Option (Grid 12) := box27031_14_gram220_rightRows.map Grid.ofRows
private theorem box27031_14_gram220_right_eq : splitChild? row27031Orientation.signs box27031_14_gram220_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram220_right := by decide +kernel

private def box27031_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram220_left.bind (run row27031Orientation.signs 19 0x209792a490a4a974907292a1a971907142a0a470a430a13071302130a4979174a37073407140))).map Grid.toRows)
private def box27031_14_gram221_run0 : Option (Grid 12) := box27031_14_gram221_run0Rows.map Grid.ofRows
private theorem box27031_14_gram221_run0_eq : (box27031_14_gram220_left.bind (run row27031Orientation.signs 19 0x209792a490a4a974907292a1a971907142a0a470a430a13071302130a4979174a37073407140)) = box27031_14_gram221_run0 := by decide +kernel

private theorem box27031_14_gram221_run : box27031_14_gram220_left.bind (run row27031Orientation.signs 19 0x209792a490a4a974907292a1a971907142a0a470a430a13071302130a4979174a37073407140) = box27031_14_gram221_run0 :=
  box27031_14_gram221_run0_eq

def box27031_14_gram221 : Tree 12 := .close 19 0x209792a490a4a974907292a1a971907142a0a470a430a13071302130a4979174a37073407140
private theorem box27031_14_gram221_checked : box27031_14_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram220_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram221_run (by decide +kernel)

private def box27031_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram220_right.bind (run row27031Orientation.signs 11 0x9074907292a19031a130937491749074a37073407140))).map Grid.toRows)
private def box27031_14_gram222_run0 : Option (Grid 12) := box27031_14_gram222_run0Rows.map Grid.ofRows
private theorem box27031_14_gram222_run0_eq : (box27031_14_gram220_right.bind (run row27031Orientation.signs 11 0x9074907292a19031a130937491749074a37073407140)) = box27031_14_gram222_run0 := by decide +kernel

private theorem box27031_14_gram222_run : box27031_14_gram220_right.bind (run row27031Orientation.signs 11 0x9074907292a19031a130937491749074a37073407140) = box27031_14_gram222_run0 :=
  box27031_14_gram222_run0_eq

def box27031_14_gram222 : Tree 12 := .close 11 0x9074907292a19031a130937491749074a37073407140
private theorem box27031_14_gram222_checked : box27031_14_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram220_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram222_run (by decide +kernel)

def box27031_14_gram220 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram221 box27031_14_gram222
private theorem box27031_14_gram220_checked : box27031_14_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram219_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram220_run box27031_14_gram220_left_eq box27031_14_gram220_right_eq box27031_14_gram221_checked box27031_14_gram222_checked

private def box27031_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram219_right.bind (run row27031Orientation.signs 8 0x423132a0a4302130a32090a732a0a270))).map Grid.toRows)
private def box27031_14_gram223_run0 : Option (Grid 12) := box27031_14_gram223_run0Rows.map Grid.ofRows
private theorem box27031_14_gram223_run0_eq : (box27031_14_gram219_right.bind (run row27031Orientation.signs 8 0x423132a0a4302130a32090a732a0a270)) = box27031_14_gram223_run0 := by decide +kernel

private theorem box27031_14_gram223_run : box27031_14_gram219_right.bind (run row27031Orientation.signs 8 0x423132a0a4302130a32090a732a0a270) = box27031_14_gram223_run0 :=
  box27031_14_gram223_run0_eq

private def box27031_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram223_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram223_left : Option (Grid 12) := box27031_14_gram223_leftRows.map Grid.ofRows
private theorem box27031_14_gram223_left_eq : splitChild? row27031Orientation.signs box27031_14_gram223_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram223_left := by decide +kernel

private def box27031_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram223_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram223_right : Option (Grid 12) := box27031_14_gram223_rightRows.map Grid.ofRows
private theorem box27031_14_gram223_right_eq : splitChild? row27031Orientation.signs box27031_14_gram223_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram223_right := by decide +kernel

private def box27031_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram223_left.bind (run row27031Orientation.signs 8 0x429792a1a9719174a130719442707140))).map Grid.toRows)
private def box27031_14_gram224_run0 : Option (Grid 12) := box27031_14_gram224_run0Rows.map Grid.ofRows
private theorem box27031_14_gram224_run0_eq : (box27031_14_gram223_left.bind (run row27031Orientation.signs 8 0x429792a1a9719174a130719442707140)) = box27031_14_gram224_run0 := by decide +kernel

private theorem box27031_14_gram224_run : box27031_14_gram223_left.bind (run row27031Orientation.signs 8 0x429792a1a9719174a130719442707140) = box27031_14_gram224_run0 :=
  box27031_14_gram224_run0_eq

def box27031_14_gram224 : Tree 12 := .close 8 0x429792a1a9719174a130719442707140
private theorem box27031_14_gram224_checked : box27031_14_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram223_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram224_run (by decide +kernel)

private def box27031_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram223_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_14_gram225_run0 : Option (Grid 12) := box27031_14_gram225_run0Rows.map Grid.ofRows
private theorem box27031_14_gram225_run0_eq : (box27031_14_gram223_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_14_gram225_run0 := by decide +kernel

private theorem box27031_14_gram225_run : box27031_14_gram223_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_14_gram225_run0 :=
  box27031_14_gram225_run0_eq

def box27031_14_gram225 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_14_gram225_checked : box27031_14_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram223_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram225_run (by decide +kernel)

def box27031_14_gram223 : Tree 12 := .split 8 0x423132a0a4302130a32090a732a0a270 4 7 (-141622774436083) box27031_14_gram224 box27031_14_gram225
private theorem box27031_14_gram223_checked : box27031_14_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram219_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram223_run box27031_14_gram223_left_eq box27031_14_gram223_right_eq box27031_14_gram224_checked box27031_14_gram225_checked

def box27031_14_gram219 : Tree 12 := .split 5 0x423032a0a270a410a310 0 7 (141622774436082) box27031_14_gram220 box27031_14_gram223
private theorem box27031_14_gram219_checked : box27031_14_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram218_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram219_run box27031_14_gram219_left_eq box27031_14_gram219_right_eq box27031_14_gram220_checked box27031_14_gram223_checked

private def box27031_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram218_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a130))).map Grid.toRows)
private def box27031_14_gram226_run0 : Option (Grid 12) := box27031_14_gram226_run0Rows.map Grid.ofRows
private theorem box27031_14_gram226_run0_eq : (box27031_14_gram218_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a130)) = box27031_14_gram226_run0 := by decide +kernel

private theorem box27031_14_gram226_run : box27031_14_gram218_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a130) = box27031_14_gram226_run0 :=
  box27031_14_gram226_run0_eq

private def box27031_14_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram226_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram226_left : Option (Grid 12) := box27031_14_gram226_leftRows.map Grid.ofRows
private theorem box27031_14_gram226_left_eq : splitChild? row27031Orientation.signs box27031_14_gram226_run0 0 0 0 7 (141622774436082) false = box27031_14_gram226_left := by decide +kernel

private def box27031_14_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram226_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram226_right : Option (Grid 12) := box27031_14_gram226_rightRows.map Grid.ofRows
private theorem box27031_14_gram226_right_eq : splitChild? row27031Orientation.signs box27031_14_gram226_run0 0 0 0 7 (141622774436082) true = box27031_14_gram226_right := by decide +kernel

private def box27031_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram226_left.bind (run row27031Orientation.signs 4 0x713090a7a2707340))).map Grid.toRows)
private def box27031_14_gram227_run0 : Option (Grid 12) := box27031_14_gram227_run0Rows.map Grid.ofRows
private theorem box27031_14_gram227_run0_eq : (box27031_14_gram226_left.bind (run row27031Orientation.signs 4 0x713090a7a2707340)) = box27031_14_gram227_run0 := by decide +kernel

private theorem box27031_14_gram227_run : box27031_14_gram226_left.bind (run row27031Orientation.signs 4 0x713090a7a2707340) = box27031_14_gram227_run0 :=
  box27031_14_gram227_run0_eq

private def box27031_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram227_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram227_left : Option (Grid 12) := box27031_14_gram227_leftRows.map Grid.ofRows
private theorem box27031_14_gram227_left_eq : splitChild? row27031Orientation.signs box27031_14_gram227_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram227_left := by decide +kernel

private def box27031_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram227_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram227_right : Option (Grid 12) := box27031_14_gram227_rightRows.map Grid.ofRows
private theorem box27031_14_gram227_right_eq : splitChild? row27031Orientation.signs box27031_14_gram227_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram227_right := by decide +kernel

private def box27031_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram227_left.bind (run row27031Orientation.signs 15 0xa094a974907292a1a971a140714021407130a497917442a0a47073407140))).map Grid.toRows)
private def box27031_14_gram228_run0 : Option (Grid 12) := box27031_14_gram228_run0Rows.map Grid.ofRows
private theorem box27031_14_gram228_run0_eq : (box27031_14_gram227_left.bind (run row27031Orientation.signs 15 0xa094a974907292a1a971a140714021407130a497917442a0a47073407140)) = box27031_14_gram228_run0 := by decide +kernel

private theorem box27031_14_gram228_run : box27031_14_gram227_left.bind (run row27031Orientation.signs 15 0xa094a974907292a1a971a140714021407130a497917442a0a47073407140) = box27031_14_gram228_run0 :=
  box27031_14_gram228_run0_eq

def box27031_14_gram228 : Tree 12 := .close 15 0xa094a974907292a1a971a140714021407130a497917442a0a47073407140
private theorem box27031_14_gram228_checked : box27031_14_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram227_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram228_run (by decide +kernel)

private def box27031_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram227_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_14_gram229_run0 : Option (Grid 12) := box27031_14_gram229_run0Rows.map Grid.ofRows
private theorem box27031_14_gram229_run0_eq : (box27031_14_gram227_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_14_gram229_run0 := by decide +kernel

private theorem box27031_14_gram229_run : box27031_14_gram227_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_14_gram229_run0 :=
  box27031_14_gram229_run0_eq

def box27031_14_gram229 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_14_gram229_checked : box27031_14_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram227_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram229_run (by decide +kernel)

def box27031_14_gram227 : Tree 12 := .split 4 0x713090a7a2707340 4 7 (-141622774436083) box27031_14_gram228 box27031_14_gram229
private theorem box27031_14_gram227_checked : box27031_14_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram226_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram227_run box27031_14_gram227_left_eq box27031_14_gram227_right_eq box27031_14_gram228_checked box27031_14_gram229_checked

private def box27031_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram226_right.bind (run row27031Orientation.signs 3 0x42a032a0a270))).map Grid.toRows)
private def box27031_14_gram230_run0 : Option (Grid 12) := box27031_14_gram230_run0Rows.map Grid.ofRows
private theorem box27031_14_gram230_run0_eq : (box27031_14_gram226_right.bind (run row27031Orientation.signs 3 0x42a032a0a270)) = box27031_14_gram230_run0 := by decide +kernel

private theorem box27031_14_gram230_run : box27031_14_gram226_right.bind (run row27031Orientation.signs 3 0x42a032a0a270) = box27031_14_gram230_run0 :=
  box27031_14_gram230_run0_eq

private def box27031_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram230_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram230_left : Option (Grid 12) := box27031_14_gram230_leftRows.map Grid.ofRows
private theorem box27031_14_gram230_left_eq : splitChild? row27031Orientation.signs box27031_14_gram230_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram230_left := by decide +kernel

private def box27031_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram230_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram230_right : Option (Grid 12) := box27031_14_gram230_rightRows.map Grid.ofRows
private theorem box27031_14_gram230_right_eq : splitChild? row27031Orientation.signs box27031_14_gram230_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram230_right := by decide +kernel

private def box27031_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram230_left.bind (run row27031Orientation.signs 12 0x7420429792a1a9712130917432a0a3407140a49771944270))).map Grid.toRows)
private def box27031_14_gram231_run0 : Option (Grid 12) := box27031_14_gram231_run0Rows.map Grid.ofRows
private theorem box27031_14_gram231_run0_eq : (box27031_14_gram230_left.bind (run row27031Orientation.signs 12 0x7420429792a1a9712130917432a0a3407140a49771944270)) = box27031_14_gram231_run0 := by decide +kernel

private theorem box27031_14_gram231_run : box27031_14_gram230_left.bind (run row27031Orientation.signs 12 0x7420429792a1a9712130917432a0a3407140a49771944270) = box27031_14_gram231_run0 :=
  box27031_14_gram231_run0_eq

def box27031_14_gram231 : Tree 12 := .close 12 0x7420429792a1a9712130917432a0a3407140a49771944270
private theorem box27031_14_gram231_checked : box27031_14_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram230_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram231_run (by decide +kernel)

private def box27031_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram230_right.bind (run row27031Orientation.signs 10 0xa0949074907292a1a971a47021309174a4717140))).map Grid.toRows)
private def box27031_14_gram232_run0 : Option (Grid 12) := box27031_14_gram232_run0Rows.map Grid.ofRows
private theorem box27031_14_gram232_run0_eq : (box27031_14_gram230_right.bind (run row27031Orientation.signs 10 0xa0949074907292a1a971a47021309174a4717140)) = box27031_14_gram232_run0 := by decide +kernel

private theorem box27031_14_gram232_run : box27031_14_gram230_right.bind (run row27031Orientation.signs 10 0xa0949074907292a1a971a47021309174a4717140) = box27031_14_gram232_run0 :=
  box27031_14_gram232_run0_eq

def box27031_14_gram232 : Tree 12 := .close 10 0xa0949074907292a1a971a47021309174a4717140
private theorem box27031_14_gram232_checked : box27031_14_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram230_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram232_run (by decide +kernel)

def box27031_14_gram230 : Tree 12 := .split 3 0x42a032a0a270 4 7 (-141622774436083) box27031_14_gram231 box27031_14_gram232
private theorem box27031_14_gram230_checked : box27031_14_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram226_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram230_run box27031_14_gram230_left_eq box27031_14_gram230_right_eq box27031_14_gram231_checked box27031_14_gram232_checked

def box27031_14_gram226 : Tree 12 := .split 5 0x423032a0a270a430a130 0 7 (141622774436082) box27031_14_gram227 box27031_14_gram230
private theorem box27031_14_gram226_checked : box27031_14_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram218_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram226_run box27031_14_gram226_left_eq box27031_14_gram226_right_eq box27031_14_gram227_checked box27031_14_gram230_checked

def box27031_14_gram218 : Tree 12 := .split 0 0x0 0 10 (-93177851727234) box27031_14_gram219 box27031_14_gram226
private theorem box27031_14_gram218_checked : box27031_14_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram206_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram218_run box27031_14_gram218_left_eq box27031_14_gram218_right_eq box27031_14_gram219_checked box27031_14_gram226_checked

def box27031_14_gram206 : Tree 12 := .split 0 0x0 4 7 (-164191656871557) box27031_14_gram207 box27031_14_gram218
private theorem box27031_14_gram206_checked : box27031_14_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram205_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram206_run box27031_14_gram206_left_eq box27031_14_gram206_right_eq box27031_14_gram207_checked box27031_14_gram218_checked

private def box27031_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram205_right.bind (run row27031Orientation.signs 3 0x427373407320))).map Grid.toRows)
private def box27031_14_gram233_run0 : Option (Grid 12) := box27031_14_gram233_run0Rows.map Grid.ofRows
private theorem box27031_14_gram233_run0_eq : (box27031_14_gram205_right.bind (run row27031Orientation.signs 3 0x427373407320)) = box27031_14_gram233_run0 := by decide +kernel

private theorem box27031_14_gram233_run : box27031_14_gram205_right.bind (run row27031Orientation.signs 3 0x427373407320) = box27031_14_gram233_run0 :=
  box27031_14_gram233_run0_eq

private def box27031_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram233_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram233_left : Option (Grid 12) := box27031_14_gram233_leftRows.map Grid.ofRows
private theorem box27031_14_gram233_left_eq : splitChild? row27031Orientation.signs box27031_14_gram233_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram233_left := by decide +kernel

private def box27031_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram233_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram233_right : Option (Grid 12) := box27031_14_gram233_rightRows.map Grid.ofRows
private theorem box27031_14_gram233_right_eq : splitChild? row27031Orientation.signs box27031_14_gram233_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram233_right := by decide +kernel

private def box27031_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram233_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_14_gram234_run0 : Option (Grid 12) := box27031_14_gram234_run0Rows.map Grid.ofRows
private theorem box27031_14_gram234_run0_eq : (box27031_14_gram233_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_14_gram234_run0 := by decide +kernel

private theorem box27031_14_gram234_run : box27031_14_gram233_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_14_gram234_run0 :=
  box27031_14_gram234_run0_eq

def box27031_14_gram234 : Tree 12 := .close 1 0x7043
private theorem box27031_14_gram234_checked : box27031_14_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram233_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram234_run (by decide +kernel)

private theorem box27031_14_gram235_run : box27031_14_gram233_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram233_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram233_right

private def box27031_14_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram233_right 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram235_left : Option (Grid 12) := box27031_14_gram235_leftRows.map Grid.ofRows
private theorem box27031_14_gram235_left_eq : splitChild? row27031Orientation.signs box27031_14_gram233_right 0 0 0 10 (-93177851727234) false = box27031_14_gram235_left := by decide +kernel

private def box27031_14_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram233_right 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram235_right : Option (Grid 12) := box27031_14_gram235_rightRows.map Grid.ofRows
private theorem box27031_14_gram235_right_eq : splitChild? row27031Orientation.signs box27031_14_gram233_right 0 0 0 10 (-93177851727234) true = box27031_14_gram235_right := by decide +kernel

private theorem box27031_14_gram236_run : box27031_14_gram235_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram235_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram235_left

private def box27031_14_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram235_left 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram236_left : Option (Grid 12) := box27031_14_gram236_leftRows.map Grid.ofRows
private theorem box27031_14_gram236_left_eq : splitChild? row27031Orientation.signs box27031_14_gram235_left 0 0 0 7 (186760539307031) false = box27031_14_gram236_left := by decide +kernel

private def box27031_14_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram235_left 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram236_right : Option (Grid 12) := box27031_14_gram236_rightRows.map Grid.ofRows
private theorem box27031_14_gram236_right_eq : splitChild? row27031Orientation.signs box27031_14_gram235_left 0 0 0 7 (186760539307031) true = box27031_14_gram236_right := by decide +kernel

private def box27031_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram236_left.bind (run row27031Orientation.signs 7 0x42312130a130a320a27032707340))).map Grid.toRows)
private def box27031_14_gram237_run0 : Option (Grid 12) := box27031_14_gram237_run0Rows.map Grid.ofRows
private theorem box27031_14_gram237_run0_eq : (box27031_14_gram236_left.bind (run row27031Orientation.signs 7 0x42312130a130a320a27032707340)) = box27031_14_gram237_run0 := by decide +kernel

private theorem box27031_14_gram237_run : box27031_14_gram236_left.bind (run row27031Orientation.signs 7 0x42312130a130a320a27032707340) = box27031_14_gram237_run0 :=
  box27031_14_gram237_run0_eq

private def box27031_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram237_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram237_left : Option (Grid 12) := box27031_14_gram237_leftRows.map Grid.ofRows
private theorem box27031_14_gram237_left_eq : splitChild? row27031Orientation.signs box27031_14_gram237_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram237_left := by decide +kernel

private def box27031_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram237_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram237_right : Option (Grid 12) := box27031_14_gram237_rightRows.map Grid.ofRows
private theorem box27031_14_gram237_right_eq : splitChild? row27031Orientation.signs box27031_14_gram237_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram237_right := by decide +kernel

private def box27031_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram237_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140))).map Grid.toRows)
private def box27031_14_gram238_run0 : Option (Grid 12) := box27031_14_gram238_run0Rows.map Grid.ofRows
private theorem box27031_14_gram238_run0_eq : (box27031_14_gram237_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140)) = box27031_14_gram238_run0 := by decide +kernel

private theorem box27031_14_gram238_run : box27031_14_gram237_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140) = box27031_14_gram238_run0 :=
  box27031_14_gram238_run0_eq

def box27031_14_gram238 : Tree 12 := .close 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140
private theorem box27031_14_gram238_checked : box27031_14_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram237_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram238_run (by decide +kernel)

private def box27031_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram237_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140))).map Grid.toRows)
private def box27031_14_gram239_run0 : Option (Grid 12) := box27031_14_gram239_run0Rows.map Grid.ofRows
private theorem box27031_14_gram239_run0_eq : (box27031_14_gram237_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140)) = box27031_14_gram239_run0 := by decide +kernel

private theorem box27031_14_gram239_run : box27031_14_gram237_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140) = box27031_14_gram239_run0 :=
  box27031_14_gram239_run0_eq

def box27031_14_gram239 : Tree 12 := .close 7 0x7420429792a1a971917442707140
private theorem box27031_14_gram239_checked : box27031_14_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram237_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram239_run (by decide +kernel)

def box27031_14_gram237 : Tree 12 := .split 7 0x42312130a130a320a27032707340 4 7 (-141622774436083) box27031_14_gram238 box27031_14_gram239
private theorem box27031_14_gram237_checked : box27031_14_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram236_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram237_run box27031_14_gram237_left_eq box27031_14_gram237_right_eq box27031_14_gram238_checked box27031_14_gram239_checked

private def box27031_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram236_right.bind (run row27031Orientation.signs 32 0x3120214042104297214392313240213042972143923132402130429721439231423132a0a3402130a4204297923132a0a340a4204297923121309174217332a0a3407130a3209374a470a27073407320))).map Grid.toRows)
private def box27031_14_gram240_run0 : Option (Grid 12) := box27031_14_gram240_run0Rows.map Grid.ofRows
private theorem box27031_14_gram240_run0_eq : (box27031_14_gram236_right.bind (run row27031Orientation.signs 32 0x3120214042104297214392313240213042972143923132402130429721439231423132a0a3402130a4204297923132a0a340a4204297923121309174217332a0a3407130a3209374a470a27073407320)) = box27031_14_gram240_run0 := by decide +kernel

private def box27031_14_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram240_run0.bind (run row27031Orientation.signs 8 0x31202140421042972143923132402130))).map Grid.toRows)
private def box27031_14_gram240_run32 : Option (Grid 12) := box27031_14_gram240_run32Rows.map Grid.ofRows
private theorem box27031_14_gram240_run32_eq : (box27031_14_gram240_run0.bind (run row27031Orientation.signs 8 0x31202140421042972143923132402130)) = box27031_14_gram240_run32 := by decide +kernel

private theorem box27031_14_gram240_run : box27031_14_gram236_right.bind (run row27031Orientation.signs 40 0x3120214042104297214392313240213042972143923132402130429721439231423132a0a3402130a4204297923132a0a340a4204297923121309174217332a0a3407130a3209374a470a27073407320) = box27031_14_gram240_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x3120214042104297214392313240213042972143923132402130429721439231423132a0a3402130a4204297923132a0a340a4204297923121309174217332a0a3407130a3209374a470a27073407320 box27031_14_gram240_run0_eq (box27031_14_gram240_run32_eq)

def box27031_14_gram240 : Tree 12 := .close 40 0x3120214042104297214392313240213042972143923132402130429721439231423132a0a3402130a4204297923132a0a340a4204297923121309174217332a0a3407130a3209374a470a27073407320
private theorem box27031_14_gram240_checked : box27031_14_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram240_run (by decide +kernel)

def box27031_14_gram236 : Tree 12 := .split 0 0x0 0 7 (186760539307031) box27031_14_gram237 box27031_14_gram240
private theorem box27031_14_gram236_checked : box27031_14_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram235_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram236_run box27031_14_gram236_left_eq box27031_14_gram236_right_eq box27031_14_gram237_checked box27031_14_gram240_checked

private def box27031_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram235_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_14_gram241_run0 : Option (Grid 12) := box27031_14_gram241_run0Rows.map Grid.ofRows
private theorem box27031_14_gram241_run0_eq : (box27031_14_gram235_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_14_gram241_run0 := by decide +kernel

private theorem box27031_14_gram241_run : box27031_14_gram235_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_14_gram241_run0 :=
  box27031_14_gram241_run0_eq

private def box27031_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram241_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram241_left : Option (Grid 12) := box27031_14_gram241_leftRows.map Grid.ofRows
private theorem box27031_14_gram241_left_eq : splitChild? row27031Orientation.signs box27031_14_gram241_run0 0 0 0 7 (186760539307031) false = box27031_14_gram241_left := by decide +kernel

private def box27031_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram241_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram241_right : Option (Grid 12) := box27031_14_gram241_rightRows.map Grid.ofRows
private theorem box27031_14_gram241_right_eq : splitChild? row27031Orientation.signs box27031_14_gram241_run0 0 0 0 7 (186760539307031) true = box27031_14_gram241_right := by decide +kernel

private def box27031_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram241_left.bind (run row27031Orientation.signs 5 0x4231213032a0a340a270))).map Grid.toRows)
private def box27031_14_gram242_run0 : Option (Grid 12) := box27031_14_gram242_run0Rows.map Grid.ofRows
private theorem box27031_14_gram242_run0_eq : (box27031_14_gram241_left.bind (run row27031Orientation.signs 5 0x4231213032a0a340a270)) = box27031_14_gram242_run0 := by decide +kernel

private theorem box27031_14_gram242_run : box27031_14_gram241_left.bind (run row27031Orientation.signs 5 0x4231213032a0a340a270) = box27031_14_gram242_run0 :=
  box27031_14_gram242_run0_eq

private def box27031_14_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram242_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram242_left : Option (Grid 12) := box27031_14_gram242_leftRows.map Grid.ofRows
private theorem box27031_14_gram242_left_eq : splitChild? row27031Orientation.signs box27031_14_gram242_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram242_left := by decide +kernel

private def box27031_14_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram242_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram242_right : Option (Grid 12) := box27031_14_gram242_rightRows.map Grid.ofRows
private theorem box27031_14_gram242_right_eq : splitChild? row27031Orientation.signs box27031_14_gram242_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram242_right := by decide +kernel

private def box27031_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram242_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_14_gram243_run0 : Option (Grid 12) := box27031_14_gram243_run0Rows.map Grid.ofRows
private theorem box27031_14_gram243_run0_eq : (box27031_14_gram242_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140)) = box27031_14_gram243_run0 := by decide +kernel

private theorem box27031_14_gram243_run : box27031_14_gram242_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140) = box27031_14_gram243_run0 :=
  box27031_14_gram243_run0_eq

def box27031_14_gram243 : Tree 12 := .close 12 0x42104297219792a1a9712130917432a0a3407194a4707140
private theorem box27031_14_gram243_checked : box27031_14_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram242_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram243_run (by decide +kernel)

private def box27031_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram242_right.bind (run row27031Orientation.signs 13 0x421042972143923132a0a340a420429792a1a971934191747140))).map Grid.toRows)
private def box27031_14_gram244_run0 : Option (Grid 12) := box27031_14_gram244_run0Rows.map Grid.ofRows
private theorem box27031_14_gram244_run0_eq : (box27031_14_gram242_right.bind (run row27031Orientation.signs 13 0x421042972143923132a0a340a420429792a1a971934191747140)) = box27031_14_gram244_run0 := by decide +kernel

private theorem box27031_14_gram244_run : box27031_14_gram242_right.bind (run row27031Orientation.signs 13 0x421042972143923132a0a340a420429792a1a971934191747140) = box27031_14_gram244_run0 :=
  box27031_14_gram244_run0_eq

def box27031_14_gram244 : Tree 12 := .close 13 0x421042972143923132a0a340a420429792a1a971934191747140
private theorem box27031_14_gram244_checked : box27031_14_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram242_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram244_run (by decide +kernel)

def box27031_14_gram242 : Tree 12 := .split 5 0x4231213032a0a340a270 4 7 (-141622774436083) box27031_14_gram243 box27031_14_gram244
private theorem box27031_14_gram242_checked : box27031_14_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram241_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram242_run box27031_14_gram242_left_eq box27031_14_gram242_right_eq box27031_14_gram243_checked box27031_14_gram244_checked

private def box27031_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram241_right.bind (run row27031Orientation.signs 27 0x2140213032104297214374329231423132a0a340a42042979231213093749174217332a0a270a3407430713070a2a470a27073407320))).map Grid.toRows)
private def box27031_14_gram245_run0 : Option (Grid 12) := box27031_14_gram245_run0Rows.map Grid.ofRows
private theorem box27031_14_gram245_run0_eq : (box27031_14_gram241_right.bind (run row27031Orientation.signs 27 0x2140213032104297214374329231423132a0a340a42042979231213093749174217332a0a270a3407430713070a2a470a27073407320)) = box27031_14_gram245_run0 := by decide +kernel

private theorem box27031_14_gram245_run : box27031_14_gram241_right.bind (run row27031Orientation.signs 27 0x2140213032104297214374329231423132a0a340a42042979231213093749174217332a0a270a3407430713070a2a470a27073407320) = box27031_14_gram245_run0 :=
  box27031_14_gram245_run0_eq

def box27031_14_gram245 : Tree 12 := .close 27 0x2140213032104297214374329231423132a0a340a42042979231213093749174217332a0a270a3407430713070a2a470a27073407320
private theorem box27031_14_gram245_checked : box27031_14_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram241_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram245_run (by decide +kernel)

def box27031_14_gram241 : Tree 12 := .split 1 0xa130 0 7 (186760539307031) box27031_14_gram242 box27031_14_gram245
private theorem box27031_14_gram241_checked : box27031_14_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram235_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram241_run box27031_14_gram241_left_eq box27031_14_gram241_right_eq box27031_14_gram242_checked box27031_14_gram245_checked

def box27031_14_gram235 : Tree 12 := .split 0 0x0 0 10 (-93177851727234) box27031_14_gram236 box27031_14_gram241
private theorem box27031_14_gram235_checked : box27031_14_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram233_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram235_run box27031_14_gram235_left_eq box27031_14_gram235_right_eq box27031_14_gram236_checked box27031_14_gram241_checked

def box27031_14_gram233 : Tree 12 := .split 3 0x427373407320 4 7 (-164191656871557) box27031_14_gram234 box27031_14_gram235
private theorem box27031_14_gram233_checked : box27031_14_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram205_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram233_run box27031_14_gram233_left_eq box27031_14_gram233_right_eq box27031_14_gram234_checked box27031_14_gram235_checked

def box27031_14_gram205 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box27031_14_gram206 box27031_14_gram233
private theorem box27031_14_gram205_checked : box27031_14_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram205_run box27031_14_gram205_left_eq box27031_14_gram205_right_eq box27031_14_gram206_checked box27031_14_gram233_checked

private theorem box27031_14_gram246_run : box27031_14_gram204_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram204_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram204_right

private def box27031_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram204_right 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box27031_14_gram246_left : Option (Grid 12) := box27031_14_gram246_leftRows.map Grid.ofRows
private theorem box27031_14_gram246_left_eq : splitChild? row27031Orientation.signs box27031_14_gram204_right 0 0 0 7 (164191656871557) false = box27031_14_gram246_left := by decide +kernel

private def box27031_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram204_right 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box27031_14_gram246_right : Option (Grid 12) := box27031_14_gram246_rightRows.map Grid.ofRows
private theorem box27031_14_gram246_right_eq : splitChild? row27031Orientation.signs box27031_14_gram204_right 0 0 0 7 (164191656871557) true = box27031_14_gram246_right := by decide +kernel

private def box27031_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram246_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_14_gram247_run0 : Option (Grid 12) := box27031_14_gram247_run0Rows.map Grid.ofRows
private theorem box27031_14_gram247_run0_eq : (box27031_14_gram246_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_14_gram247_run0 := by decide +kernel

private theorem box27031_14_gram247_run : box27031_14_gram246_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_14_gram247_run0 :=
  box27031_14_gram247_run0_eq

private def box27031_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram247_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram247_left : Option (Grid 12) := box27031_14_gram247_leftRows.map Grid.ofRows
private theorem box27031_14_gram247_left_eq : splitChild? row27031Orientation.signs box27031_14_gram247_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram247_left := by decide +kernel

private def box27031_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram247_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram247_right : Option (Grid 12) := box27031_14_gram247_rightRows.map Grid.ofRows
private theorem box27031_14_gram247_right_eq : splitChild? row27031Orientation.signs box27031_14_gram247_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram247_right := by decide +kernel

private def box27031_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram247_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_14_gram248_run0 : Option (Grid 12) := box27031_14_gram248_run0Rows.map Grid.ofRows
private theorem box27031_14_gram248_run0_eq : (box27031_14_gram247_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_14_gram248_run0 := by decide +kernel

private theorem box27031_14_gram248_run : box27031_14_gram247_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_14_gram248_run0 :=
  box27031_14_gram248_run0_eq

private def box27031_14_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram248_run0 0 0 0 10 (-46717223721125) false).map Grid.toRows)
private def box27031_14_gram248_left : Option (Grid 12) := box27031_14_gram248_leftRows.map Grid.ofRows
private theorem box27031_14_gram248_left_eq : splitChild? row27031Orientation.signs box27031_14_gram248_run0 0 0 0 10 (-46717223721125) false = box27031_14_gram248_left := by decide +kernel

private def box27031_14_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram248_run0 0 0 0 10 (-46717223721125) true).map Grid.toRows)
private def box27031_14_gram248_right : Option (Grid 12) := box27031_14_gram248_rightRows.map Grid.ofRows
private theorem box27031_14_gram248_right_eq : splitChild? row27031Orientation.signs box27031_14_gram248_run0 0 0 0 10 (-46717223721125) true = box27031_14_gram248_right := by decide +kernel

private def box27031_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram248_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_14_gram249_run0 : Option (Grid 12) := box27031_14_gram249_run0Rows.map Grid.ofRows
private theorem box27031_14_gram249_run0_eq : (box27031_14_gram248_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_14_gram249_run0 := by decide +kernel

private theorem box27031_14_gram249_run : box27031_14_gram248_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_14_gram249_run0 :=
  box27031_14_gram249_run0_eq

private def box27031_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram249_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram249_left : Option (Grid 12) := box27031_14_gram249_leftRows.map Grid.ofRows
private theorem box27031_14_gram249_left_eq : splitChild? row27031Orientation.signs box27031_14_gram249_run0 0 0 0 7 (141622774436082) false = box27031_14_gram249_left := by decide +kernel

private def box27031_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram249_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram249_right : Option (Grid 12) := box27031_14_gram249_rightRows.map Grid.ofRows
private theorem box27031_14_gram249_right_eq : splitChild? row27031Orientation.signs box27031_14_gram249_run0 0 0 0 7 (141622774436082) true = box27031_14_gram249_right := by decide +kernel

private def box27031_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram249_left.bind (run row27031Orientation.signs 6 0x90a7a9712130907232a0a270))).map Grid.toRows)
private def box27031_14_gram250_run0 : Option (Grid 12) := box27031_14_gram250_run0Rows.map Grid.ofRows
private theorem box27031_14_gram250_run0_eq : (box27031_14_gram249_left.bind (run row27031Orientation.signs 6 0x90a7a9712130907232a0a270)) = box27031_14_gram250_run0 := by decide +kernel

private theorem box27031_14_gram250_run : box27031_14_gram249_left.bind (run row27031Orientation.signs 6 0x90a7a9712130907232a0a270) = box27031_14_gram250_run0 :=
  box27031_14_gram250_run0_eq

private def box27031_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram250_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram250_left : Option (Grid 12) := box27031_14_gram250_leftRows.map Grid.ofRows
private theorem box27031_14_gram250_left_eq : splitChild? row27031Orientation.signs box27031_14_gram250_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram250_left := by decide +kernel

private def box27031_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram250_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram250_right : Option (Grid 12) := box27031_14_gram250_rightRows.map Grid.ofRows
private theorem box27031_14_gram250_right_eq : splitChild? row27031Orientation.signs box27031_14_gram250_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram250_right := by decide +kernel

private def box27031_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram250_left.bind (run row27031Orientation.signs 10 0x3194937292a032a0a340a49790a4a974a4707340))).map Grid.toRows)
private def box27031_14_gram251_run0 : Option (Grid 12) := box27031_14_gram251_run0Rows.map Grid.ofRows
private theorem box27031_14_gram251_run0_eq : (box27031_14_gram250_left.bind (run row27031Orientation.signs 10 0x3194937292a032a0a340a49790a4a974a4707340)) = box27031_14_gram251_run0 := by decide +kernel

private theorem box27031_14_gram251_run : box27031_14_gram250_left.bind (run row27031Orientation.signs 10 0x3194937292a032a0a340a49790a4a974a4707340) = box27031_14_gram251_run0 :=
  box27031_14_gram251_run0_eq

def box27031_14_gram251 : Tree 12 := .close 10 0x3194937292a032a0a340a49790a4a974a4707340
private theorem box27031_14_gram251_checked : box27031_14_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram250_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram251_run (by decide +kernel)

private def box27031_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram250_right.bind (run row27031Orientation.signs 9 0xa420429792a492a1a971917442a0a4707140))).map Grid.toRows)
private def box27031_14_gram252_run0 : Option (Grid 12) := box27031_14_gram252_run0Rows.map Grid.ofRows
private theorem box27031_14_gram252_run0_eq : (box27031_14_gram250_right.bind (run row27031Orientation.signs 9 0xa420429792a492a1a971917442a0a4707140)) = box27031_14_gram252_run0 := by decide +kernel

private theorem box27031_14_gram252_run : box27031_14_gram250_right.bind (run row27031Orientation.signs 9 0xa420429792a492a1a971917442a0a4707140) = box27031_14_gram252_run0 :=
  box27031_14_gram252_run0_eq

def box27031_14_gram252 : Tree 12 := .close 9 0xa420429792a492a1a971917442a0a4707140
private theorem box27031_14_gram252_checked : box27031_14_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram250_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram252_run (by decide +kernel)

def box27031_14_gram250 : Tree 12 := .split 6 0x90a7a9712130907232a0a270 4 7 (-186760539307032) box27031_14_gram251 box27031_14_gram252
private theorem box27031_14_gram250_checked : box27031_14_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram249_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram250_run box27031_14_gram250_left_eq box27031_14_gram250_right_eq box27031_14_gram251_checked box27031_14_gram252_checked

private def box27031_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram249_right.bind (run row27031Orientation.signs 16 0x319493a0a940a340a4204297907292a0907292a790a4a9719071a470a2707140))).map Grid.toRows)
private def box27031_14_gram253_run0 : Option (Grid 12) := box27031_14_gram253_run0Rows.map Grid.ofRows
private theorem box27031_14_gram253_run0_eq : (box27031_14_gram249_right.bind (run row27031Orientation.signs 16 0x319493a0a940a340a4204297907292a0907292a790a4a9719071a470a2707140)) = box27031_14_gram253_run0 := by decide +kernel

private theorem box27031_14_gram253_run : box27031_14_gram249_right.bind (run row27031Orientation.signs 16 0x319493a0a940a340a4204297907292a0907292a790a4a9719071a470a2707140) = box27031_14_gram253_run0 :=
  box27031_14_gram253_run0_eq

def box27031_14_gram253 : Tree 12 := .close 16 0x319493a0a940a340a4204297907292a0907292a790a4a9719071a470a2707140
private theorem box27031_14_gram253_checked : box27031_14_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram249_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram253_run (by decide +kernel)

def box27031_14_gram249 : Tree 12 := .split 3 0xa130a340a430 0 7 (141622774436082) box27031_14_gram250 box27031_14_gram253
private theorem box27031_14_gram249_checked : box27031_14_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram248_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram249_run box27031_14_gram249_left_eq box27031_14_gram249_right_eq box27031_14_gram250_checked box27031_14_gram253_checked

private def box27031_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram248_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_14_gram254_run0 : Option (Grid 12) := box27031_14_gram254_run0Rows.map Grid.ofRows
private theorem box27031_14_gram254_run0_eq : (box27031_14_gram248_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_14_gram254_run0 := by decide +kernel

private theorem box27031_14_gram254_run : box27031_14_gram248_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_14_gram254_run0 :=
  box27031_14_gram254_run0_eq

private def box27031_14_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram254_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram254_left : Option (Grid 12) := box27031_14_gram254_leftRows.map Grid.ofRows
private theorem box27031_14_gram254_left_eq : splitChild? row27031Orientation.signs box27031_14_gram254_run0 0 0 0 7 (141622774436082) false = box27031_14_gram254_left := by decide +kernel

private def box27031_14_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram254_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram254_right : Option (Grid 12) := box27031_14_gram254_rightRows.map Grid.ofRows
private theorem box27031_14_gram254_right_eq : splitChild? row27031Orientation.signs box27031_14_gram254_run0 0 0 0 7 (141622774436082) true = box27031_14_gram254_right := by decide +kernel

private def box27031_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram254_left.bind (run row27031Orientation.signs 4 0x32a0a340a470a270))).map Grid.toRows)
private def box27031_14_gram255_run0 : Option (Grid 12) := box27031_14_gram255_run0Rows.map Grid.ofRows
private theorem box27031_14_gram255_run0_eq : (box27031_14_gram254_left.bind (run row27031Orientation.signs 4 0x32a0a340a470a270)) = box27031_14_gram255_run0 := by decide +kernel

private theorem box27031_14_gram255_run : box27031_14_gram254_left.bind (run row27031Orientation.signs 4 0x32a0a340a470a270) = box27031_14_gram255_run0 :=
  box27031_14_gram255_run0_eq

private def box27031_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram255_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram255_left : Option (Grid 12) := box27031_14_gram255_leftRows.map Grid.ofRows
private theorem box27031_14_gram255_left_eq : splitChild? row27031Orientation.signs box27031_14_gram255_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram255_left := by decide +kernel

private def box27031_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram255_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram255_right : Option (Grid 12) := box27031_14_gram255_rightRows.map Grid.ofRows
private theorem box27031_14_gram255_right_eq : splitChild? row27031Orientation.signs box27031_14_gram255_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram255_right := by decide +kernel

private def box27031_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram255_left.bind (run row27031Orientation.signs 7 0xa240429792a4a97442a0a4704270))).map Grid.toRows)
private def box27031_14_gram256_run0 : Option (Grid 12) := box27031_14_gram256_run0Rows.map Grid.ofRows
private theorem box27031_14_gram256_run0_eq : (box27031_14_gram255_left.bind (run row27031Orientation.signs 7 0xa240429792a4a97442a0a4704270)) = box27031_14_gram256_run0 := by decide +kernel

private theorem box27031_14_gram256_run : box27031_14_gram255_left.bind (run row27031Orientation.signs 7 0xa240429792a4a97442a0a4704270) = box27031_14_gram256_run0 :=
  box27031_14_gram256_run0_eq

def box27031_14_gram256 : Tree 12 := .close 7 0xa240429792a4a97442a0a4704270
private theorem box27031_14_gram256_checked : box27031_14_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram255_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram256_run (by decide +kernel)

private def box27031_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram255_right.bind (run row27031Orientation.signs 13 0x9074904393729072934192a092a790a4a9749174907173407140))).map Grid.toRows)
private def box27031_14_gram257_run0 : Option (Grid 12) := box27031_14_gram257_run0Rows.map Grid.ofRows
private theorem box27031_14_gram257_run0_eq : (box27031_14_gram255_right.bind (run row27031Orientation.signs 13 0x9074904393729072934192a092a790a4a9749174907173407140)) = box27031_14_gram257_run0 := by decide +kernel

private theorem box27031_14_gram257_run : box27031_14_gram255_right.bind (run row27031Orientation.signs 13 0x9074904393729072934192a092a790a4a9749174907173407140) = box27031_14_gram257_run0 :=
  box27031_14_gram257_run0_eq

def box27031_14_gram257 : Tree 12 := .close 13 0x9074904393729072934192a092a790a4a9749174907173407140
private theorem box27031_14_gram257_checked : box27031_14_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram255_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram257_run (by decide +kernel)

def box27031_14_gram255 : Tree 12 := .split 4 0x32a0a340a470a270 4 7 (-186760539307032) box27031_14_gram256 box27031_14_gram257
private theorem box27031_14_gram255_checked : box27031_14_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram254_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram255_run box27031_14_gram255_left_eq box27031_14_gram255_right_eq box27031_14_gram256_checked box27031_14_gram257_checked

private def box27031_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram254_right.bind (run row27031Orientation.signs 9 0xa940907292a092a790a4a9749071a470a270))).map Grid.toRows)
private def box27031_14_gram258_run0 : Option (Grid 12) := box27031_14_gram258_run0Rows.map Grid.ofRows
private theorem box27031_14_gram258_run0_eq : (box27031_14_gram254_right.bind (run row27031Orientation.signs 9 0xa940907292a092a790a4a9749071a470a270)) = box27031_14_gram258_run0 := by decide +kernel

private theorem box27031_14_gram258_run : box27031_14_gram254_right.bind (run row27031Orientation.signs 9 0xa940907292a092a790a4a9749071a470a270) = box27031_14_gram258_run0 :=
  box27031_14_gram258_run0_eq

def box27031_14_gram258 : Tree 12 := .close 9 0xa940907292a092a790a4a9749071a470a270
private theorem box27031_14_gram258_checked : box27031_14_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram254_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram258_run (by decide +kernel)

def box27031_14_gram254 : Tree 12 := .split 1 0xa430 0 7 (141622774436082) box27031_14_gram255 box27031_14_gram258
private theorem box27031_14_gram254_checked : box27031_14_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram248_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram254_run box27031_14_gram254_left_eq box27031_14_gram254_right_eq box27031_14_gram255_checked box27031_14_gram258_checked

def box27031_14_gram248 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-46717223721125) box27031_14_gram249 box27031_14_gram254
private theorem box27031_14_gram248_checked : box27031_14_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram248_run box27031_14_gram248_left_eq box27031_14_gram248_right_eq box27031_14_gram249_checked box27031_14_gram254_checked

private theorem box27031_14_gram259_run : box27031_14_gram247_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram247_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram247_right

private def box27031_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram247_right 0 0 0 10 (-46717223721125) false).map Grid.toRows)
private def box27031_14_gram259_left : Option (Grid 12) := box27031_14_gram259_leftRows.map Grid.ofRows
private theorem box27031_14_gram259_left_eq : splitChild? row27031Orientation.signs box27031_14_gram247_right 0 0 0 10 (-46717223721125) false = box27031_14_gram259_left := by decide +kernel

private def box27031_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram247_right 0 0 0 10 (-46717223721125) true).map Grid.toRows)
private def box27031_14_gram259_right : Option (Grid 12) := box27031_14_gram259_rightRows.map Grid.ofRows
private theorem box27031_14_gram259_right_eq : splitChild? row27031Orientation.signs box27031_14_gram247_right 0 0 0 10 (-46717223721125) true = box27031_14_gram259_right := by decide +kernel

private def box27031_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram259_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_14_gram260_run0 : Option (Grid 12) := box27031_14_gram260_run0Rows.map Grid.ofRows
private theorem box27031_14_gram260_run0_eq : (box27031_14_gram259_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_14_gram260_run0 := by decide +kernel

private theorem box27031_14_gram260_run : box27031_14_gram259_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_14_gram260_run0 :=
  box27031_14_gram260_run0_eq

private def box27031_14_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram260_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram260_left : Option (Grid 12) := box27031_14_gram260_leftRows.map Grid.ofRows
private theorem box27031_14_gram260_left_eq : splitChild? row27031Orientation.signs box27031_14_gram260_run0 0 0 0 7 (141622774436082) false = box27031_14_gram260_left := by decide +kernel

private def box27031_14_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram260_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram260_right : Option (Grid 12) := box27031_14_gram260_rightRows.map Grid.ofRows
private theorem box27031_14_gram260_right_eq : splitChild? row27031Orientation.signs box27031_14_gram260_run0 0 0 0 7 (141622774436082) true = box27031_14_gram260_right := by decide +kernel

private def box27031_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram260_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram261_run0 : Option (Grid 12) := box27031_14_gram261_run0Rows.map Grid.ofRows
private theorem box27031_14_gram261_run0_eq : (box27031_14_gram260_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram261_run0 := by decide +kernel

private theorem box27031_14_gram261_run : box27031_14_gram260_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram261_run0 :=
  box27031_14_gram261_run0_eq

private def box27031_14_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram261_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram261_left : Option (Grid 12) := box27031_14_gram261_leftRows.map Grid.ofRows
private theorem box27031_14_gram261_left_eq : splitChild? row27031Orientation.signs box27031_14_gram261_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram261_left := by decide +kernel

private def box27031_14_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram261_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram261_right : Option (Grid 12) := box27031_14_gram261_rightRows.map Grid.ofRows
private theorem box27031_14_gram261_right_eq : splitChild? row27031Orientation.signs box27031_14_gram261_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram261_right := by decide +kernel

private def box27031_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram261_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_14_gram262_run0 : Option (Grid 12) := box27031_14_gram262_run0Rows.map Grid.ofRows
private theorem box27031_14_gram262_run0_eq : (box27031_14_gram261_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470)) = box27031_14_gram262_run0 := by decide +kernel

private theorem box27031_14_gram262_run : box27031_14_gram261_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470) = box27031_14_gram262_run0 :=
  box27031_14_gram262_run0_eq

def box27031_14_gram262 : Tree 12 := .close 8 0xa094a974907292a790a7a497a974a470
private theorem box27031_14_gram262_checked : box27031_14_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram261_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram262_run (by decide +kernel)

private def box27031_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram261_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_14_gram263_run0 : Option (Grid 12) := box27031_14_gram263_run0Rows.map Grid.ofRows
private theorem box27031_14_gram263_run0_eq : (box27031_14_gram261_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_14_gram263_run0 := by decide +kernel

private theorem box27031_14_gram263_run : box27031_14_gram261_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_14_gram263_run0 :=
  box27031_14_gram263_run0_eq

def box27031_14_gram263 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_14_gram263_checked : box27031_14_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram261_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram263_run (by decide +kernel)

def box27031_14_gram261 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram262 box27031_14_gram263
private theorem box27031_14_gram261_checked : box27031_14_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram260_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram261_run box27031_14_gram261_left_eq box27031_14_gram261_right_eq box27031_14_gram262_checked box27031_14_gram263_checked

private def box27031_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram260_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram264_run0 : Option (Grid 12) := box27031_14_gram264_run0Rows.map Grid.ofRows
private theorem box27031_14_gram264_run0_eq : (box27031_14_gram260_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram264_run0 := by decide +kernel

private theorem box27031_14_gram264_run : box27031_14_gram260_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram264_run0 :=
  box27031_14_gram264_run0_eq

private def box27031_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram264_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram264_left : Option (Grid 12) := box27031_14_gram264_leftRows.map Grid.ofRows
private theorem box27031_14_gram264_left_eq : splitChild? row27031Orientation.signs box27031_14_gram264_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram264_left := by decide +kernel

private def box27031_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram264_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram264_right : Option (Grid 12) := box27031_14_gram264_rightRows.map Grid.ofRows
private theorem box27031_14_gram264_right_eq : splitChild? row27031Orientation.signs box27031_14_gram264_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram264_right := by decide +kernel

private def box27031_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram264_left.bind (run row27031Orientation.signs 16 0x429792a3a971934142a032a0a340a130a42042979174714092a77194a974a470))).map Grid.toRows)
private def box27031_14_gram265_run0 : Option (Grid 12) := box27031_14_gram265_run0Rows.map Grid.ofRows
private theorem box27031_14_gram265_run0_eq : (box27031_14_gram264_left.bind (run row27031Orientation.signs 16 0x429792a3a971934142a032a0a340a130a42042979174714092a77194a974a470)) = box27031_14_gram265_run0 := by decide +kernel

private theorem box27031_14_gram265_run : box27031_14_gram264_left.bind (run row27031Orientation.signs 16 0x429792a3a971934142a032a0a340a130a42042979174714092a77194a974a470) = box27031_14_gram265_run0 :=
  box27031_14_gram265_run0_eq

def box27031_14_gram265 : Tree 12 := .close 16 0x429792a3a971934142a032a0a340a130a42042979174714092a77194a974a470
private theorem box27031_14_gram265_checked : box27031_14_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram264_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram265_run (by decide +kernel)

private def box27031_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram264_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140))).map Grid.toRows)
private def box27031_14_gram266_run0 : Option (Grid 12) := box27031_14_gram266_run0Rows.map Grid.ofRows
private theorem box27031_14_gram266_run0_eq : (box27031_14_gram264_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140)) = box27031_14_gram266_run0 := by decide +kernel

private theorem box27031_14_gram266_run : box27031_14_gram264_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140) = box27031_14_gram266_run0 :=
  box27031_14_gram266_run0_eq

def box27031_14_gram266 : Tree 12 := .close 10 0xa094907292a1a971a1402140917442a0a4707140
private theorem box27031_14_gram266_checked : box27031_14_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram264_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram266_run (by decide +kernel)

def box27031_14_gram264 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram265 box27031_14_gram266
private theorem box27031_14_gram264_checked : box27031_14_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram260_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram264_run box27031_14_gram264_left_eq box27031_14_gram264_right_eq box27031_14_gram265_checked box27031_14_gram266_checked

def box27031_14_gram260 : Tree 12 := .split 1 0xa430 0 7 (141622774436082) box27031_14_gram261 box27031_14_gram264
private theorem box27031_14_gram260_checked : box27031_14_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram259_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram260_run box27031_14_gram260_left_eq box27031_14_gram260_right_eq box27031_14_gram261_checked box27031_14_gram264_checked

private def box27031_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram259_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_14_gram267_run0 : Option (Grid 12) := box27031_14_gram267_run0Rows.map Grid.ofRows
private theorem box27031_14_gram267_run0_eq : (box27031_14_gram259_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_14_gram267_run0 := by decide +kernel

private theorem box27031_14_gram267_run : box27031_14_gram259_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_14_gram267_run0 :=
  box27031_14_gram267_run0_eq

private def box27031_14_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram267_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram267_left : Option (Grid 12) := box27031_14_gram267_leftRows.map Grid.ofRows
private theorem box27031_14_gram267_left_eq : splitChild? row27031Orientation.signs box27031_14_gram267_run0 0 0 0 7 (141622774436082) false = box27031_14_gram267_left := by decide +kernel

private def box27031_14_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram267_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram267_right : Option (Grid 12) := box27031_14_gram267_rightRows.map Grid.ofRows
private theorem box27031_14_gram267_right_eq : splitChild? row27031Orientation.signs box27031_14_gram267_run0 0 0 0 7 (141622774436082) true = box27031_14_gram267_right := by decide +kernel

private def box27031_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram267_left.bind (run row27031Orientation.signs 6 0x9174713073a0a27073407140))).map Grid.toRows)
private def box27031_14_gram268_run0 : Option (Grid 12) := box27031_14_gram268_run0Rows.map Grid.ofRows
private theorem box27031_14_gram268_run0_eq : (box27031_14_gram267_left.bind (run row27031Orientation.signs 6 0x9174713073a0a27073407140)) = box27031_14_gram268_run0 := by decide +kernel

private theorem box27031_14_gram268_run : box27031_14_gram267_left.bind (run row27031Orientation.signs 6 0x9174713073a0a27073407140) = box27031_14_gram268_run0 :=
  box27031_14_gram268_run0_eq

private def box27031_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram268_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram268_left : Option (Grid 12) := box27031_14_gram268_leftRows.map Grid.ofRows
private theorem box27031_14_gram268_left_eq : splitChild? row27031Orientation.signs box27031_14_gram268_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram268_left := by decide +kernel

private def box27031_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram268_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram268_right : Option (Grid 12) := box27031_14_gram268_rightRows.map Grid.ofRows
private theorem box27031_14_gram268_right_eq : splitChild? row27031Orientation.signs box27031_14_gram268_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram268_right := by decide +kernel

private def box27031_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram268_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_14_gram269_run0 : Option (Grid 12) := box27031_14_gram269_run0Rows.map Grid.ofRows
private theorem box27031_14_gram269_run0_eq : (box27031_14_gram268_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_14_gram269_run0 := by decide +kernel

private theorem box27031_14_gram269_run : box27031_14_gram268_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_14_gram269_run0 :=
  box27031_14_gram269_run0_eq

def box27031_14_gram269 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_14_gram269_checked : box27031_14_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram268_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram269_run (by decide +kernel)

private def box27031_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram268_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_14_gram270_run0 : Option (Grid 12) := box27031_14_gram270_run0Rows.map Grid.ofRows
private theorem box27031_14_gram270_run0_eq : (box27031_14_gram268_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_14_gram270_run0 := by decide +kernel

private theorem box27031_14_gram270_run : box27031_14_gram268_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_14_gram270_run0 :=
  box27031_14_gram270_run0_eq

def box27031_14_gram270 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_14_gram270_checked : box27031_14_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram268_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram270_run (by decide +kernel)

def box27031_14_gram268 : Tree 12 := .split 6 0x9174713073a0a27073407140 4 7 (-141622774436083) box27031_14_gram269 box27031_14_gram270
private theorem box27031_14_gram268_checked : box27031_14_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram267_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram268_run box27031_14_gram268_left_eq box27031_14_gram268_right_eq box27031_14_gram269_checked box27031_14_gram270_checked

private def box27031_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram267_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram271_run0 : Option (Grid 12) := box27031_14_gram271_run0Rows.map Grid.ofRows
private theorem box27031_14_gram271_run0_eq : (box27031_14_gram267_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram271_run0 := by decide +kernel

private theorem box27031_14_gram271_run : box27031_14_gram267_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram271_run0 :=
  box27031_14_gram271_run0_eq

private def box27031_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram271_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram271_left : Option (Grid 12) := box27031_14_gram271_leftRows.map Grid.ofRows
private theorem box27031_14_gram271_left_eq : splitChild? row27031Orientation.signs box27031_14_gram271_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram271_left := by decide +kernel

private def box27031_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram271_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram271_right : Option (Grid 12) := box27031_14_gram271_rightRows.map Grid.ofRows
private theorem box27031_14_gram271_right_eq : splitChild? row27031Orientation.signs box27031_14_gram271_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram271_right := by decide +kernel

private def box27031_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram271_left.bind (run row27031Orientation.signs 9 0xa0949074907292a092a790a4a9749074a470))).map Grid.toRows)
private def box27031_14_gram272_run0 : Option (Grid 12) := box27031_14_gram272_run0Rows.map Grid.ofRows
private theorem box27031_14_gram272_run0_eq : (box27031_14_gram271_left.bind (run row27031Orientation.signs 9 0xa0949074907292a092a790a4a9749074a470)) = box27031_14_gram272_run0 := by decide +kernel

private theorem box27031_14_gram272_run : box27031_14_gram271_left.bind (run row27031Orientation.signs 9 0xa0949074907292a092a790a4a9749074a470) = box27031_14_gram272_run0 :=
  box27031_14_gram272_run0_eq

def box27031_14_gram272 : Tree 12 := .close 9 0xa0949074907292a092a790a4a9749074a470
private theorem box27031_14_gram272_checked : box27031_14_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram271_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram272_run (by decide +kernel)

private def box27031_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram271_right.bind (run row27031Orientation.signs 9 0x70949074907292a092a790a4a9749074a470))).map Grid.toRows)
private def box27031_14_gram273_run0 : Option (Grid 12) := box27031_14_gram273_run0Rows.map Grid.ofRows
private theorem box27031_14_gram273_run0_eq : (box27031_14_gram271_right.bind (run row27031Orientation.signs 9 0x70949074907292a092a790a4a9749074a470)) = box27031_14_gram273_run0 := by decide +kernel

private theorem box27031_14_gram273_run : box27031_14_gram271_right.bind (run row27031Orientation.signs 9 0x70949074907292a092a790a4a9749074a470) = box27031_14_gram273_run0 :=
  box27031_14_gram273_run0_eq

def box27031_14_gram273 : Tree 12 := .close 9 0x70949074907292a092a790a4a9749074a470
private theorem box27031_14_gram273_checked : box27031_14_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram271_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram273_run (by decide +kernel)

def box27031_14_gram271 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram272 box27031_14_gram273
private theorem box27031_14_gram271_checked : box27031_14_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram267_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram271_run box27031_14_gram271_left_eq box27031_14_gram271_right_eq box27031_14_gram272_checked box27031_14_gram273_checked

def box27031_14_gram267 : Tree 12 := .split 1 0xa430 0 7 (141622774436082) box27031_14_gram268 box27031_14_gram271
private theorem box27031_14_gram267_checked : box27031_14_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram259_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram267_run box27031_14_gram267_left_eq box27031_14_gram267_right_eq box27031_14_gram268_checked box27031_14_gram271_checked

def box27031_14_gram259 : Tree 12 := .split 0 0x0 0 10 (-46717223721125) box27031_14_gram260 box27031_14_gram267
private theorem box27031_14_gram259_checked : box27031_14_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram247_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram259_run box27031_14_gram259_left_eq box27031_14_gram259_right_eq box27031_14_gram260_checked box27031_14_gram267_checked

def box27031_14_gram247 : Tree 12 := .split 1 0x9072 4 7 (-164191656871557) box27031_14_gram248 box27031_14_gram259
private theorem box27031_14_gram247_checked : box27031_14_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram246_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram247_run box27031_14_gram247_left_eq box27031_14_gram247_right_eq box27031_14_gram248_checked box27031_14_gram259_checked

private def box27031_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram246_right.bind (run row27031Orientation.signs 6 0x4273a072a270327073407320))).map Grid.toRows)
private def box27031_14_gram274_run0 : Option (Grid 12) := box27031_14_gram274_run0Rows.map Grid.ofRows
private theorem box27031_14_gram274_run0_eq : (box27031_14_gram246_right.bind (run row27031Orientation.signs 6 0x4273a072a270327073407320)) = box27031_14_gram274_run0 := by decide +kernel

private theorem box27031_14_gram274_run : box27031_14_gram246_right.bind (run row27031Orientation.signs 6 0x4273a072a270327073407320) = box27031_14_gram274_run0 :=
  box27031_14_gram274_run0_eq

private def box27031_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram274_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram274_left : Option (Grid 12) := box27031_14_gram274_leftRows.map Grid.ofRows
private theorem box27031_14_gram274_left_eq : splitChild? row27031Orientation.signs box27031_14_gram274_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram274_left := by decide +kernel

private def box27031_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram274_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram274_right : Option (Grid 12) := box27031_14_gram274_rightRows.map Grid.ofRows
private theorem box27031_14_gram274_right_eq : splitChild? row27031Orientation.signs box27031_14_gram274_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram274_right := by decide +kernel

private def box27031_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram274_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_14_gram275_run0 : Option (Grid 12) := box27031_14_gram275_run0Rows.map Grid.ofRows
private theorem box27031_14_gram275_run0_eq : (box27031_14_gram274_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_14_gram275_run0 := by decide +kernel

private theorem box27031_14_gram275_run : box27031_14_gram274_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_14_gram275_run0 :=
  box27031_14_gram275_run0_eq

def box27031_14_gram275 : Tree 12 := .close 1 0x7043
private theorem box27031_14_gram275_checked : box27031_14_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram274_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram275_run (by decide +kernel)

private theorem box27031_14_gram276_run : box27031_14_gram274_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram274_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram274_right

private def box27031_14_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram274_right 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram276_left : Option (Grid 12) := box27031_14_gram276_leftRows.map Grid.ofRows
private theorem box27031_14_gram276_left_eq : splitChild? row27031Orientation.signs box27031_14_gram274_right 0 0 0 7 (186760539307031) false = box27031_14_gram276_left := by decide +kernel

private def box27031_14_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram274_right 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram276_right : Option (Grid 12) := box27031_14_gram276_rightRows.map Grid.ofRows
private theorem box27031_14_gram276_right_eq : splitChild? row27031Orientation.signs box27031_14_gram274_right 0 0 0 7 (186760539307031) true = box27031_14_gram276_right := by decide +kernel

private def box27031_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram276_left.bind (run row27031Orientation.signs 8 0x42a0a430a0722130a470a27032707340))).map Grid.toRows)
private def box27031_14_gram277_run0 : Option (Grid 12) := box27031_14_gram277_run0Rows.map Grid.ofRows
private theorem box27031_14_gram277_run0_eq : (box27031_14_gram276_left.bind (run row27031Orientation.signs 8 0x42a0a430a0722130a470a27032707340)) = box27031_14_gram277_run0 := by decide +kernel

private theorem box27031_14_gram277_run : box27031_14_gram276_left.bind (run row27031Orientation.signs 8 0x42a0a430a0722130a470a27032707340) = box27031_14_gram277_run0 :=
  box27031_14_gram277_run0_eq

private def box27031_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram277_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram277_left : Option (Grid 12) := box27031_14_gram277_leftRows.map Grid.ofRows
private theorem box27031_14_gram277_left_eq : splitChild? row27031Orientation.signs box27031_14_gram277_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram277_left := by decide +kernel

private def box27031_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram277_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram277_right : Option (Grid 12) := box27031_14_gram277_rightRows.map Grid.ofRows
private theorem box27031_14_gram277_right_eq : splitChild? row27031Orientation.signs box27031_14_gram277_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram277_right := by decide +kernel

private def box27031_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram277_left.bind (run row27031Orientation.signs 12 0x21404297219792a09174907292a790a77194a974a4707140))).map Grid.toRows)
private def box27031_14_gram278_run0 : Option (Grid 12) := box27031_14_gram278_run0Rows.map Grid.ofRows
private theorem box27031_14_gram278_run0_eq : (box27031_14_gram277_left.bind (run row27031Orientation.signs 12 0x21404297219792a09174907292a790a77194a974a4707140)) = box27031_14_gram278_run0 := by decide +kernel

private theorem box27031_14_gram278_run : box27031_14_gram277_left.bind (run row27031Orientation.signs 12 0x21404297219792a09174907292a790a77194a974a4707140) = box27031_14_gram278_run0 :=
  box27031_14_gram278_run0_eq

def box27031_14_gram278 : Tree 12 := .close 12 0x21404297219792a09174907292a790a77194a974a4707140
private theorem box27031_14_gram278_checked : box27031_14_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram277_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram278_run (by decide +kernel)

private def box27031_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram277_right.bind (run row27031Orientation.signs 19 0x7420429792a4a974a273a3403240a4204297923132a0a340a420429792319341917442707140))).map Grid.toRows)
private def box27031_14_gram279_run0 : Option (Grid 12) := box27031_14_gram279_run0Rows.map Grid.ofRows
private theorem box27031_14_gram279_run0_eq : (box27031_14_gram277_right.bind (run row27031Orientation.signs 19 0x7420429792a4a974a273a3403240a4204297923132a0a340a420429792319341917442707140)) = box27031_14_gram279_run0 := by decide +kernel

private theorem box27031_14_gram279_run : box27031_14_gram277_right.bind (run row27031Orientation.signs 19 0x7420429792a4a974a273a3403240a4204297923132a0a340a420429792319341917442707140) = box27031_14_gram279_run0 :=
  box27031_14_gram279_run0_eq

def box27031_14_gram279 : Tree 12 := .close 19 0x7420429792a4a974a273a3403240a4204297923132a0a340a420429792319341917442707140
private theorem box27031_14_gram279_checked : box27031_14_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram277_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram279_run (by decide +kernel)

def box27031_14_gram277 : Tree 12 := .split 8 0x42a0a430a0722130a470a27032707340 4 7 (-141622774436083) box27031_14_gram278 box27031_14_gram279
private theorem box27031_14_gram277_checked : box27031_14_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram276_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram277_run box27031_14_gram277_left_eq box27031_14_gram277_right_eq box27031_14_gram278_checked box27031_14_gram279_checked

private def box27031_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram276_right.bind (run row27031Orientation.signs 32 0x7194917292a021a0a270a1307130213090a7a97470a2a0729072923132a0a470a270a3407340a4307430213093749174217370a2a072a470a2703270734071307320))).map Grid.toRows)
private def box27031_14_gram280_run0 : Option (Grid 12) := box27031_14_gram280_run0Rows.map Grid.ofRows
private theorem box27031_14_gram280_run0_eq : (box27031_14_gram276_right.bind (run row27031Orientation.signs 32 0x7194917292a021a0a270a1307130213090a7a97470a2a0729072923132a0a470a270a3407340a4307430213093749174217370a2a072a470a2703270734071307320)) = box27031_14_gram280_run0 := by decide +kernel

private def box27031_14_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram280_run0.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_14_gram280_run32 : Option (Grid 12) := box27031_14_gram280_run32Rows.map Grid.ofRows
private theorem box27031_14_gram280_run32_eq : (box27031_14_gram280_run0.bind (run row27031Orientation.signs 1 0x7194)) = box27031_14_gram280_run32 := by decide +kernel

private theorem box27031_14_gram280_run : box27031_14_gram276_right.bind (run row27031Orientation.signs 33 0x7194917292a021a0a270a1307130213090a7a97470a2a0729072923132a0a470a270a3407340a4307430213093749174217370a2a072a470a2703270734071307320) = box27031_14_gram280_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0x7194917292a021a0a270a1307130213090a7a97470a2a0729072923132a0a470a270a3407340a4307430213093749174217370a2a072a470a2703270734071307320 box27031_14_gram280_run0_eq (box27031_14_gram280_run32_eq)

def box27031_14_gram280 : Tree 12 := .close 33 0x7194917292a021a0a270a1307130213090a7a97470a2a0729072923132a0a470a270a3407340a4307430213093749174217370a2a072a470a2703270734071307320
private theorem box27031_14_gram280_checked : box27031_14_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram276_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram280_run (by decide +kernel)

def box27031_14_gram276 : Tree 12 := .split 0 0x0 0 7 (186760539307031) box27031_14_gram277 box27031_14_gram280
private theorem box27031_14_gram276_checked : box27031_14_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram274_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram276_run box27031_14_gram276_left_eq box27031_14_gram276_right_eq box27031_14_gram277_checked box27031_14_gram280_checked

def box27031_14_gram274 : Tree 12 := .split 6 0x4273a072a270327073407320 4 7 (-164191656871557) box27031_14_gram275 box27031_14_gram276
private theorem box27031_14_gram274_checked : box27031_14_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram246_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram274_run box27031_14_gram274_left_eq box27031_14_gram274_right_eq box27031_14_gram275_checked box27031_14_gram276_checked

def box27031_14_gram246 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box27031_14_gram247 box27031_14_gram274
private theorem box27031_14_gram246_checked : box27031_14_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram246_run box27031_14_gram246_left_eq box27031_14_gram246_right_eq box27031_14_gram247_checked box27031_14_gram274_checked

def box27031_14_gram204 : Tree 12 := .split 2 0xa4977194 0 10 (-69947537724179) box27031_14_gram205 box27031_14_gram246
theorem box27031_14_gram204_checked : box27031_14_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram203_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram204_run box27031_14_gram204_left_eq box27031_14_gram204_right_eq box27031_14_gram205_checked box27031_14_gram246_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
