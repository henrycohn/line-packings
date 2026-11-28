module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram209_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_15_gram210_run0 : Option (Grid 12) := box27031_15_gram210_run0Rows.map Grid.ofRows
private theorem box27031_15_gram210_run0_eq : (box27031_15_gram209_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_15_gram210_run0 := by decide +kernel

private theorem box27031_15_gram210_run : box27031_15_gram209_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_15_gram210_run0 :=
  box27031_15_gram210_run0_eq

private def box27031_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram210_run0 0 0 0 10 (-70647831499354) false).map Grid.toRows)
private def box27031_15_gram210_left : Option (Grid 12) := box27031_15_gram210_leftRows.map Grid.ofRows
private theorem box27031_15_gram210_left_eq : splitChild? row27031Orientation.signs box27031_15_gram210_run0 0 0 0 10 (-70647831499354) false = box27031_15_gram210_left := by decide +kernel

private def box27031_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram210_run0 0 0 0 10 (-70647831499354) true).map Grid.toRows)
private def box27031_15_gram210_right : Option (Grid 12) := box27031_15_gram210_rightRows.map Grid.ofRows
private theorem box27031_15_gram210_right_eq : splitChild? row27031Orientation.signs box27031_15_gram210_run0 0 0 0 10 (-70647831499354) true = box27031_15_gram210_right := by decide +kernel

private theorem box27031_15_gram211_run : box27031_15_gram210_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram210_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram210_left

private def box27031_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram210_left 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27031_15_gram211_left : Option (Grid 12) := box27031_15_gram211_leftRows.map Grid.ofRows
private theorem box27031_15_gram211_left_eq : splitChild? row27031Orientation.signs box27031_15_gram210_left 0 0 0 7 (164743236225479) false = box27031_15_gram211_left := by decide +kernel

private def box27031_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram210_left 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27031_15_gram211_right : Option (Grid 12) := box27031_15_gram211_rightRows.map Grid.ofRows
private theorem box27031_15_gram211_right_eq : splitChild? row27031Orientation.signs box27031_15_gram210_left 0 0 0 7 (164743236225479) true = box27031_15_gram211_right := by decide +kernel

private theorem box27031_15_gram212_run : box27031_15_gram211_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram211_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram211_left

private def box27031_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram211_left 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram212_left : Option (Grid 12) := box27031_15_gram212_leftRows.map Grid.ofRows
private theorem box27031_15_gram212_left_eq : splitChild? row27031Orientation.signs box27031_15_gram211_left 0 0 4 7 (-164743236225480) false = box27031_15_gram212_left := by decide +kernel

private def box27031_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram211_left 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram212_right : Option (Grid 12) := box27031_15_gram212_rightRows.map Grid.ofRows
private theorem box27031_15_gram212_right_eq : splitChild? row27031Orientation.signs box27031_15_gram211_left 0 0 4 7 (-164743236225480) true = box27031_15_gram212_right := by decide +kernel

private def box27031_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram212_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_15_gram213_run0 : Option (Grid 12) := box27031_15_gram213_run0Rows.map Grid.ofRows
private theorem box27031_15_gram213_run0_eq : (box27031_15_gram212_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_15_gram213_run0 := by decide +kernel

private theorem box27031_15_gram213_run : box27031_15_gram212_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_15_gram213_run0 :=
  box27031_15_gram213_run0_eq

private def box27031_15_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram213_run0 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram213_left : Option (Grid 12) := box27031_15_gram213_leftRows.map Grid.ofRows
private theorem box27031_15_gram213_left_eq : splitChild? row27031Orientation.signs box27031_15_gram213_run0 0 0 0 10 (-93823002524368) false = box27031_15_gram213_left := by decide +kernel

private def box27031_15_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram213_run0 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram213_right : Option (Grid 12) := box27031_15_gram213_rightRows.map Grid.ofRows
private theorem box27031_15_gram213_right_eq : splitChild? row27031Orientation.signs box27031_15_gram213_run0 0 0 0 10 (-93823002524368) true = box27031_15_gram213_right := by decide +kernel

private def box27031_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram213_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_15_gram214_run0 : Option (Grid 12) := box27031_15_gram214_run0Rows.map Grid.ofRows
private theorem box27031_15_gram214_run0_eq : (box27031_15_gram213_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_15_gram214_run0 := by decide +kernel

private theorem box27031_15_gram214_run : box27031_15_gram213_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_15_gram214_run0 :=
  box27031_15_gram214_run0_eq

private def box27031_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram214_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram214_left : Option (Grid 12) := box27031_15_gram214_leftRows.map Grid.ofRows
private theorem box27031_15_gram214_left_eq : splitChild? row27031Orientation.signs box27031_15_gram214_run0 0 0 0 7 (142265425513499) false = box27031_15_gram214_left := by decide +kernel

private def box27031_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram214_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram214_right : Option (Grid 12) := box27031_15_gram214_rightRows.map Grid.ofRows
private theorem box27031_15_gram214_right_eq : splitChild? row27031Orientation.signs box27031_15_gram214_run0 0 0 0 7 (142265425513499) true = box27031_15_gram214_right := by decide +kernel

private def box27031_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram214_left.bind (run row27031Orientation.signs 6 0x42312130429732a0a130a270))).map Grid.toRows)
private def box27031_15_gram215_run0 : Option (Grid 12) := box27031_15_gram215_run0Rows.map Grid.ofRows
private theorem box27031_15_gram215_run0_eq : (box27031_15_gram214_left.bind (run row27031Orientation.signs 6 0x42312130429732a0a130a270)) = box27031_15_gram215_run0 := by decide +kernel

private theorem box27031_15_gram215_run : box27031_15_gram214_left.bind (run row27031Orientation.signs 6 0x42312130429732a0a130a270) = box27031_15_gram215_run0 :=
  box27031_15_gram215_run0_eq

private def box27031_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram215_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram215_left : Option (Grid 12) := box27031_15_gram215_leftRows.map Grid.ofRows
private theorem box27031_15_gram215_left_eq : splitChild? row27031Orientation.signs box27031_15_gram215_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram215_left := by decide +kernel

private def box27031_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram215_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram215_right : Option (Grid 12) := box27031_15_gram215_rightRows.map Grid.ofRows
private theorem box27031_15_gram215_right_eq : splitChild? row27031Orientation.signs box27031_15_gram215_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram215_right := by decide +kernel

private def box27031_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram215_left.bind (run row27031Orientation.signs 14 0x90439372907292a1a97190719341917432a0a340a497719473407140))).map Grid.toRows)
private def box27031_15_gram216_run0 : Option (Grid 12) := box27031_15_gram216_run0Rows.map Grid.ofRows
private theorem box27031_15_gram216_run0_eq : (box27031_15_gram215_left.bind (run row27031Orientation.signs 14 0x90439372907292a1a97190719341917432a0a340a497719473407140)) = box27031_15_gram216_run0 := by decide +kernel

private theorem box27031_15_gram216_run : box27031_15_gram215_left.bind (run row27031Orientation.signs 14 0x90439372907292a1a97190719341917432a0a340a497719473407140) = box27031_15_gram216_run0 :=
  box27031_15_gram216_run0_eq

def box27031_15_gram216 : Tree 12 := .close 14 0x90439372907292a1a97190719341917432a0a340a497719473407140
private theorem box27031_15_gram216_checked : box27031_15_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram215_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram216_run (by decide +kernel)

private def box27031_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram215_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140))).map Grid.toRows)
private def box27031_15_gram217_run0 : Option (Grid 12) := box27031_15_gram217_run0Rows.map Grid.ofRows
private theorem box27031_15_gram217_run0_eq : (box27031_15_gram215_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140)) = box27031_15_gram217_run0 := by decide +kernel

private theorem box27031_15_gram217_run : box27031_15_gram215_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140) = box27031_15_gram217_run0 :=
  box27031_15_gram217_run0_eq

def box27031_15_gram217 : Tree 12 := .close 7 0x43212140429792a1a97191747140
private theorem box27031_15_gram217_checked : box27031_15_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram215_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram217_run (by decide +kernel)

def box27031_15_gram215 : Tree 12 := .split 6 0x42312130429732a0a130a270 4 7 (-187221046937460) box27031_15_gram216 box27031_15_gram217
private theorem box27031_15_gram215_checked : box27031_15_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram214_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram215_run box27031_15_gram215_left_eq box27031_15_gram215_right_eq box27031_15_gram216_checked box27031_15_gram217_checked

private def box27031_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram214_right.bind (run row27031Orientation.signs 32 0x312021404210429792a42143423132a0a490a340429792a4214390724231a4902130429792a4907292a1a9719071423142a032a0a430a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_15_gram218_run0 : Option (Grid 12) := box27031_15_gram218_run0Rows.map Grid.ofRows
private theorem box27031_15_gram218_run0_eq : (box27031_15_gram214_right.bind (run row27031Orientation.signs 32 0x312021404210429792a42143423132a0a490a340429792a4214390724231a4902130429792a4907292a1a9719071423142a032a0a430a1302130a3204297917432a0a2707140)) = box27031_15_gram218_run0 := by decide +kernel

private def box27031_15_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram218_run0.bind (run row27031Orientation.signs 3 0x312021404210))).map Grid.toRows)
private def box27031_15_gram218_run32 : Option (Grid 12) := box27031_15_gram218_run32Rows.map Grid.ofRows
private theorem box27031_15_gram218_run32_eq : (box27031_15_gram218_run0.bind (run row27031Orientation.signs 3 0x312021404210)) = box27031_15_gram218_run32 := by decide +kernel

private theorem box27031_15_gram218_run : box27031_15_gram214_right.bind (run row27031Orientation.signs 35 0x312021404210429792a42143423132a0a490a340429792a4214390724231a4902130429792a4907292a1a9719071423142a032a0a430a1302130a3204297917432a0a2707140) = box27031_15_gram218_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x312021404210429792a42143423132a0a490a340429792a4214390724231a4902130429792a4907292a1a9719071423142a032a0a430a1302130a3204297917432a0a2707140 box27031_15_gram218_run0_eq (box27031_15_gram218_run32_eq)

def box27031_15_gram218 : Tree 12 := .close 35 0x312021404210429792a42143423132a0a490a340429792a4214390724231a4902130429792a4907292a1a9719071423142a032a0a430a1302130a3204297917432a0a2707140
private theorem box27031_15_gram218_checked : box27031_15_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram214_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram218_run (by decide +kernel)

def box27031_15_gram214 : Tree 12 := .split 1 0xa340 0 7 (142265425513499) box27031_15_gram215 box27031_15_gram218
private theorem box27031_15_gram214_checked : box27031_15_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram213_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram214_run box27031_15_gram214_left_eq box27031_15_gram214_right_eq box27031_15_gram215_checked box27031_15_gram218_checked

private def box27031_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram213_right.bind (run row27031Orientation.signs 6 0x4230a13032a0a270a340a430))).map Grid.toRows)
private def box27031_15_gram219_run0 : Option (Grid 12) := box27031_15_gram219_run0Rows.map Grid.ofRows
private theorem box27031_15_gram219_run0_eq : (box27031_15_gram213_right.bind (run row27031Orientation.signs 6 0x4230a13032a0a270a340a430)) = box27031_15_gram219_run0 := by decide +kernel

private theorem box27031_15_gram219_run : box27031_15_gram213_right.bind (run row27031Orientation.signs 6 0x4230a13032a0a270a340a430) = box27031_15_gram219_run0 :=
  box27031_15_gram219_run0_eq

private def box27031_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram219_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram219_left : Option (Grid 12) := box27031_15_gram219_leftRows.map Grid.ofRows
private theorem box27031_15_gram219_left_eq : splitChild? row27031Orientation.signs box27031_15_gram219_run0 0 0 0 7 (142265425513499) false = box27031_15_gram219_left := by decide +kernel

private def box27031_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram219_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram219_right : Option (Grid 12) := box27031_15_gram219_rightRows.map Grid.ofRows
private theorem box27031_15_gram219_right_eq : splitChild? row27031Orientation.signs box27031_15_gram219_run0 0 0 0 7 (142265425513499) true = box27031_15_gram219_right := by decide +kernel

private def box27031_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram219_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270))).map Grid.toRows)
private def box27031_15_gram220_run0 : Option (Grid 12) := box27031_15_gram220_run0Rows.map Grid.ofRows
private theorem box27031_15_gram220_run0_eq : (box27031_15_gram219_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270)) = box27031_15_gram220_run0 := by decide +kernel

private theorem box27031_15_gram220_run : box27031_15_gram219_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270) = box27031_15_gram220_run0 :=
  box27031_15_gram220_run0_eq

private def box27031_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram220_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram220_left : Option (Grid 12) := box27031_15_gram220_leftRows.map Grid.ofRows
private theorem box27031_15_gram220_left_eq : splitChild? row27031Orientation.signs box27031_15_gram220_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram220_left := by decide +kernel

private def box27031_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram220_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram220_right : Option (Grid 12) := box27031_15_gram220_rightRows.map Grid.ofRows
private theorem box27031_15_gram220_right_eq : splitChild? row27031Orientation.signs box27031_15_gram220_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram220_right := by decide +kernel

private def box27031_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram220_left.bind (run row27031Orientation.signs 17 0x904393729072934192a09174907292a1a971907132a0a34071949174a47073407140))).map Grid.toRows)
private def box27031_15_gram221_run0 : Option (Grid 12) := box27031_15_gram221_run0Rows.map Grid.ofRows
private theorem box27031_15_gram221_run0_eq : (box27031_15_gram220_left.bind (run row27031Orientation.signs 17 0x904393729072934192a09174907292a1a971907132a0a34071949174a47073407140)) = box27031_15_gram221_run0 := by decide +kernel

private theorem box27031_15_gram221_run : box27031_15_gram220_left.bind (run row27031Orientation.signs 17 0x904393729072934192a09174907292a1a971907132a0a34071949174a47073407140) = box27031_15_gram221_run0 :=
  box27031_15_gram221_run0_eq

def box27031_15_gram221 : Tree 12 := .close 17 0x904393729072934192a09174907292a1a971907132a0a34071949174a47073407140
private theorem box27031_15_gram221_checked : box27031_15_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram220_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram221_run (by decide +kernel)

private def box27031_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram220_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140))).map Grid.toRows)
private def box27031_15_gram222_run0 : Option (Grid 12) := box27031_15_gram222_run0Rows.map Grid.ofRows
private theorem box27031_15_gram222_run0_eq : (box27031_15_gram220_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140)) = box27031_15_gram222_run0 := by decide +kernel

private theorem box27031_15_gram222_run : box27031_15_gram220_right.bind (run row27031Orientation.signs 7 0x43212140429792a1a97191747140) = box27031_15_gram222_run0 :=
  box27031_15_gram222_run0_eq

def box27031_15_gram222 : Tree 12 := .close 7 0x43212140429792a1a97191747140
private theorem box27031_15_gram222_checked : box27031_15_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram220_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram222_run (by decide +kernel)

def box27031_15_gram220 : Tree 12 := .split 4 0x4231213032a0a270 4 7 (-187221046937460) box27031_15_gram221 box27031_15_gram222
private theorem box27031_15_gram220_checked : box27031_15_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram219_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram220_run box27031_15_gram220_left_eq box27031_15_gram220_right_eq box27031_15_gram221_checked box27031_15_gram222_checked

private def box27031_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram219_right.bind (run row27031Orientation.signs 32 0x9432927193414231934091402140213071203210429792439043937290729071934121402130429792a4914321439372423132a0a490a340429792a490a42143a49042979072934192a091749072a971907142317130213092a79174a97132a0a270734071407320))).map Grid.toRows)
private def box27031_15_gram223_run0 : Option (Grid 12) := box27031_15_gram223_run0Rows.map Grid.ofRows
private theorem box27031_15_gram223_run0_eq : (box27031_15_gram219_right.bind (run row27031Orientation.signs 32 0x9432927193414231934091402140213071203210429792439043937290729071934121402130429792a4914321439372423132a0a490a340429792a490a42143a49042979072934192a091749072a971907142317130213092a79174a97132a0a270734071407320)) = box27031_15_gram223_run0 := by decide +kernel

private def box27031_15_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram223_run0.bind (run row27031Orientation.signs 20 0x94329271934142319340914021402130712032104297924390439372907290719341214021304297))).map Grid.toRows)
private def box27031_15_gram223_run32 : Option (Grid 12) := box27031_15_gram223_run32Rows.map Grid.ofRows
private theorem box27031_15_gram223_run32_eq : (box27031_15_gram223_run0.bind (run row27031Orientation.signs 20 0x94329271934142319340914021402130712032104297924390439372907290719341214021304297)) = box27031_15_gram223_run32 := by decide +kernel

private theorem box27031_15_gram223_run : box27031_15_gram219_right.bind (run row27031Orientation.signs 52 0x9432927193414231934091402140213071203210429792439043937290729071934121402130429792a4914321439372423132a0a490a340429792a490a42143a49042979072934192a091749072a971907142317130213092a79174a97132a0a270734071407320) = box27031_15_gram223_run32 :=
  run_from_eq row27031Orientation.signs 32 20 0x9432927193414231934091402140213071203210429792439043937290729071934121402130429792a4914321439372423132a0a490a340429792a490a42143a49042979072934192a091749072a971907142317130213092a79174a97132a0a270734071407320 box27031_15_gram223_run0_eq (box27031_15_gram223_run32_eq)

def box27031_15_gram223 : Tree 12 := .close 52 0x9432927193414231934091402140213071203210429792439043937290729071934121402130429792a4914321439372423132a0a490a340429792a490a42143a49042979072934192a091749072a971907142317130213092a79174a97132a0a270734071407320
private theorem box27031_15_gram223_checked : box27031_15_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram219_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram223_run (by decide +kernel)

def box27031_15_gram219 : Tree 12 := .split 6 0x4230a13032a0a270a340a430 0 7 (142265425513499) box27031_15_gram220 box27031_15_gram223
private theorem box27031_15_gram219_checked : box27031_15_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram213_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram219_run box27031_15_gram219_left_eq box27031_15_gram219_right_eq box27031_15_gram220_checked box27031_15_gram223_checked

def box27031_15_gram213 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-93823002524368) box27031_15_gram214 box27031_15_gram219
private theorem box27031_15_gram213_checked : box27031_15_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram213_run box27031_15_gram213_left_eq box27031_15_gram213_right_eq box27031_15_gram214_checked box27031_15_gram219_checked

private theorem box27031_15_gram224_run : box27031_15_gram212_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram212_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram212_right

private def box27031_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram212_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram224_left : Option (Grid 12) := box27031_15_gram224_leftRows.map Grid.ofRows
private theorem box27031_15_gram224_left_eq : splitChild? row27031Orientation.signs box27031_15_gram212_right 0 0 0 10 (-93823002524368) false = box27031_15_gram224_left := by decide +kernel

private def box27031_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram212_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram224_right : Option (Grid 12) := box27031_15_gram224_rightRows.map Grid.ofRows
private theorem box27031_15_gram224_right_eq : splitChild? row27031Orientation.signs box27031_15_gram212_right 0 0 0 10 (-93823002524368) true = box27031_15_gram224_right := by decide +kernel

private def box27031_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram224_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310))).map Grid.toRows)
private def box27031_15_gram225_run0 : Option (Grid 12) := box27031_15_gram225_run0Rows.map Grid.ofRows
private theorem box27031_15_gram225_run0_eq : (box27031_15_gram224_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310)) = box27031_15_gram225_run0 := by decide +kernel

private theorem box27031_15_gram225_run : box27031_15_gram224_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310) = box27031_15_gram225_run0 :=
  box27031_15_gram225_run0_eq

private def box27031_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram225_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram225_left : Option (Grid 12) := box27031_15_gram225_leftRows.map Grid.ofRows
private theorem box27031_15_gram225_left_eq : splitChild? row27031Orientation.signs box27031_15_gram225_run0 0 0 0 7 (142265425513499) false = box27031_15_gram225_left := by decide +kernel

private def box27031_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram225_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram225_right : Option (Grid 12) := box27031_15_gram225_rightRows.map Grid.ofRows
private theorem box27031_15_gram225_right_eq : splitChild? row27031Orientation.signs box27031_15_gram225_run0 0 0 0 7 (142265425513499) true = box27031_15_gram225_right := by decide +kernel

private def box27031_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram225_left.bind (run row27031Orientation.signs 2 0x2130a270))).map Grid.toRows)
private def box27031_15_gram226_run0 : Option (Grid 12) := box27031_15_gram226_run0Rows.map Grid.ofRows
private theorem box27031_15_gram226_run0_eq : (box27031_15_gram225_left.bind (run row27031Orientation.signs 2 0x2130a270)) = box27031_15_gram226_run0 := by decide +kernel

private theorem box27031_15_gram226_run : box27031_15_gram225_left.bind (run row27031Orientation.signs 2 0x2130a270) = box27031_15_gram226_run0 :=
  box27031_15_gram226_run0_eq

private def box27031_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram226_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram226_left : Option (Grid 12) := box27031_15_gram226_leftRows.map Grid.ofRows
private theorem box27031_15_gram226_left_eq : splitChild? row27031Orientation.signs box27031_15_gram226_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram226_left := by decide +kernel

private def box27031_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram226_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram226_right : Option (Grid 12) := box27031_15_gram226_rightRows.map Grid.ofRows
private theorem box27031_15_gram226_right_eq : splitChild? row27031Orientation.signs box27031_15_gram226_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram226_right := by decide +kernel

private def box27031_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram226_left.bind (run row27031Orientation.signs 18 0x209792a490a4a974907292a1a971907142a0a470a430a1307130a4979174a37073407140))).map Grid.toRows)
private def box27031_15_gram227_run0 : Option (Grid 12) := box27031_15_gram227_run0Rows.map Grid.ofRows
private theorem box27031_15_gram227_run0_eq : (box27031_15_gram226_left.bind (run row27031Orientation.signs 18 0x209792a490a4a974907292a1a971907142a0a470a430a1307130a4979174a37073407140)) = box27031_15_gram227_run0 := by decide +kernel

private theorem box27031_15_gram227_run : box27031_15_gram226_left.bind (run row27031Orientation.signs 18 0x209792a490a4a974907292a1a971907142a0a470a430a1307130a4979174a37073407140) = box27031_15_gram227_run0 :=
  box27031_15_gram227_run0_eq

def box27031_15_gram227 : Tree 12 := .close 18 0x209792a490a4a974907292a1a971907142a0a470a430a1307130a4979174a37073407140
private theorem box27031_15_gram227_checked : box27031_15_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram226_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram227_run (by decide +kernel)

private def box27031_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram226_right.bind (run row27031Orientation.signs 11 0x9074907292a19031a130937491749074a37073407140))).map Grid.toRows)
private def box27031_15_gram228_run0 : Option (Grid 12) := box27031_15_gram228_run0Rows.map Grid.ofRows
private theorem box27031_15_gram228_run0_eq : (box27031_15_gram226_right.bind (run row27031Orientation.signs 11 0x9074907292a19031a130937491749074a37073407140)) = box27031_15_gram228_run0 := by decide +kernel

private theorem box27031_15_gram228_run : box27031_15_gram226_right.bind (run row27031Orientation.signs 11 0x9074907292a19031a130937491749074a37073407140) = box27031_15_gram228_run0 :=
  box27031_15_gram228_run0_eq

def box27031_15_gram228 : Tree 12 := .close 11 0x9074907292a19031a130937491749074a37073407140
private theorem box27031_15_gram228_checked : box27031_15_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram226_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram228_run (by decide +kernel)

def box27031_15_gram226 : Tree 12 := .split 2 0x2130a270 4 7 (-142265425513501) box27031_15_gram227 box27031_15_gram228
private theorem box27031_15_gram226_checked : box27031_15_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram225_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram226_run box27031_15_gram226_left_eq box27031_15_gram226_right_eq box27031_15_gram227_checked box27031_15_gram228_checked

private def box27031_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram225_right.bind (run row27031Orientation.signs 6 0x4231213032a0a130a320a270))).map Grid.toRows)
private def box27031_15_gram229_run0 : Option (Grid 12) := box27031_15_gram229_run0Rows.map Grid.ofRows
private theorem box27031_15_gram229_run0_eq : (box27031_15_gram225_right.bind (run row27031Orientation.signs 6 0x4231213032a0a130a320a270)) = box27031_15_gram229_run0 := by decide +kernel

private theorem box27031_15_gram229_run : box27031_15_gram225_right.bind (run row27031Orientation.signs 6 0x4231213032a0a130a320a270) = box27031_15_gram229_run0 :=
  box27031_15_gram229_run0_eq

private def box27031_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram229_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram229_left : Option (Grid 12) := box27031_15_gram229_leftRows.map Grid.ofRows
private theorem box27031_15_gram229_left_eq : splitChild? row27031Orientation.signs box27031_15_gram229_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram229_left := by decide +kernel

private def box27031_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram229_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram229_right : Option (Grid 12) := box27031_15_gram229_rightRows.map Grid.ofRows
private theorem box27031_15_gram229_right_eq : splitChild? row27031Orientation.signs box27031_15_gram229_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram229_right := by decide +kernel

private def box27031_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram229_left.bind (run row27031Orientation.signs 8 0x7420429792a1a9719174719442707140))).map Grid.toRows)
private def box27031_15_gram230_run0 : Option (Grid 12) := box27031_15_gram230_run0Rows.map Grid.ofRows
private theorem box27031_15_gram230_run0_eq : (box27031_15_gram229_left.bind (run row27031Orientation.signs 8 0x7420429792a1a9719174719442707140)) = box27031_15_gram230_run0 := by decide +kernel

private theorem box27031_15_gram230_run : box27031_15_gram229_left.bind (run row27031Orientation.signs 8 0x7420429792a1a9719174719442707140) = box27031_15_gram230_run0 :=
  box27031_15_gram230_run0_eq

def box27031_15_gram230 : Tree 12 := .close 8 0x7420429792a1a9719174719442707140
private theorem box27031_15_gram230_checked : box27031_15_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram229_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram230_run (by decide +kernel)

private def box27031_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram229_right.bind (run row27031Orientation.signs 8 0xa0949074907292a1a9719174a4717140))).map Grid.toRows)
private def box27031_15_gram231_run0 : Option (Grid 12) := box27031_15_gram231_run0Rows.map Grid.ofRows
private theorem box27031_15_gram231_run0_eq : (box27031_15_gram229_right.bind (run row27031Orientation.signs 8 0xa0949074907292a1a9719174a4717140)) = box27031_15_gram231_run0 := by decide +kernel

private theorem box27031_15_gram231_run : box27031_15_gram229_right.bind (run row27031Orientation.signs 8 0xa0949074907292a1a9719174a4717140) = box27031_15_gram231_run0 :=
  box27031_15_gram231_run0_eq

def box27031_15_gram231 : Tree 12 := .close 8 0xa0949074907292a1a9719174a4717140
private theorem box27031_15_gram231_checked : box27031_15_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram229_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram231_run (by decide +kernel)

def box27031_15_gram229 : Tree 12 := .split 6 0x4231213032a0a130a320a270 4 7 (-142265425513501) box27031_15_gram230 box27031_15_gram231
private theorem box27031_15_gram229_checked : box27031_15_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram225_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram229_run box27031_15_gram229_left_eq box27031_15_gram229_right_eq box27031_15_gram230_checked box27031_15_gram231_checked

def box27031_15_gram225 : Tree 12 := .split 4 0x423032a0a270a310 0 7 (142265425513499) box27031_15_gram226 box27031_15_gram229
private theorem box27031_15_gram225_checked : box27031_15_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram224_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram225_run box27031_15_gram225_left_eq box27031_15_gram225_right_eq box27031_15_gram226_checked box27031_15_gram229_checked

private def box27031_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram224_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a130))).map Grid.toRows)
private def box27031_15_gram232_run0 : Option (Grid 12) := box27031_15_gram232_run0Rows.map Grid.ofRows
private theorem box27031_15_gram232_run0_eq : (box27031_15_gram224_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a130)) = box27031_15_gram232_run0 := by decide +kernel

private theorem box27031_15_gram232_run : box27031_15_gram224_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a130) = box27031_15_gram232_run0 :=
  box27031_15_gram232_run0_eq

private def box27031_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram232_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram232_left : Option (Grid 12) := box27031_15_gram232_leftRows.map Grid.ofRows
private theorem box27031_15_gram232_left_eq : splitChild? row27031Orientation.signs box27031_15_gram232_run0 0 0 0 7 (142265425513499) false = box27031_15_gram232_left := by decide +kernel

private def box27031_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram232_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram232_right : Option (Grid 12) := box27031_15_gram232_rightRows.map Grid.ofRows
private theorem box27031_15_gram232_right_eq : splitChild? row27031Orientation.signs box27031_15_gram232_run0 0 0 0 7 (142265425513499) true = box27031_15_gram232_right := by decide +kernel

private def box27031_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram232_left.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_15_gram233_run0 : Option (Grid 12) := box27031_15_gram233_run0Rows.map Grid.ofRows
private theorem box27031_15_gram233_run0_eq : (box27031_15_gram232_left.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_15_gram233_run0 := by decide +kernel

private theorem box27031_15_gram233_run : box27031_15_gram232_left.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_15_gram233_run0 :=
  box27031_15_gram233_run0_eq

private def box27031_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram233_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram233_left : Option (Grid 12) := box27031_15_gram233_leftRows.map Grid.ofRows
private theorem box27031_15_gram233_left_eq : splitChild? row27031Orientation.signs box27031_15_gram233_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram233_left := by decide +kernel

private def box27031_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram233_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram233_right : Option (Grid 12) := box27031_15_gram233_rightRows.map Grid.ofRows
private theorem box27031_15_gram233_right_eq : splitChild? row27031Orientation.signs box27031_15_gram233_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram233_right := by decide +kernel

private def box27031_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram233_left.bind (run row27031Orientation.signs 15 0x429792a4a97492a1a971a140714021407130a497917442a0a47073407140))).map Grid.toRows)
private def box27031_15_gram234_run0 : Option (Grid 12) := box27031_15_gram234_run0Rows.map Grid.ofRows
private theorem box27031_15_gram234_run0_eq : (box27031_15_gram233_left.bind (run row27031Orientation.signs 15 0x429792a4a97492a1a971a140714021407130a497917442a0a47073407140)) = box27031_15_gram234_run0 := by decide +kernel

private theorem box27031_15_gram234_run : box27031_15_gram233_left.bind (run row27031Orientation.signs 15 0x429792a4a97492a1a971a140714021407130a497917442a0a47073407140) = box27031_15_gram234_run0 :=
  box27031_15_gram234_run0_eq

def box27031_15_gram234 : Tree 12 := .close 15 0x429792a4a97492a1a971a140714021407130a497917442a0a47073407140
private theorem box27031_15_gram234_checked : box27031_15_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram233_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram234_run (by decide +kernel)

private def box27031_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram233_right.bind (run row27031Orientation.signs 9 0xa971a140a92092a790a4a9749174a4707140))).map Grid.toRows)
private def box27031_15_gram235_run0 : Option (Grid 12) := box27031_15_gram235_run0Rows.map Grid.ofRows
private theorem box27031_15_gram235_run0_eq : (box27031_15_gram233_right.bind (run row27031Orientation.signs 9 0xa971a140a92092a790a4a9749174a4707140)) = box27031_15_gram235_run0 := by decide +kernel

private theorem box27031_15_gram235_run : box27031_15_gram233_right.bind (run row27031Orientation.signs 9 0xa971a140a92092a790a4a9749174a4707140) = box27031_15_gram235_run0 :=
  box27031_15_gram235_run0_eq

def box27031_15_gram235 : Tree 12 := .close 9 0xa971a140a92092a790a4a9749174a4707140
private theorem box27031_15_gram235_checked : box27031_15_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram235_run (by decide +kernel)

def box27031_15_gram233 : Tree 12 := .split 2 0x90a7a270 4 7 (-142265425513501) box27031_15_gram234 box27031_15_gram235
private theorem box27031_15_gram233_checked : box27031_15_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram232_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram233_run box27031_15_gram233_left_eq box27031_15_gram233_right_eq box27031_15_gram234_checked box27031_15_gram235_checked

private def box27031_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram232_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_15_gram236_run0 : Option (Grid 12) := box27031_15_gram236_run0Rows.map Grid.ofRows
private theorem box27031_15_gram236_run0_eq : (box27031_15_gram232_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_15_gram236_run0 := by decide +kernel

private theorem box27031_15_gram236_run : box27031_15_gram232_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_15_gram236_run0 :=
  box27031_15_gram236_run0_eq

private def box27031_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram236_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram236_left : Option (Grid 12) := box27031_15_gram236_leftRows.map Grid.ofRows
private theorem box27031_15_gram236_left_eq : splitChild? row27031Orientation.signs box27031_15_gram236_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram236_left := by decide +kernel

private def box27031_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram236_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram236_right : Option (Grid 12) := box27031_15_gram236_rightRows.map Grid.ofRows
private theorem box27031_15_gram236_right_eq : splitChild? row27031Orientation.signs box27031_15_gram236_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram236_right := by decide +kernel

private def box27031_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram236_left.bind (run row27031Orientation.signs 12 0x43212140429792a1a9712130917442a032a0a34071407194))).map Grid.toRows)
private def box27031_15_gram237_run0 : Option (Grid 12) := box27031_15_gram237_run0Rows.map Grid.ofRows
private theorem box27031_15_gram237_run0_eq : (box27031_15_gram236_left.bind (run row27031Orientation.signs 12 0x43212140429792a1a9712130917442a032a0a34071407194)) = box27031_15_gram237_run0 := by decide +kernel

private theorem box27031_15_gram237_run : box27031_15_gram236_left.bind (run row27031Orientation.signs 12 0x43212140429792a1a9712130917442a032a0a34071407194) = box27031_15_gram237_run0 :=
  box27031_15_gram237_run0_eq

def box27031_15_gram237 : Tree 12 := .close 12 0x43212140429792a1a9712130917442a032a0a34071407194
private theorem box27031_15_gram237_checked : box27031_15_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram236_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram237_run (by decide +kernel)

private def box27031_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram236_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140))).map Grid.toRows)
private def box27031_15_gram238_run0 : Option (Grid 12) := box27031_15_gram238_run0Rows.map Grid.ofRows
private theorem box27031_15_gram238_run0_eq : (box27031_15_gram236_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140)) = box27031_15_gram238_run0 := by decide +kernel

private theorem box27031_15_gram238_run : box27031_15_gram236_right.bind (run row27031Orientation.signs 11 0xa0949074907292a1a971a430a1309174a37073407140) = box27031_15_gram238_run0 :=
  box27031_15_gram238_run0_eq

def box27031_15_gram238 : Tree 12 := .close 11 0xa0949074907292a1a971a430a1309174a37073407140
private theorem box27031_15_gram238_checked : box27031_15_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram238_run (by decide +kernel)

def box27031_15_gram236 : Tree 12 := .split 2 0xa2707320 4 7 (-142265425513501) box27031_15_gram237 box27031_15_gram238
private theorem box27031_15_gram236_checked : box27031_15_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram232_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram236_run box27031_15_gram236_left_eq box27031_15_gram236_right_eq box27031_15_gram237_checked box27031_15_gram238_checked

def box27031_15_gram232 : Tree 12 := .split 5 0x423032a0a270a430a130 0 7 (142265425513499) box27031_15_gram233 box27031_15_gram236
private theorem box27031_15_gram232_checked : box27031_15_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram224_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram232_run box27031_15_gram232_left_eq box27031_15_gram232_right_eq box27031_15_gram233_checked box27031_15_gram236_checked

def box27031_15_gram224 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram225 box27031_15_gram232
private theorem box27031_15_gram224_checked : box27031_15_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram212_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram224_run box27031_15_gram224_left_eq box27031_15_gram224_right_eq box27031_15_gram225_checked box27031_15_gram232_checked

def box27031_15_gram212 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram213 box27031_15_gram224
private theorem box27031_15_gram212_checked : box27031_15_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram211_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram212_run box27031_15_gram212_left_eq box27031_15_gram212_right_eq box27031_15_gram213_checked box27031_15_gram224_checked

private def box27031_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram211_right.bind (run row27031Orientation.signs 3 0x427373407320))).map Grid.toRows)
private def box27031_15_gram239_run0 : Option (Grid 12) := box27031_15_gram239_run0Rows.map Grid.ofRows
private theorem box27031_15_gram239_run0_eq : (box27031_15_gram211_right.bind (run row27031Orientation.signs 3 0x427373407320)) = box27031_15_gram239_run0 := by decide +kernel

private theorem box27031_15_gram239_run : box27031_15_gram211_right.bind (run row27031Orientation.signs 3 0x427373407320) = box27031_15_gram239_run0 :=
  box27031_15_gram239_run0_eq

private def box27031_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram239_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram239_left : Option (Grid 12) := box27031_15_gram239_leftRows.map Grid.ofRows
private theorem box27031_15_gram239_left_eq : splitChild? row27031Orientation.signs box27031_15_gram239_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram239_left := by decide +kernel

private def box27031_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram239_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram239_right : Option (Grid 12) := box27031_15_gram239_rightRows.map Grid.ofRows
private theorem box27031_15_gram239_right_eq : splitChild? row27031Orientation.signs box27031_15_gram239_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram239_right := by decide +kernel

private def box27031_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram239_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_15_gram240_run0 : Option (Grid 12) := box27031_15_gram240_run0Rows.map Grid.ofRows
private theorem box27031_15_gram240_run0_eq : (box27031_15_gram239_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_15_gram240_run0 := by decide +kernel

private theorem box27031_15_gram240_run : box27031_15_gram239_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_15_gram240_run0 :=
  box27031_15_gram240_run0_eq

def box27031_15_gram240 : Tree 12 := .close 1 0x7043
private theorem box27031_15_gram240_checked : box27031_15_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram239_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram240_run (by decide +kernel)

private theorem box27031_15_gram241_run : box27031_15_gram239_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram239_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram239_right

private def box27031_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram239_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram241_left : Option (Grid 12) := box27031_15_gram241_leftRows.map Grid.ofRows
private theorem box27031_15_gram241_left_eq : splitChild? row27031Orientation.signs box27031_15_gram239_right 0 0 0 10 (-93823002524368) false = box27031_15_gram241_left := by decide +kernel

private def box27031_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram239_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram241_right : Option (Grid 12) := box27031_15_gram241_rightRows.map Grid.ofRows
private theorem box27031_15_gram241_right_eq : splitChild? row27031Orientation.signs box27031_15_gram239_right 0 0 0 10 (-93823002524368) true = box27031_15_gram241_right := by decide +kernel

private def box27031_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram241_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_15_gram242_run0 : Option (Grid 12) := box27031_15_gram242_run0Rows.map Grid.ofRows
private theorem box27031_15_gram242_run0_eq : (box27031_15_gram241_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_15_gram242_run0 := by decide +kernel

private theorem box27031_15_gram242_run : box27031_15_gram241_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_15_gram242_run0 :=
  box27031_15_gram242_run0_eq

private def box27031_15_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram242_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram242_left : Option (Grid 12) := box27031_15_gram242_leftRows.map Grid.ofRows
private theorem box27031_15_gram242_left_eq : splitChild? row27031Orientation.signs box27031_15_gram242_run0 0 0 0 7 (187221046937459) false = box27031_15_gram242_left := by decide +kernel

private def box27031_15_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram242_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram242_right : Option (Grid 12) := box27031_15_gram242_rightRows.map Grid.ofRows
private theorem box27031_15_gram242_right_eq : splitChild? row27031Orientation.signs box27031_15_gram242_run0 0 0 0 7 (187221046937459) true = box27031_15_gram242_right := by decide +kernel

private def box27031_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram242_left.bind (run row27031Orientation.signs 6 0x4231213032a0a130a320a270))).map Grid.toRows)
private def box27031_15_gram243_run0 : Option (Grid 12) := box27031_15_gram243_run0Rows.map Grid.ofRows
private theorem box27031_15_gram243_run0_eq : (box27031_15_gram242_left.bind (run row27031Orientation.signs 6 0x4231213032a0a130a320a270)) = box27031_15_gram243_run0 := by decide +kernel

private theorem box27031_15_gram243_run : box27031_15_gram242_left.bind (run row27031Orientation.signs 6 0x4231213032a0a130a320a270) = box27031_15_gram243_run0 :=
  box27031_15_gram243_run0_eq

private def box27031_15_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram243_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram243_left : Option (Grid 12) := box27031_15_gram243_leftRows.map Grid.ofRows
private theorem box27031_15_gram243_left_eq : splitChild? row27031Orientation.signs box27031_15_gram243_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram243_left := by decide +kernel

private def box27031_15_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram243_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram243_right : Option (Grid 12) := box27031_15_gram243_rightRows.map Grid.ofRows
private theorem box27031_15_gram243_right_eq : splitChild? row27031Orientation.signs box27031_15_gram243_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram243_right := by decide +kernel

private def box27031_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram243_left.bind (run row27031Orientation.signs 12 0x42104297214392a132404297917492a1a971719491747140))).map Grid.toRows)
private def box27031_15_gram244_run0 : Option (Grid 12) := box27031_15_gram244_run0Rows.map Grid.ofRows
private theorem box27031_15_gram244_run0_eq : (box27031_15_gram243_left.bind (run row27031Orientation.signs 12 0x42104297214392a132404297917492a1a971719491747140)) = box27031_15_gram244_run0 := by decide +kernel

private theorem box27031_15_gram244_run : box27031_15_gram243_left.bind (run row27031Orientation.signs 12 0x42104297214392a132404297917492a1a971719491747140) = box27031_15_gram244_run0 :=
  box27031_15_gram244_run0_eq

def box27031_15_gram244 : Tree 12 := .close 12 0x42104297214392a132404297917492a1a971719491747140
private theorem box27031_15_gram244_checked : box27031_15_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram243_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram244_run (by decide +kernel)

private def box27031_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram243_right.bind (run row27031Orientation.signs 7 0x72407420429792a1a97191747140))).map Grid.toRows)
private def box27031_15_gram245_run0 : Option (Grid 12) := box27031_15_gram245_run0Rows.map Grid.ofRows
private theorem box27031_15_gram245_run0_eq : (box27031_15_gram243_right.bind (run row27031Orientation.signs 7 0x72407420429792a1a97191747140)) = box27031_15_gram245_run0 := by decide +kernel

private theorem box27031_15_gram245_run : box27031_15_gram243_right.bind (run row27031Orientation.signs 7 0x72407420429792a1a97191747140) = box27031_15_gram245_run0 :=
  box27031_15_gram245_run0_eq

def box27031_15_gram245 : Tree 12 := .close 7 0x72407420429792a1a97191747140
private theorem box27031_15_gram245_checked : box27031_15_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram243_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram245_run (by decide +kernel)

def box27031_15_gram243 : Tree 12 := .split 6 0x4231213032a0a130a320a270 4 7 (-142265425513501) box27031_15_gram244 box27031_15_gram245
private theorem box27031_15_gram243_checked : box27031_15_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram242_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram243_run box27031_15_gram243_left_eq box27031_15_gram243_right_eq box27031_15_gram244_checked box27031_15_gram245_checked

private def box27031_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram242_right.bind (run row27031Orientation.signs 32 0x429792a4a97474324231324021402130a420421032104297214392313240429792314231213093749174217332a0a340a43074307130a320a470a27073407320))).map Grid.toRows)
private def box27031_15_gram246_run0 : Option (Grid 12) := box27031_15_gram246_run0Rows.map Grid.ofRows
private theorem box27031_15_gram246_run0_eq : (box27031_15_gram242_right.bind (run row27031Orientation.signs 32 0x429792a4a97474324231324021402130a420421032104297214392313240429792314231213093749174217332a0a340a43074307130a320a470a27073407320)) = box27031_15_gram246_run0 := by decide +kernel

private theorem box27031_15_gram246_run : box27031_15_gram242_right.bind (run row27031Orientation.signs 32 0x429792a4a97474324231324021402130a420421032104297214392313240429792314231213093749174217332a0a340a43074307130a320a470a27073407320) = box27031_15_gram246_run0 :=
  box27031_15_gram246_run0_eq

def box27031_15_gram246 : Tree 12 := .close 32 0x429792a4a97474324231324021402130a420421032104297214392313240429792314231213093749174217332a0a340a43074307130a320a470a27073407320
private theorem box27031_15_gram246_checked : box27031_15_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram242_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram246_run (by decide +kernel)

def box27031_15_gram242 : Tree 12 := .split 1 0xa310 0 7 (187221046937459) box27031_15_gram243 box27031_15_gram246
private theorem box27031_15_gram242_checked : box27031_15_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram241_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram242_run box27031_15_gram242_left_eq box27031_15_gram242_right_eq box27031_15_gram243_checked box27031_15_gram246_checked

private def box27031_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram241_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_15_gram247_run0 : Option (Grid 12) := box27031_15_gram247_run0Rows.map Grid.ofRows
private theorem box27031_15_gram247_run0_eq : (box27031_15_gram241_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_15_gram247_run0 := by decide +kernel

private theorem box27031_15_gram247_run : box27031_15_gram241_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_15_gram247_run0 :=
  box27031_15_gram247_run0_eq

private def box27031_15_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram247_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram247_left : Option (Grid 12) := box27031_15_gram247_leftRows.map Grid.ofRows
private theorem box27031_15_gram247_left_eq : splitChild? row27031Orientation.signs box27031_15_gram247_run0 0 0 0 7 (187221046937459) false = box27031_15_gram247_left := by decide +kernel

private def box27031_15_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram247_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram247_right : Option (Grid 12) := box27031_15_gram247_rightRows.map Grid.ofRows
private theorem box27031_15_gram247_right_eq : splitChild? row27031Orientation.signs box27031_15_gram247_run0 0 0 0 7 (187221046937459) true = box27031_15_gram247_right := by decide +kernel

private def box27031_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram247_left.bind (run row27031Orientation.signs 5 0x4231213032a0a340a270))).map Grid.toRows)
private def box27031_15_gram248_run0 : Option (Grid 12) := box27031_15_gram248_run0Rows.map Grid.ofRows
private theorem box27031_15_gram248_run0_eq : (box27031_15_gram247_left.bind (run row27031Orientation.signs 5 0x4231213032a0a340a270)) = box27031_15_gram248_run0 := by decide +kernel

private theorem box27031_15_gram248_run : box27031_15_gram247_left.bind (run row27031Orientation.signs 5 0x4231213032a0a340a270) = box27031_15_gram248_run0 :=
  box27031_15_gram248_run0_eq

private def box27031_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram248_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram248_left : Option (Grid 12) := box27031_15_gram248_leftRows.map Grid.ofRows
private theorem box27031_15_gram248_left_eq : splitChild? row27031Orientation.signs box27031_15_gram248_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram248_left := by decide +kernel

private def box27031_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram248_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram248_right : Option (Grid 12) := box27031_15_gram248_rightRows.map Grid.ofRows
private theorem box27031_15_gram248_right_eq : splitChild? row27031Orientation.signs box27031_15_gram248_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram248_right := by decide +kernel

private def box27031_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram248_left.bind (run row27031Orientation.signs 12 0x42104297219792312130917432a0a34071949374a4707140))).map Grid.toRows)
private def box27031_15_gram249_run0 : Option (Grid 12) := box27031_15_gram249_run0Rows.map Grid.ofRows
private theorem box27031_15_gram249_run0_eq : (box27031_15_gram248_left.bind (run row27031Orientation.signs 12 0x42104297219792312130917432a0a34071949374a4707140)) = box27031_15_gram249_run0 := by decide +kernel

private theorem box27031_15_gram249_run : box27031_15_gram248_left.bind (run row27031Orientation.signs 12 0x42104297219792312130917432a0a34071949374a4707140) = box27031_15_gram249_run0 :=
  box27031_15_gram249_run0_eq

def box27031_15_gram249 : Tree 12 := .close 12 0x42104297219792312130917432a0a34071949374a4707140
private theorem box27031_15_gram249_checked : box27031_15_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram248_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram249_run (by decide +kernel)

private def box27031_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram248_right.bind (run row27031Orientation.signs 13 0x421042972143923132a0a340a420429792a1a971934191747140))).map Grid.toRows)
private def box27031_15_gram250_run0 : Option (Grid 12) := box27031_15_gram250_run0Rows.map Grid.ofRows
private theorem box27031_15_gram250_run0_eq : (box27031_15_gram248_right.bind (run row27031Orientation.signs 13 0x421042972143923132a0a340a420429792a1a971934191747140)) = box27031_15_gram250_run0 := by decide +kernel

private theorem box27031_15_gram250_run : box27031_15_gram248_right.bind (run row27031Orientation.signs 13 0x421042972143923132a0a340a420429792a1a971934191747140) = box27031_15_gram250_run0 :=
  box27031_15_gram250_run0_eq

def box27031_15_gram250 : Tree 12 := .close 13 0x421042972143923132a0a340a420429792a1a971934191747140
private theorem box27031_15_gram250_checked : box27031_15_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram248_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram250_run (by decide +kernel)

def box27031_15_gram248 : Tree 12 := .split 5 0x4231213032a0a340a270 4 7 (-142265425513501) box27031_15_gram249 box27031_15_gram250
private theorem box27031_15_gram248_checked : box27031_15_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram248_run box27031_15_gram248_left_eq box27031_15_gram248_right_eq box27031_15_gram249_checked box27031_15_gram250_checked

private def box27031_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram247_right.bind (run row27031Orientation.signs 26 0x2140429721439231423132a0a3402130a42042979174923132a0a3407430213093749174217370a2a470a2703270734071307320))).map Grid.toRows)
private def box27031_15_gram251_run0 : Option (Grid 12) := box27031_15_gram251_run0Rows.map Grid.ofRows
private theorem box27031_15_gram251_run0_eq : (box27031_15_gram247_right.bind (run row27031Orientation.signs 26 0x2140429721439231423132a0a3402130a42042979174923132a0a3407430213093749174217370a2a470a2703270734071307320)) = box27031_15_gram251_run0 := by decide +kernel

private theorem box27031_15_gram251_run : box27031_15_gram247_right.bind (run row27031Orientation.signs 26 0x2140429721439231423132a0a3402130a42042979174923132a0a3407430213093749174217370a2a470a2703270734071307320) = box27031_15_gram251_run0 :=
  box27031_15_gram251_run0_eq

def box27031_15_gram251 : Tree 12 := .close 26 0x2140429721439231423132a0a3402130a42042979174923132a0a3407430213093749174217370a2a470a2703270734071307320
private theorem box27031_15_gram251_checked : box27031_15_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram247_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram251_run (by decide +kernel)

def box27031_15_gram247 : Tree 12 := .split 1 0xa130 0 7 (187221046937459) box27031_15_gram248 box27031_15_gram251
private theorem box27031_15_gram247_checked : box27031_15_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram241_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram247_run box27031_15_gram247_left_eq box27031_15_gram247_right_eq box27031_15_gram248_checked box27031_15_gram251_checked

def box27031_15_gram241 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram242 box27031_15_gram247
private theorem box27031_15_gram241_checked : box27031_15_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram239_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram241_run box27031_15_gram241_left_eq box27031_15_gram241_right_eq box27031_15_gram242_checked box27031_15_gram247_checked

def box27031_15_gram239 : Tree 12 := .split 3 0x427373407320 4 7 (-164743236225480) box27031_15_gram240 box27031_15_gram241
private theorem box27031_15_gram239_checked : box27031_15_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram211_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram239_run box27031_15_gram239_left_eq box27031_15_gram239_right_eq box27031_15_gram240_checked box27031_15_gram241_checked

def box27031_15_gram211 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box27031_15_gram212 box27031_15_gram239
private theorem box27031_15_gram211_checked : box27031_15_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram210_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram211_run box27031_15_gram211_left_eq box27031_15_gram211_right_eq box27031_15_gram212_checked box27031_15_gram239_checked

private theorem box27031_15_gram252_run : box27031_15_gram210_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram210_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram210_right

private def box27031_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram210_right 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27031_15_gram252_left : Option (Grid 12) := box27031_15_gram252_leftRows.map Grid.ofRows
private theorem box27031_15_gram252_left_eq : splitChild? row27031Orientation.signs box27031_15_gram210_right 0 0 0 7 (164743236225479) false = box27031_15_gram252_left := by decide +kernel

private def box27031_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram210_right 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27031_15_gram252_right : Option (Grid 12) := box27031_15_gram252_rightRows.map Grid.ofRows
private theorem box27031_15_gram252_right_eq : splitChild? row27031Orientation.signs box27031_15_gram210_right 0 0 0 7 (164743236225479) true = box27031_15_gram252_right := by decide +kernel

private def box27031_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram252_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_15_gram253_run0 : Option (Grid 12) := box27031_15_gram253_run0Rows.map Grid.ofRows
private theorem box27031_15_gram253_run0_eq : (box27031_15_gram252_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_15_gram253_run0 := by decide +kernel

private theorem box27031_15_gram253_run : box27031_15_gram252_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_15_gram253_run0 :=
  box27031_15_gram253_run0_eq

private def box27031_15_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram253_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram253_left : Option (Grid 12) := box27031_15_gram253_leftRows.map Grid.ofRows
private theorem box27031_15_gram253_left_eq : splitChild? row27031Orientation.signs box27031_15_gram253_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram253_left := by decide +kernel

private def box27031_15_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram253_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram253_right : Option (Grid 12) := box27031_15_gram253_rightRows.map Grid.ofRows
private theorem box27031_15_gram253_right_eq : splitChild? row27031Orientation.signs box27031_15_gram253_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram253_right := by decide +kernel

private def box27031_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram253_left.bind (run row27031Orientation.signs 5 0x9174a497719442707140))).map Grid.toRows)
private def box27031_15_gram254_run0 : Option (Grid 12) := box27031_15_gram254_run0Rows.map Grid.ofRows
private theorem box27031_15_gram254_run0_eq : (box27031_15_gram253_left.bind (run row27031Orientation.signs 5 0x9174a497719442707140)) = box27031_15_gram254_run0 := by decide +kernel

private theorem box27031_15_gram254_run : box27031_15_gram253_left.bind (run row27031Orientation.signs 5 0x9174a497719442707140) = box27031_15_gram254_run0 :=
  box27031_15_gram254_run0_eq

private def box27031_15_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram254_run0 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram254_left : Option (Grid 12) := box27031_15_gram254_leftRows.map Grid.ofRows
private theorem box27031_15_gram254_left_eq : splitChild? row27031Orientation.signs box27031_15_gram254_run0 0 0 0 10 (-47472660474340) false = box27031_15_gram254_left := by decide +kernel

private def box27031_15_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram254_run0 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram254_right : Option (Grid 12) := box27031_15_gram254_rightRows.map Grid.ofRows
private theorem box27031_15_gram254_right_eq : splitChild? row27031Orientation.signs box27031_15_gram254_run0 0 0 0 10 (-47472660474340) true = box27031_15_gram254_right := by decide +kernel

private def box27031_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram254_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_15_gram255_run0 : Option (Grid 12) := box27031_15_gram255_run0Rows.map Grid.ofRows
private theorem box27031_15_gram255_run0_eq : (box27031_15_gram254_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_15_gram255_run0 := by decide +kernel

private theorem box27031_15_gram255_run : box27031_15_gram254_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_15_gram255_run0 :=
  box27031_15_gram255_run0_eq

private def box27031_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram255_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram255_left : Option (Grid 12) := box27031_15_gram255_leftRows.map Grid.ofRows
private theorem box27031_15_gram255_left_eq : splitChild? row27031Orientation.signs box27031_15_gram255_run0 0 0 0 7 (142265425513499) false = box27031_15_gram255_left := by decide +kernel

private def box27031_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram255_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram255_right : Option (Grid 12) := box27031_15_gram255_rightRows.map Grid.ofRows
private theorem box27031_15_gram255_right_eq : splitChild? row27031Orientation.signs box27031_15_gram255_run0 0 0 0 7 (142265425513499) true = box27031_15_gram255_right := by decide +kernel

private def box27031_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram255_left.bind (run row27031Orientation.signs 7 0x90a7a9712130907242a032a0a270))).map Grid.toRows)
private def box27031_15_gram256_run0 : Option (Grid 12) := box27031_15_gram256_run0Rows.map Grid.ofRows
private theorem box27031_15_gram256_run0_eq : (box27031_15_gram255_left.bind (run row27031Orientation.signs 7 0x90a7a9712130907242a032a0a270)) = box27031_15_gram256_run0 := by decide +kernel

private theorem box27031_15_gram256_run : box27031_15_gram255_left.bind (run row27031Orientation.signs 7 0x90a7a9712130907242a032a0a270) = box27031_15_gram256_run0 :=
  box27031_15_gram256_run0_eq

private def box27031_15_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram256_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram256_left : Option (Grid 12) := box27031_15_gram256_leftRows.map Grid.ofRows
private theorem box27031_15_gram256_left_eq : splitChild? row27031Orientation.signs box27031_15_gram256_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram256_left := by decide +kernel

private def box27031_15_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram256_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram256_right : Option (Grid 12) := box27031_15_gram256_rightRows.map Grid.ofRows
private theorem box27031_15_gram256_right_eq : splitChild? row27031Orientation.signs box27031_15_gram256_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram256_right := by decide +kernel

private def box27031_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram256_left.bind (run row27031Orientation.signs 9 0x3194937292a032a0a34090a4a974a4707340))).map Grid.toRows)
private def box27031_15_gram257_run0 : Option (Grid 12) := box27031_15_gram257_run0Rows.map Grid.ofRows
private theorem box27031_15_gram257_run0_eq : (box27031_15_gram256_left.bind (run row27031Orientation.signs 9 0x3194937292a032a0a34090a4a974a4707340)) = box27031_15_gram257_run0 := by decide +kernel

private theorem box27031_15_gram257_run : box27031_15_gram256_left.bind (run row27031Orientation.signs 9 0x3194937292a032a0a34090a4a974a4707340) = box27031_15_gram257_run0 :=
  box27031_15_gram257_run0_eq

def box27031_15_gram257 : Tree 12 := .close 9 0x3194937292a032a0a34090a4a974a4707340
private theorem box27031_15_gram257_checked : box27031_15_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram256_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram257_run (by decide +kernel)

private def box27031_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram256_right.bind (run row27031Orientation.signs 11 0x21404297219792a492a1a971917442a0a47042707140))).map Grid.toRows)
private def box27031_15_gram258_run0 : Option (Grid 12) := box27031_15_gram258_run0Rows.map Grid.ofRows
private theorem box27031_15_gram258_run0_eq : (box27031_15_gram256_right.bind (run row27031Orientation.signs 11 0x21404297219792a492a1a971917442a0a47042707140)) = box27031_15_gram258_run0 := by decide +kernel

private theorem box27031_15_gram258_run : box27031_15_gram256_right.bind (run row27031Orientation.signs 11 0x21404297219792a492a1a971917442a0a47042707140) = box27031_15_gram258_run0 :=
  box27031_15_gram258_run0_eq

def box27031_15_gram258 : Tree 12 := .close 11 0x21404297219792a492a1a971917442a0a47042707140
private theorem box27031_15_gram258_checked : box27031_15_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram256_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram258_run (by decide +kernel)

def box27031_15_gram256 : Tree 12 := .split 7 0x90a7a9712130907242a032a0a270 4 7 (-187221046937460) box27031_15_gram257 box27031_15_gram258
private theorem box27031_15_gram256_checked : box27031_15_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram255_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram256_run box27031_15_gram256_left_eq box27031_15_gram256_right_eq box27031_15_gram257_checked box27031_15_gram258_checked

private def box27031_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram255_right.bind (run row27031Orientation.signs 28 0x90439072934192a0a94093409140904393729072934192a090a491749072a97132a0a340713092a79174a9719071a470a270734071407320))).map Grid.toRows)
private def box27031_15_gram259_run0 : Option (Grid 12) := box27031_15_gram259_run0Rows.map Grid.ofRows
private theorem box27031_15_gram259_run0_eq : (box27031_15_gram255_right.bind (run row27031Orientation.signs 28 0x90439072934192a0a94093409140904393729072934192a090a491749072a97132a0a340713092a79174a9719071a470a270734071407320)) = box27031_15_gram259_run0 := by decide +kernel

private theorem box27031_15_gram259_run : box27031_15_gram255_right.bind (run row27031Orientation.signs 28 0x90439072934192a0a94093409140904393729072934192a090a491749072a97132a0a340713092a79174a9719071a470a270734071407320) = box27031_15_gram259_run0 :=
  box27031_15_gram259_run0_eq

def box27031_15_gram259 : Tree 12 := .close 28 0x90439072934192a0a94093409140904393729072934192a090a491749072a97132a0a340713092a79174a9719071a470a270734071407320
private theorem box27031_15_gram259_checked : box27031_15_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram255_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram259_run (by decide +kernel)

def box27031_15_gram255 : Tree 12 := .split 3 0xa130a340a430 0 7 (142265425513499) box27031_15_gram256 box27031_15_gram259
private theorem box27031_15_gram255_checked : box27031_15_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram254_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram255_run box27031_15_gram255_left_eq box27031_15_gram255_right_eq box27031_15_gram256_checked box27031_15_gram259_checked

private def box27031_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram254_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram260_run0 : Option (Grid 12) := box27031_15_gram260_run0Rows.map Grid.ofRows
private theorem box27031_15_gram260_run0_eq : (box27031_15_gram254_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram260_run0 := by decide +kernel

private theorem box27031_15_gram260_run : box27031_15_gram254_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram260_run0 :=
  box27031_15_gram260_run0_eq

private def box27031_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram260_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram260_left : Option (Grid 12) := box27031_15_gram260_leftRows.map Grid.ofRows
private theorem box27031_15_gram260_left_eq : splitChild? row27031Orientation.signs box27031_15_gram260_run0 0 0 0 7 (142265425513499) false = box27031_15_gram260_left := by decide +kernel

private def box27031_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram260_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram260_right : Option (Grid 12) := box27031_15_gram260_rightRows.map Grid.ofRows
private theorem box27031_15_gram260_right_eq : splitChild? row27031Orientation.signs box27031_15_gram260_run0 0 0 0 7 (142265425513499) true = box27031_15_gram260_right := by decide +kernel

private def box27031_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram260_left.bind (run row27031Orientation.signs 4 0x32a0a340a470a270))).map Grid.toRows)
private def box27031_15_gram261_run0 : Option (Grid 12) := box27031_15_gram261_run0Rows.map Grid.ofRows
private theorem box27031_15_gram261_run0_eq : (box27031_15_gram260_left.bind (run row27031Orientation.signs 4 0x32a0a340a470a270)) = box27031_15_gram261_run0 := by decide +kernel

private theorem box27031_15_gram261_run : box27031_15_gram260_left.bind (run row27031Orientation.signs 4 0x32a0a340a470a270) = box27031_15_gram261_run0 :=
  box27031_15_gram261_run0_eq

private def box27031_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram261_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram261_left : Option (Grid 12) := box27031_15_gram261_leftRows.map Grid.ofRows
private theorem box27031_15_gram261_left_eq : splitChild? row27031Orientation.signs box27031_15_gram261_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram261_left := by decide +kernel

private def box27031_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram261_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram261_right : Option (Grid 12) := box27031_15_gram261_rightRows.map Grid.ofRows
private theorem box27031_15_gram261_right_eq : splitChild? row27031Orientation.signs box27031_15_gram261_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram261_right := by decide +kernel

private def box27031_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram261_left.bind (run row27031Orientation.signs 12 0x7321324021404297219792a47194a974917442a0a4707140))).map Grid.toRows)
private def box27031_15_gram262_run0 : Option (Grid 12) := box27031_15_gram262_run0Rows.map Grid.ofRows
private theorem box27031_15_gram262_run0_eq : (box27031_15_gram261_left.bind (run row27031Orientation.signs 12 0x7321324021404297219792a47194a974917442a0a4707140)) = box27031_15_gram262_run0 := by decide +kernel

private theorem box27031_15_gram262_run : box27031_15_gram261_left.bind (run row27031Orientation.signs 12 0x7321324021404297219792a47194a974917442a0a4707140) = box27031_15_gram262_run0 :=
  box27031_15_gram262_run0_eq

def box27031_15_gram262 : Tree 12 := .close 12 0x7321324021404297219792a47194a974917442a0a4707140
private theorem box27031_15_gram262_checked : box27031_15_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram261_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram262_run (by decide +kernel)

private def box27031_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram261_right.bind (run row27031Orientation.signs 14 0x70949074904393729072934192a092a790a4a9749174907173407140))).map Grid.toRows)
private def box27031_15_gram263_run0 : Option (Grid 12) := box27031_15_gram263_run0Rows.map Grid.ofRows
private theorem box27031_15_gram263_run0_eq : (box27031_15_gram261_right.bind (run row27031Orientation.signs 14 0x70949074904393729072934192a092a790a4a9749174907173407140)) = box27031_15_gram263_run0 := by decide +kernel

private theorem box27031_15_gram263_run : box27031_15_gram261_right.bind (run row27031Orientation.signs 14 0x70949074904393729072934192a092a790a4a9749174907173407140) = box27031_15_gram263_run0 :=
  box27031_15_gram263_run0_eq

def box27031_15_gram263 : Tree 12 := .close 14 0x70949074904393729072934192a092a790a4a9749174907173407140
private theorem box27031_15_gram263_checked : box27031_15_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram261_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram263_run (by decide +kernel)

def box27031_15_gram261 : Tree 12 := .split 4 0x32a0a340a470a270 4 7 (-187221046937460) box27031_15_gram262 box27031_15_gram263
private theorem box27031_15_gram261_checked : box27031_15_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram260_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram261_run box27031_15_gram261_left_eq box27031_15_gram261_right_eq box27031_15_gram262_checked box27031_15_gram263_checked

private def box27031_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram260_right.bind (run row27031Orientation.signs 9 0xa940907292a092a790a4a9749071a470a270))).map Grid.toRows)
private def box27031_15_gram264_run0 : Option (Grid 12) := box27031_15_gram264_run0Rows.map Grid.ofRows
private theorem box27031_15_gram264_run0_eq : (box27031_15_gram260_right.bind (run row27031Orientation.signs 9 0xa940907292a092a790a4a9749071a470a270)) = box27031_15_gram264_run0 := by decide +kernel

private theorem box27031_15_gram264_run : box27031_15_gram260_right.bind (run row27031Orientation.signs 9 0xa940907292a092a790a4a9749071a470a270) = box27031_15_gram264_run0 :=
  box27031_15_gram264_run0_eq

def box27031_15_gram264 : Tree 12 := .close 9 0xa940907292a092a790a4a9749071a470a270
private theorem box27031_15_gram264_checked : box27031_15_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram260_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram264_run (by decide +kernel)

def box27031_15_gram260 : Tree 12 := .split 1 0xa430 0 7 (142265425513499) box27031_15_gram261 box27031_15_gram264
private theorem box27031_15_gram260_checked : box27031_15_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram254_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram260_run box27031_15_gram260_left_eq box27031_15_gram260_right_eq box27031_15_gram261_checked box27031_15_gram264_checked

def box27031_15_gram254 : Tree 12 := .split 5 0x9174a497719442707140 0 10 (-47472660474340) box27031_15_gram255 box27031_15_gram260
private theorem box27031_15_gram254_checked : box27031_15_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram253_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram254_run box27031_15_gram254_left_eq box27031_15_gram254_right_eq box27031_15_gram255_checked box27031_15_gram260_checked

private theorem box27031_15_gram265_run : box27031_15_gram253_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram253_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram253_right

private def box27031_15_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram253_right 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram265_left : Option (Grid 12) := box27031_15_gram265_leftRows.map Grid.ofRows
private theorem box27031_15_gram265_left_eq : splitChild? row27031Orientation.signs box27031_15_gram253_right 0 0 0 10 (-47472660474340) false = box27031_15_gram265_left := by decide +kernel

private def box27031_15_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram253_right 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram265_right : Option (Grid 12) := box27031_15_gram265_rightRows.map Grid.ofRows
private theorem box27031_15_gram265_right_eq : splitChild? row27031Orientation.signs box27031_15_gram253_right 0 0 0 10 (-47472660474340) true = box27031_15_gram265_right := by decide +kernel

private def box27031_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram265_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram266_run0 : Option (Grid 12) := box27031_15_gram266_run0Rows.map Grid.ofRows
private theorem box27031_15_gram266_run0_eq : (box27031_15_gram265_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram266_run0 := by decide +kernel

private theorem box27031_15_gram266_run : box27031_15_gram265_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram266_run0 :=
  box27031_15_gram266_run0_eq

private def box27031_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram266_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram266_left : Option (Grid 12) := box27031_15_gram266_leftRows.map Grid.ofRows
private theorem box27031_15_gram266_left_eq : splitChild? row27031Orientation.signs box27031_15_gram266_run0 0 0 0 7 (142265425513499) false = box27031_15_gram266_left := by decide +kernel

private def box27031_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram266_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram266_right : Option (Grid 12) := box27031_15_gram266_rightRows.map Grid.ofRows
private theorem box27031_15_gram266_right_eq : splitChild? row27031Orientation.signs box27031_15_gram266_run0 0 0 0 7 (142265425513499) true = box27031_15_gram266_right := by decide +kernel

private def box27031_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram266_left.bind (run row27031Orientation.signs 3 0x9174a2707140))).map Grid.toRows)
private def box27031_15_gram267_run0 : Option (Grid 12) := box27031_15_gram267_run0Rows.map Grid.ofRows
private theorem box27031_15_gram267_run0_eq : (box27031_15_gram266_left.bind (run row27031Orientation.signs 3 0x9174a2707140)) = box27031_15_gram267_run0 := by decide +kernel

private theorem box27031_15_gram267_run : box27031_15_gram266_left.bind (run row27031Orientation.signs 3 0x9174a2707140) = box27031_15_gram267_run0 :=
  box27031_15_gram267_run0_eq

private def box27031_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram267_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram267_left : Option (Grid 12) := box27031_15_gram267_leftRows.map Grid.ofRows
private theorem box27031_15_gram267_left_eq : splitChild? row27031Orientation.signs box27031_15_gram267_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram267_left := by decide +kernel

private def box27031_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram267_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram267_right : Option (Grid 12) := box27031_15_gram267_rightRows.map Grid.ofRows
private theorem box27031_15_gram267_right_eq : splitChild? row27031Orientation.signs box27031_15_gram267_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram267_right := by decide +kernel

private def box27031_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram267_left.bind (run row27031Orientation.signs 6 0x7420429742a092a7a974a470))).map Grid.toRows)
private def box27031_15_gram268_run0 : Option (Grid 12) := box27031_15_gram268_run0Rows.map Grid.ofRows
private theorem box27031_15_gram268_run0_eq : (box27031_15_gram267_left.bind (run row27031Orientation.signs 6 0x7420429742a092a7a974a470)) = box27031_15_gram268_run0 := by decide +kernel

private theorem box27031_15_gram268_run : box27031_15_gram267_left.bind (run row27031Orientation.signs 6 0x7420429742a092a7a974a470) = box27031_15_gram268_run0 :=
  box27031_15_gram268_run0_eq

def box27031_15_gram268 : Tree 12 := .close 6 0x7420429742a092a7a974a470
private theorem box27031_15_gram268_checked : box27031_15_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram267_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram268_run (by decide +kernel)

private def box27031_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram267_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140))).map Grid.toRows)
private def box27031_15_gram269_run0 : Option (Grid 12) := box27031_15_gram269_run0Rows.map Grid.ofRows
private theorem box27031_15_gram269_run0_eq : (box27031_15_gram267_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140)) = box27031_15_gram269_run0 := by decide +kernel

private theorem box27031_15_gram269_run : box27031_15_gram267_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140) = box27031_15_gram269_run0 :=
  box27031_15_gram269_run0_eq

def box27031_15_gram269 : Tree 12 := .close 7 0x907292a090a4a9749071a4707140
private theorem box27031_15_gram269_checked : box27031_15_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram267_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram269_run (by decide +kernel)

def box27031_15_gram267 : Tree 12 := .split 3 0x9174a2707140 4 7 (-142265425513501) box27031_15_gram268 box27031_15_gram269
private theorem box27031_15_gram267_checked : box27031_15_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram266_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram267_run box27031_15_gram267_left_eq box27031_15_gram267_right_eq box27031_15_gram268_checked box27031_15_gram269_checked

private def box27031_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram266_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram270_run0 : Option (Grid 12) := box27031_15_gram270_run0Rows.map Grid.ofRows
private theorem box27031_15_gram270_run0_eq : (box27031_15_gram266_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram270_run0 := by decide +kernel

private theorem box27031_15_gram270_run : box27031_15_gram266_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram270_run0 :=
  box27031_15_gram270_run0_eq

private def box27031_15_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram270_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram270_left : Option (Grid 12) := box27031_15_gram270_leftRows.map Grid.ofRows
private theorem box27031_15_gram270_left_eq : splitChild? row27031Orientation.signs box27031_15_gram270_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram270_left := by decide +kernel

private def box27031_15_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram270_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram270_right : Option (Grid 12) := box27031_15_gram270_rightRows.map Grid.ofRows
private theorem box27031_15_gram270_right_eq : splitChild? row27031Orientation.signs box27031_15_gram270_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram270_right := by decide +kernel

private def box27031_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram270_left.bind (run row27031Orientation.signs 8 0x429792a4a420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_15_gram271_run0 : Option (Grid 12) := box27031_15_gram271_run0Rows.map Grid.ofRows
private theorem box27031_15_gram271_run0_eq : (box27031_15_gram270_left.bind (run row27031Orientation.signs 8 0x429792a4a420429792a7a97442a0a470)) = box27031_15_gram271_run0 := by decide +kernel

private theorem box27031_15_gram271_run : box27031_15_gram270_left.bind (run row27031Orientation.signs 8 0x429792a4a420429792a7a97442a0a470) = box27031_15_gram271_run0 :=
  box27031_15_gram271_run0_eq

def box27031_15_gram271 : Tree 12 := .close 8 0x429792a4a420429792a7a97442a0a470
private theorem box27031_15_gram271_checked : box27031_15_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram270_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram271_run (by decide +kernel)

private def box27031_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram270_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140))).map Grid.toRows)
private def box27031_15_gram272_run0 : Option (Grid 12) := box27031_15_gram272_run0Rows.map Grid.ofRows
private theorem box27031_15_gram272_run0_eq : (box27031_15_gram270_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140)) = box27031_15_gram272_run0 := by decide +kernel

private theorem box27031_15_gram272_run : box27031_15_gram270_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140) = box27031_15_gram272_run0 :=
  box27031_15_gram272_run0_eq

def box27031_15_gram272 : Tree 12 := .close 10 0xa094907292a1a971a1402140917442a0a4707140
private theorem box27031_15_gram272_checked : box27031_15_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram270_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram272_run (by decide +kernel)

def box27031_15_gram270 : Tree 12 := .split 1 0xa270 4 7 (-142265425513501) box27031_15_gram271 box27031_15_gram272
private theorem box27031_15_gram270_checked : box27031_15_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram266_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram270_run box27031_15_gram270_left_eq box27031_15_gram270_right_eq box27031_15_gram271_checked box27031_15_gram272_checked

def box27031_15_gram266 : Tree 12 := .split 1 0xa430 0 7 (142265425513499) box27031_15_gram267 box27031_15_gram270
private theorem box27031_15_gram266_checked : box27031_15_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram265_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram266_run box27031_15_gram266_left_eq box27031_15_gram266_right_eq box27031_15_gram267_checked box27031_15_gram270_checked

private def box27031_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram265_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram273_run0 : Option (Grid 12) := box27031_15_gram273_run0Rows.map Grid.ofRows
private theorem box27031_15_gram273_run0_eq : (box27031_15_gram265_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram273_run0 := by decide +kernel

private theorem box27031_15_gram273_run : box27031_15_gram265_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram273_run0 :=
  box27031_15_gram273_run0_eq

private def box27031_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram273_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram273_left : Option (Grid 12) := box27031_15_gram273_leftRows.map Grid.ofRows
private theorem box27031_15_gram273_left_eq : splitChild? row27031Orientation.signs box27031_15_gram273_run0 0 0 0 7 (142265425513499) false = box27031_15_gram273_left := by decide +kernel

private def box27031_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram273_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram273_right : Option (Grid 12) := box27031_15_gram273_rightRows.map Grid.ofRows
private theorem box27031_15_gram273_right_eq : splitChild? row27031Orientation.signs box27031_15_gram273_run0 0 0 0 7 (142265425513499) true = box27031_15_gram273_right := by decide +kernel

private def box27031_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram273_left.bind (run row27031Orientation.signs 8 0x9174713073a0a340a470a27073407140))).map Grid.toRows)
private def box27031_15_gram274_run0 : Option (Grid 12) := box27031_15_gram274_run0Rows.map Grid.ofRows
private theorem box27031_15_gram274_run0_eq : (box27031_15_gram273_left.bind (run row27031Orientation.signs 8 0x9174713073a0a340a470a27073407140)) = box27031_15_gram274_run0 := by decide +kernel

private theorem box27031_15_gram274_run : box27031_15_gram273_left.bind (run row27031Orientation.signs 8 0x9174713073a0a340a470a27073407140) = box27031_15_gram274_run0 :=
  box27031_15_gram274_run0_eq

private def box27031_15_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram274_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram274_left : Option (Grid 12) := box27031_15_gram274_leftRows.map Grid.ofRows
private theorem box27031_15_gram274_left_eq : splitChild? row27031Orientation.signs box27031_15_gram274_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram274_left := by decide +kernel

private def box27031_15_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram274_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram274_right : Option (Grid 12) := box27031_15_gram274_rightRows.map Grid.ofRows
private theorem box27031_15_gram274_right_eq : splitChild? row27031Orientation.signs box27031_15_gram274_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram274_right := by decide +kernel

private def box27031_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram274_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_15_gram275_run0 : Option (Grid 12) := box27031_15_gram275_run0Rows.map Grid.ofRows
private theorem box27031_15_gram275_run0_eq : (box27031_15_gram274_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_15_gram275_run0 := by decide +kernel

private theorem box27031_15_gram275_run : box27031_15_gram274_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_15_gram275_run0 :=
  box27031_15_gram275_run0_eq

def box27031_15_gram275 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_15_gram275_checked : box27031_15_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram274_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram275_run (by decide +kernel)

private def box27031_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram274_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_15_gram276_run0 : Option (Grid 12) := box27031_15_gram276_run0Rows.map Grid.ofRows
private theorem box27031_15_gram276_run0_eq : (box27031_15_gram274_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_15_gram276_run0 := by decide +kernel

private theorem box27031_15_gram276_run : box27031_15_gram274_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_15_gram276_run0 :=
  box27031_15_gram276_run0_eq

def box27031_15_gram276 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_15_gram276_checked : box27031_15_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram274_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram276_run (by decide +kernel)

def box27031_15_gram274 : Tree 12 := .split 8 0x9174713073a0a340a470a27073407140 4 7 (-142265425513501) box27031_15_gram275 box27031_15_gram276
private theorem box27031_15_gram274_checked : box27031_15_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram273_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram274_run box27031_15_gram274_left_eq box27031_15_gram274_right_eq box27031_15_gram275_checked box27031_15_gram276_checked

private def box27031_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram273_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_15_gram277_run0 : Option (Grid 12) := box27031_15_gram277_run0Rows.map Grid.ofRows
private theorem box27031_15_gram277_run0_eq : (box27031_15_gram273_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_15_gram277_run0 := by decide +kernel

private theorem box27031_15_gram277_run : box27031_15_gram273_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_15_gram277_run0 :=
  box27031_15_gram277_run0_eq

private def box27031_15_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram277_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram277_left : Option (Grid 12) := box27031_15_gram277_leftRows.map Grid.ofRows
private theorem box27031_15_gram277_left_eq : splitChild? row27031Orientation.signs box27031_15_gram277_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram277_left := by decide +kernel

private def box27031_15_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram277_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram277_right : Option (Grid 12) := box27031_15_gram277_rightRows.map Grid.ofRows
private theorem box27031_15_gram277_right_eq : splitChild? row27031Orientation.signs box27031_15_gram277_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram277_right := by decide +kernel

private def box27031_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram277_left.bind (run row27031Orientation.signs 7 0x429792a092a790a4a97442a0a470))).map Grid.toRows)
private def box27031_15_gram278_run0 : Option (Grid 12) := box27031_15_gram278_run0Rows.map Grid.ofRows
private theorem box27031_15_gram278_run0_eq : (box27031_15_gram277_left.bind (run row27031Orientation.signs 7 0x429792a092a790a4a97442a0a470)) = box27031_15_gram278_run0 := by decide +kernel

private theorem box27031_15_gram278_run : box27031_15_gram277_left.bind (run row27031Orientation.signs 7 0x429792a092a790a4a97442a0a470) = box27031_15_gram278_run0 :=
  box27031_15_gram278_run0_eq

def box27031_15_gram278 : Tree 12 := .close 7 0x429792a092a790a4a97442a0a470
private theorem box27031_15_gram278_checked : box27031_15_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram277_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram278_run (by decide +kernel)

private def box27031_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram277_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470))).map Grid.toRows)
private def box27031_15_gram279_run0 : Option (Grid 12) := box27031_15_gram279_run0Rows.map Grid.ofRows
private theorem box27031_15_gram279_run0_eq : (box27031_15_gram277_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470)) = box27031_15_gram279_run0 := by decide +kernel

private theorem box27031_15_gram279_run : box27031_15_gram277_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470) = box27031_15_gram279_run0 :=
  box27031_15_gram279_run0_eq

def box27031_15_gram279 : Tree 12 := .close 5 0x429792a7a97442a0a470
private theorem box27031_15_gram279_checked : box27031_15_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram277_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram279_run (by decide +kernel)

def box27031_15_gram277 : Tree 12 := .split 2 0x90a7a270 4 7 (-142265425513501) box27031_15_gram278 box27031_15_gram279
private theorem box27031_15_gram277_checked : box27031_15_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram273_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram277_run box27031_15_gram277_left_eq box27031_15_gram277_right_eq box27031_15_gram278_checked box27031_15_gram279_checked

def box27031_15_gram273 : Tree 12 := .split 1 0xa430 0 7 (142265425513499) box27031_15_gram274 box27031_15_gram277
private theorem box27031_15_gram273_checked : box27031_15_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram265_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram273_run box27031_15_gram273_left_eq box27031_15_gram273_right_eq box27031_15_gram274_checked box27031_15_gram277_checked

def box27031_15_gram265 : Tree 12 := .split 0 0x0 0 10 (-47472660474340) box27031_15_gram266 box27031_15_gram273
private theorem box27031_15_gram265_checked : box27031_15_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram253_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram265_run box27031_15_gram265_left_eq box27031_15_gram265_right_eq box27031_15_gram266_checked box27031_15_gram273_checked

def box27031_15_gram253 : Tree 12 := .split 1 0x9072 4 7 (-164743236225480) box27031_15_gram254 box27031_15_gram265
private theorem box27031_15_gram253_checked : box27031_15_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram252_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram253_run box27031_15_gram253_left_eq box27031_15_gram253_right_eq box27031_15_gram254_checked box27031_15_gram265_checked

private def box27031_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram252_right.bind (run row27031Orientation.signs 4 0x4273327073407320))).map Grid.toRows)
private def box27031_15_gram280_run0 : Option (Grid 12) := box27031_15_gram280_run0Rows.map Grid.ofRows
private theorem box27031_15_gram280_run0_eq : (box27031_15_gram252_right.bind (run row27031Orientation.signs 4 0x4273327073407320)) = box27031_15_gram280_run0 := by decide +kernel

private theorem box27031_15_gram280_run : box27031_15_gram252_right.bind (run row27031Orientation.signs 4 0x4273327073407320) = box27031_15_gram280_run0 :=
  box27031_15_gram280_run0_eq

private def box27031_15_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram280_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram280_left : Option (Grid 12) := box27031_15_gram280_leftRows.map Grid.ofRows
private theorem box27031_15_gram280_left_eq : splitChild? row27031Orientation.signs box27031_15_gram280_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram280_left := by decide +kernel

private def box27031_15_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram280_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram280_right : Option (Grid 12) := box27031_15_gram280_rightRows.map Grid.ofRows
private theorem box27031_15_gram280_right_eq : splitChild? row27031Orientation.signs box27031_15_gram280_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram280_right := by decide +kernel

private def box27031_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram280_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_15_gram281_run0 : Option (Grid 12) := box27031_15_gram281_run0Rows.map Grid.ofRows
private theorem box27031_15_gram281_run0_eq : (box27031_15_gram280_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_15_gram281_run0 := by decide +kernel

private theorem box27031_15_gram281_run : box27031_15_gram280_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_15_gram281_run0 :=
  box27031_15_gram281_run0_eq

def box27031_15_gram281 : Tree 12 := .close 1 0x7043
private theorem box27031_15_gram281_checked : box27031_15_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram280_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram281_run (by decide +kernel)

private theorem box27031_15_gram282_run : box27031_15_gram280_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram280_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram280_right

private def box27031_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram280_right 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram282_left : Option (Grid 12) := box27031_15_gram282_leftRows.map Grid.ofRows
private theorem box27031_15_gram282_left_eq : splitChild? row27031Orientation.signs box27031_15_gram280_right 0 0 0 7 (187221046937459) false = box27031_15_gram282_left := by decide +kernel

private def box27031_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram280_right 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram282_right : Option (Grid 12) := box27031_15_gram282_rightRows.map Grid.ofRows
private theorem box27031_15_gram282_right_eq : splitChild? row27031Orientation.signs box27031_15_gram280_right 0 0 0 7 (187221046937459) true = box27031_15_gram282_right := by decide +kernel

private def box27031_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram282_left.bind (run row27031Orientation.signs 10 0x42a0a072a270a4302130a072a470a27032707340))).map Grid.toRows)
private def box27031_15_gram283_run0 : Option (Grid 12) := box27031_15_gram283_run0Rows.map Grid.ofRows
private theorem box27031_15_gram283_run0_eq : (box27031_15_gram282_left.bind (run row27031Orientation.signs 10 0x42a0a072a270a4302130a072a470a27032707340)) = box27031_15_gram283_run0 := by decide +kernel

private theorem box27031_15_gram283_run : box27031_15_gram282_left.bind (run row27031Orientation.signs 10 0x42a0a072a270a4302130a072a470a27032707340) = box27031_15_gram283_run0 :=
  box27031_15_gram283_run0_eq

private def box27031_15_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram283_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram283_left : Option (Grid 12) := box27031_15_gram283_leftRows.map Grid.ofRows
private theorem box27031_15_gram283_left_eq : splitChild? row27031Orientation.signs box27031_15_gram283_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram283_left := by decide +kernel

private def box27031_15_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram283_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram283_right : Option (Grid 12) := box27031_15_gram283_rightRows.map Grid.ofRows
private theorem box27031_15_gram283_right_eq : splitChild? row27031Orientation.signs box27031_15_gram283_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram283_right := by decide +kernel

private def box27031_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram283_left.bind (run row27031Orientation.signs 13 0x2140213032104297219792a44297917492a77194a974a4707140))).map Grid.toRows)
private def box27031_15_gram284_run0 : Option (Grid 12) := box27031_15_gram284_run0Rows.map Grid.ofRows
private theorem box27031_15_gram284_run0_eq : (box27031_15_gram283_left.bind (run row27031Orientation.signs 13 0x2140213032104297219792a44297917492a77194a974a4707140)) = box27031_15_gram284_run0 := by decide +kernel

private theorem box27031_15_gram284_run : box27031_15_gram283_left.bind (run row27031Orientation.signs 13 0x2140213032104297219792a44297917492a77194a974a4707140) = box27031_15_gram284_run0 :=
  box27031_15_gram284_run0_eq

def box27031_15_gram284 : Tree 12 := .close 13 0x2140213032104297219792a44297917492a77194a974a4707140
private theorem box27031_15_gram284_checked : box27031_15_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram283_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram284_run (by decide +kernel)

private def box27031_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram283_right.bind (run row27031Orientation.signs 18 0x7240429792a4a974923132a0a340a4204297923132a0a340a42042979231934191747140))).map Grid.toRows)
private def box27031_15_gram285_run0 : Option (Grid 12) := box27031_15_gram285_run0Rows.map Grid.ofRows
private theorem box27031_15_gram285_run0_eq : (box27031_15_gram283_right.bind (run row27031Orientation.signs 18 0x7240429792a4a974923132a0a340a4204297923132a0a340a42042979231934191747140)) = box27031_15_gram285_run0 := by decide +kernel

private theorem box27031_15_gram285_run : box27031_15_gram283_right.bind (run row27031Orientation.signs 18 0x7240429792a4a974923132a0a340a4204297923132a0a340a42042979231934191747140) = box27031_15_gram285_run0 :=
  box27031_15_gram285_run0_eq

def box27031_15_gram285 : Tree 12 := .close 18 0x7240429792a4a974923132a0a340a4204297923132a0a340a42042979231934191747140
private theorem box27031_15_gram285_checked : box27031_15_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram283_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram285_run (by decide +kernel)

def box27031_15_gram283 : Tree 12 := .split 10 0x42a0a072a270a4302130a072a470a27032707340 4 7 (-142265425513501) box27031_15_gram284 box27031_15_gram285
private theorem box27031_15_gram283_checked : box27031_15_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram282_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram283_run box27031_15_gram283_left_eq box27031_15_gram283_right_eq box27031_15_gram284_checked box27031_15_gram285_checked

private def box27031_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram282_right.bind (run row27031Orientation.signs 26 0x3194937291729271923132a0a2707130213093749174217370a2a072a2703270a34073407430713070a2a072a470a27073407320))).map Grid.toRows)
private def box27031_15_gram286_run0 : Option (Grid 12) := box27031_15_gram286_run0Rows.map Grid.ofRows
private theorem box27031_15_gram286_run0_eq : (box27031_15_gram282_right.bind (run row27031Orientation.signs 26 0x3194937291729271923132a0a2707130213093749174217370a2a072a2703270a34073407430713070a2a072a470a27073407320)) = box27031_15_gram286_run0 := by decide +kernel

private theorem box27031_15_gram286_run : box27031_15_gram282_right.bind (run row27031Orientation.signs 26 0x3194937291729271923132a0a2707130213093749174217370a2a072a2703270a34073407430713070a2a072a470a27073407320) = box27031_15_gram286_run0 :=
  box27031_15_gram286_run0_eq

def box27031_15_gram286 : Tree 12 := .close 26 0x3194937291729271923132a0a2707130213093749174217370a2a072a2703270a34073407430713070a2a072a470a27073407320
private theorem box27031_15_gram286_checked : box27031_15_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram282_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram286_run (by decide +kernel)

def box27031_15_gram282 : Tree 12 := .split 0 0x0 0 7 (187221046937459) box27031_15_gram283 box27031_15_gram286
private theorem box27031_15_gram282_checked : box27031_15_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram280_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram282_run box27031_15_gram282_left_eq box27031_15_gram282_right_eq box27031_15_gram283_checked box27031_15_gram286_checked

def box27031_15_gram280 : Tree 12 := .split 4 0x4273327073407320 4 7 (-164743236225480) box27031_15_gram281 box27031_15_gram282
private theorem box27031_15_gram280_checked : box27031_15_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram252_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram280_run box27031_15_gram280_left_eq box27031_15_gram280_right_eq box27031_15_gram281_checked box27031_15_gram282_checked

def box27031_15_gram252 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box27031_15_gram253 box27031_15_gram280
private theorem box27031_15_gram252_checked : box27031_15_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram210_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram252_run box27031_15_gram252_left_eq box27031_15_gram252_right_eq box27031_15_gram253_checked box27031_15_gram280_checked

def box27031_15_gram210 : Tree 12 := .split 2 0xa4977194 0 10 (-70647831499354) box27031_15_gram211 box27031_15_gram252
theorem box27031_15_gram210_checked : box27031_15_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram209_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram210_run box27031_15_gram210_left_eq box27031_15_gram210_right_eq box27031_15_gram211_checked box27031_15_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
