module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram205_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram206_run0 : Option (Grid 12) := box27031_0_gram206_run0Rows.map Grid.ofRows
private theorem box27031_0_gram206_run0_eq : (box27031_0_gram205_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram206_run0 := by decide +kernel

private theorem box27031_0_gram206_run : box27031_0_gram205_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram206_run0 :=
  box27031_0_gram206_run0_eq

private def box27031_0_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram206_run0 0 0 0 10 (-60506952112073) false).map Grid.toRows)
private def box27031_0_gram206_left : Option (Grid 12) := box27031_0_gram206_leftRows.map Grid.ofRows
private theorem box27031_0_gram206_left_eq : splitChild? row27031Orientation.signs box27031_0_gram206_run0 0 0 0 10 (-60506952112073) false = box27031_0_gram206_left := by decide +kernel

private def box27031_0_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram206_run0 0 0 0 10 (-60506952112073) true).map Grid.toRows)
private def box27031_0_gram206_right : Option (Grid 12) := box27031_0_gram206_rightRows.map Grid.ofRows
private theorem box27031_0_gram206_right_eq : splitChild? row27031Orientation.signs box27031_0_gram206_run0 0 0 0 10 (-60506952112073) true = box27031_0_gram206_right := by decide +kernel

private theorem box27031_0_gram207_run : box27031_0_gram206_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram206_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram206_left

private def box27031_0_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram206_left 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram207_left : Option (Grid 12) := box27031_0_gram207_leftRows.map Grid.ofRows
private theorem box27031_0_gram207_left_eq : splitChild? row27031Orientation.signs box27031_0_gram206_left 0 0 0 7 (156520458802562) false = box27031_0_gram207_left := by decide +kernel

private def box27031_0_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram206_left 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram207_right : Option (Grid 12) := box27031_0_gram207_rightRows.map Grid.ofRows
private theorem box27031_0_gram207_right_eq : splitChild? row27031Orientation.signs box27031_0_gram206_left 0 0 0 7 (156520458802562) true = box27031_0_gram207_right := by decide +kernel

private def box27031_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram207_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_0_gram208_run0 : Option (Grid 12) := box27031_0_gram208_run0Rows.map Grid.ofRows
private theorem box27031_0_gram208_run0_eq : (box27031_0_gram207_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_0_gram208_run0 := by decide +kernel

private theorem box27031_0_gram208_run : box27031_0_gram207_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_0_gram208_run0 :=
  box27031_0_gram208_run0_eq

private def box27031_0_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram208_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram208_left : Option (Grid 12) := box27031_0_gram208_leftRows.map Grid.ofRows
private theorem box27031_0_gram208_left_eq : splitChild? row27031Orientation.signs box27031_0_gram208_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram208_left := by decide +kernel

private def box27031_0_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram208_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram208_right : Option (Grid 12) := box27031_0_gram208_rightRows.map Grid.ofRows
private theorem box27031_0_gram208_right_eq : splitChild? row27031Orientation.signs box27031_0_gram208_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram208_right := by decide +kernel

private def box27031_0_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram208_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram209_run0 : Option (Grid 12) := box27031_0_gram209_run0Rows.map Grid.ofRows
private theorem box27031_0_gram209_run0_eq : (box27031_0_gram208_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram209_run0 := by decide +kernel

private theorem box27031_0_gram209_run : box27031_0_gram208_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram209_run0 :=
  box27031_0_gram209_run0_eq

private def box27031_0_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram209_run0 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram209_left : Option (Grid 12) := box27031_0_gram209_leftRows.map Grid.ofRows
private theorem box27031_0_gram209_left_eq : splitChild? row27031Orientation.signs box27031_0_gram209_run0 0 0 0 10 (-84448679934302) false = box27031_0_gram209_left := by decide +kernel

private def box27031_0_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram209_run0 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram209_right : Option (Grid 12) := box27031_0_gram209_rightRows.map Grid.ofRows
private theorem box27031_0_gram209_right_eq : splitChild? row27031Orientation.signs box27031_0_gram209_run0 0 0 0 10 (-84448679934302) true = box27031_0_gram209_right := by decide +kernel

private def box27031_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram209_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_0_gram210_run0 : Option (Grid 12) := box27031_0_gram210_run0Rows.map Grid.ofRows
private theorem box27031_0_gram210_run0_eq : (box27031_0_gram209_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_0_gram210_run0 := by decide +kernel

private theorem box27031_0_gram210_run : box27031_0_gram209_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_0_gram210_run0 :=
  box27031_0_gram210_run0_eq

private def box27031_0_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram210_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram210_left : Option (Grid 12) := box27031_0_gram210_leftRows.map Grid.ofRows
private theorem box27031_0_gram210_left_eq : splitChild? row27031Orientation.signs box27031_0_gram210_run0 0 0 0 7 (132702028681120) false = box27031_0_gram210_left := by decide +kernel

private def box27031_0_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram210_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram210_right : Option (Grid 12) := box27031_0_gram210_rightRows.map Grid.ofRows
private theorem box27031_0_gram210_right_eq : splitChild? row27031Orientation.signs box27031_0_gram210_run0 0 0 0 7 (132702028681120) true = box27031_0_gram210_right := by decide +kernel

private def box27031_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram210_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_0_gram211_run0 : Option (Grid 12) := box27031_0_gram211_run0Rows.map Grid.ofRows
private theorem box27031_0_gram211_run0_eq : (box27031_0_gram210_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140)) = box27031_0_gram211_run0 := by decide +kernel

private theorem box27031_0_gram211_run : box27031_0_gram210_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140) = box27031_0_gram211_run0 :=
  box27031_0_gram211_run0_eq

private def box27031_0_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram211_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram211_left : Option (Grid 12) := box27031_0_gram211_leftRows.map Grid.ofRows
private theorem box27031_0_gram211_left_eq : splitChild? row27031Orientation.signs box27031_0_gram211_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram211_left := by decide +kernel

private def box27031_0_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram211_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram211_right : Option (Grid 12) := box27031_0_gram211_rightRows.map Grid.ofRows
private theorem box27031_0_gram211_right_eq : splitChild? row27031Orientation.signs box27031_0_gram211_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram211_right := by decide +kernel

private def box27031_0_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram211_left.bind (run row27031Orientation.signs 12 0x934093109074907292a1a9719071934121307194917432a0))).map Grid.toRows)
private def box27031_0_gram212_run0 : Option (Grid 12) := box27031_0_gram212_run0Rows.map Grid.ofRows
private theorem box27031_0_gram212_run0_eq : (box27031_0_gram211_left.bind (run row27031Orientation.signs 12 0x934093109074907292a1a9719071934121307194917432a0)) = box27031_0_gram212_run0 := by decide +kernel

private theorem box27031_0_gram212_run : box27031_0_gram211_left.bind (run row27031Orientation.signs 12 0x934093109074907292a1a9719071934121307194917432a0) = box27031_0_gram212_run0 :=
  box27031_0_gram212_run0_eq

def box27031_0_gram212 : Tree 12 := .close 12 0x934093109074907292a1a9719071934121307194917432a0
private theorem box27031_0_gram212_checked : box27031_0_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram211_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram212_run (by decide +kernel)

private def box27031_0_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram211_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140))).map Grid.toRows)
private def box27031_0_gram213_run0 : Option (Grid 12) := box27031_0_gram213_run0Rows.map Grid.ofRows
private theorem box27031_0_gram213_run0_eq : (box27031_0_gram211_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140)) = box27031_0_gram213_run0 := by decide +kernel

private theorem box27031_0_gram213_run : box27031_0_gram211_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140) = box27031_0_gram213_run0 :=
  box27031_0_gram213_run0_eq

def box27031_0_gram213 : Tree 12 := .close 9 0x109790a491749074907292a1a971a4717140
private theorem box27031_0_gram213_checked : box27031_0_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram211_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram213_run (by decide +kernel)

def box27031_0_gram211 : Tree 12 := .split 7 0xa1302130a320917432a0a2707140 4 7 (-180338888924004) box27031_0_gram212 box27031_0_gram213
private theorem box27031_0_gram211_checked : box27031_0_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram210_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram211_run box27031_0_gram211_left_eq box27031_0_gram211_right_eq box27031_0_gram212_checked box27031_0_gram213_checked

private def box27031_0_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram210_right.bind (run row27031Orientation.signs 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_0_gram214_run0 : Option (Grid 12) := box27031_0_gram214_run0Rows.map Grid.ofRows
private theorem box27031_0_gram214_run0_eq : (box27031_0_gram210_right.bind (run row27031Orientation.signs 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140)) = box27031_0_gram214_run0 := by decide +kernel

private theorem box27031_0_gram214_run : box27031_0_gram210_right.bind (run row27031Orientation.signs 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140) = box27031_0_gram214_run0 :=
  box27031_0_gram214_run0_eq

def box27031_0_gram214 : Tree 12 := .close 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140
private theorem box27031_0_gram214_checked : box27031_0_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram210_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram214_run (by decide +kernel)

def box27031_0_gram210 : Tree 12 := .split 1 0xa340 0 7 (132702028681120) box27031_0_gram211 box27031_0_gram214
private theorem box27031_0_gram210_checked : box27031_0_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram209_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram210_run box27031_0_gram210_left_eq box27031_0_gram210_right_eq box27031_0_gram211_checked box27031_0_gram214_checked

private def box27031_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram209_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_0_gram215_run0 : Option (Grid 12) := box27031_0_gram215_run0Rows.map Grid.ofRows
private theorem box27031_0_gram215_run0_eq : (box27031_0_gram209_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_0_gram215_run0 := by decide +kernel

private theorem box27031_0_gram215_run : box27031_0_gram209_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_0_gram215_run0 :=
  box27031_0_gram215_run0_eq

private def box27031_0_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram215_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram215_left : Option (Grid 12) := box27031_0_gram215_leftRows.map Grid.ofRows
private theorem box27031_0_gram215_left_eq : splitChild? row27031Orientation.signs box27031_0_gram215_run0 0 0 0 7 (132702028681120) false = box27031_0_gram215_left := by decide +kernel

private def box27031_0_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram215_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram215_right : Option (Grid 12) := box27031_0_gram215_rightRows.map Grid.ofRows
private theorem box27031_0_gram215_right_eq : splitChild? row27031Orientation.signs box27031_0_gram215_run0 0 0 0 7 (132702028681120) true = box27031_0_gram215_right := by decide +kernel

private def box27031_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram215_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_0_gram216_run0 : Option (Grid 12) := box27031_0_gram216_run0Rows.map Grid.ofRows
private theorem box27031_0_gram216_run0_eq : (box27031_0_gram215_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_0_gram216_run0 := by decide +kernel

private theorem box27031_0_gram216_run : box27031_0_gram215_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_0_gram216_run0 :=
  box27031_0_gram216_run0_eq

private def box27031_0_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram216_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram216_left : Option (Grid 12) := box27031_0_gram216_leftRows.map Grid.ofRows
private theorem box27031_0_gram216_left_eq : splitChild? row27031Orientation.signs box27031_0_gram216_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram216_left := by decide +kernel

private def box27031_0_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram216_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram216_right : Option (Grid 12) := box27031_0_gram216_rightRows.map Grid.ofRows
private theorem box27031_0_gram216_right_eq : splitChild? row27031Orientation.signs box27031_0_gram216_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram216_right := by decide +kernel

private def box27031_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram216_left.bind (run row27031Orientation.signs 15 0x90439372907292a1934190319174a97190719341a1307194917473407140))).map Grid.toRows)
private def box27031_0_gram217_run0 : Option (Grid 12) := box27031_0_gram217_run0Rows.map Grid.ofRows
private theorem box27031_0_gram217_run0_eq : (box27031_0_gram216_left.bind (run row27031Orientation.signs 15 0x90439372907292a1934190319174a97190719341a1307194917473407140)) = box27031_0_gram217_run0 := by decide +kernel

private theorem box27031_0_gram217_run : box27031_0_gram216_left.bind (run row27031Orientation.signs 15 0x90439372907292a1934190319174a97190719341a1307194917473407140) = box27031_0_gram217_run0 :=
  box27031_0_gram217_run0_eq

def box27031_0_gram217 : Tree 12 := .close 15 0x90439372907292a1934190319174a97190719341a1307194917473407140
private theorem box27031_0_gram217_checked : box27031_0_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram216_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram217_run (by decide +kernel)

private def box27031_0_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram216_right.bind (run row27031Orientation.signs 12 0x90439372907292a193419041a130a9749174a37073407140))).map Grid.toRows)
private def box27031_0_gram218_run0 : Option (Grid 12) := box27031_0_gram218_run0Rows.map Grid.ofRows
private theorem box27031_0_gram218_run0_eq : (box27031_0_gram216_right.bind (run row27031Orientation.signs 12 0x90439372907292a193419041a130a9749174a37073407140)) = box27031_0_gram218_run0 := by decide +kernel

private theorem box27031_0_gram218_run : box27031_0_gram216_right.bind (run row27031Orientation.signs 12 0x90439372907292a193419041a130a9749174a37073407140) = box27031_0_gram218_run0 :=
  box27031_0_gram218_run0_eq

def box27031_0_gram218 : Tree 12 := .close 12 0x90439372907292a193419041a130a9749174a37073407140
private theorem box27031_0_gram218_checked : box27031_0_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram216_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram218_run (by decide +kernel)

def box27031_0_gram216 : Tree 12 := .split 3 0x213032a0a270 4 7 (-180338888924004) box27031_0_gram217 box27031_0_gram218
private theorem box27031_0_gram216_checked : box27031_0_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram215_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram216_run box27031_0_gram216_left_eq box27031_0_gram216_right_eq box27031_0_gram217_checked box27031_0_gram218_checked

private def box27031_0_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram215_right.bind (run row27031Orientation.signs 32 0x429792a492314231a4902140213090a74297214390729231423132a0a3402130a4204297923132a0a340a4202143429792a1a9719341a430a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_0_gram219_run0 : Option (Grid 12) := box27031_0_gram219_run0Rows.map Grid.ofRows
private theorem box27031_0_gram219_run0_eq : (box27031_0_gram215_right.bind (run row27031Orientation.signs 32 0x429792a492314231a4902140213090a74297214390729231423132a0a3402130a4204297923132a0a340a4202143429792a1a9719341a430a1302130a320917432a0a2707140)) = box27031_0_gram219_run0 := by decide +kernel

private def box27031_0_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram219_run0.bind (run row27031Orientation.signs 3 0x429792a49231))).map Grid.toRows)
private def box27031_0_gram219_run32 : Option (Grid 12) := box27031_0_gram219_run32Rows.map Grid.ofRows
private theorem box27031_0_gram219_run32_eq : (box27031_0_gram219_run0.bind (run row27031Orientation.signs 3 0x429792a49231)) = box27031_0_gram219_run32 := by decide +kernel

private theorem box27031_0_gram219_run : box27031_0_gram215_right.bind (run row27031Orientation.signs 35 0x429792a492314231a4902140213090a74297214390729231423132a0a3402130a4204297923132a0a340a4202143429792a1a9719341a430a1302130a320917432a0a2707140) = box27031_0_gram219_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x429792a492314231a4902140213090a74297214390729231423132a0a3402130a4204297923132a0a340a4202143429792a1a9719341a430a1302130a320917432a0a2707140 box27031_0_gram219_run0_eq (box27031_0_gram219_run32_eq)

def box27031_0_gram219 : Tree 12 := .close 35 0x429792a492314231a4902140213090a74297214390729231423132a0a3402130a4204297923132a0a340a4202143429792a1a9719341a430a1302130a320917432a0a2707140
private theorem box27031_0_gram219_checked : box27031_0_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram215_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram219_run (by decide +kernel)

def box27031_0_gram215 : Tree 12 := .split 1 0xa340 0 7 (132702028681120) box27031_0_gram216 box27031_0_gram219
private theorem box27031_0_gram215_checked : box27031_0_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram209_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram215_run box27031_0_gram215_left_eq box27031_0_gram215_right_eq box27031_0_gram216_checked box27031_0_gram219_checked

def box27031_0_gram209 : Tree 12 := .split 2 0xa4977194 0 10 (-84448679934302) box27031_0_gram210 box27031_0_gram215
private theorem box27031_0_gram209_checked : box27031_0_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram208_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram209_run box27031_0_gram209_left_eq box27031_0_gram209_right_eq box27031_0_gram210_checked box27031_0_gram215_checked

private theorem box27031_0_gram220_run : box27031_0_gram208_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram208_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram208_right

private def box27031_0_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram208_right 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram220_left : Option (Grid 12) := box27031_0_gram220_leftRows.map Grid.ofRows
private theorem box27031_0_gram220_left_eq : splitChild? row27031Orientation.signs box27031_0_gram208_right 0 0 0 10 (-84448679934302) false = box27031_0_gram220_left := by decide +kernel

private def box27031_0_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram208_right 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram220_right : Option (Grid 12) := box27031_0_gram220_rightRows.map Grid.ofRows
private theorem box27031_0_gram220_right_eq : splitChild? row27031Orientation.signs box27031_0_gram208_right 0 0 0 10 (-84448679934302) true = box27031_0_gram220_right := by decide +kernel

private def box27031_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram220_left.bind (run row27031Orientation.signs 5 0x42314230213032a0a270))).map Grid.toRows)
private def box27031_0_gram221_run0 : Option (Grid 12) := box27031_0_gram221_run0Rows.map Grid.ofRows
private theorem box27031_0_gram221_run0_eq : (box27031_0_gram220_left.bind (run row27031Orientation.signs 5 0x42314230213032a0a270)) = box27031_0_gram221_run0 := by decide +kernel

private theorem box27031_0_gram221_run : box27031_0_gram220_left.bind (run row27031Orientation.signs 5 0x42314230213032a0a270) = box27031_0_gram221_run0 :=
  box27031_0_gram221_run0_eq

private def box27031_0_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram221_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram221_left : Option (Grid 12) := box27031_0_gram221_leftRows.map Grid.ofRows
private theorem box27031_0_gram221_left_eq : splitChild? row27031Orientation.signs box27031_0_gram221_run0 0 0 0 7 (132702028681120) false = box27031_0_gram221_left := by decide +kernel

private def box27031_0_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram221_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram221_right : Option (Grid 12) := box27031_0_gram221_rightRows.map Grid.ofRows
private theorem box27031_0_gram221_right_eq : splitChild? row27031Orientation.signs box27031_0_gram221_run0 0 0 0 7 (132702028681120) true = box27031_0_gram221_right := by decide +kernel

private def box27031_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram221_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97171402140a1307130a3209174a2704270734071407130))).map Grid.toRows)
private def box27031_0_gram222_run0 : Option (Grid 12) := box27031_0_gram222_run0Rows.map Grid.ofRows
private theorem box27031_0_gram222_run0_eq : (box27031_0_gram221_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97171402140a1307130a3209174a2704270734071407130)) = box27031_0_gram222_run0 := by decide +kernel

private theorem box27031_0_gram222_run : box27031_0_gram221_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97171402140a1307130a3209174a2704270734071407130) = box27031_0_gram222_run0 :=
  box27031_0_gram222_run0_eq

def box27031_0_gram222 : Tree 12 := .close 15 0x7420429792a1a97171402140a1307130a3209174a2704270734071407130
private theorem box27031_0_gram222_checked : box27031_0_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram221_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram222_run (by decide +kernel)

private def box27031_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram221_right.bind (run row27031Orientation.signs 19 0x109790a4907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_0_gram223_run0 : Option (Grid 12) := box27031_0_gram223_run0Rows.map Grid.ofRows
private theorem box27031_0_gram223_run0_eq : (box27031_0_gram221_right.bind (run row27031Orientation.signs 19 0x109790a4907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320)) = box27031_0_gram223_run0 := by decide +kernel

private theorem box27031_0_gram223_run : box27031_0_gram221_right.bind (run row27031Orientation.signs 19 0x109790a4907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320) = box27031_0_gram223_run0 :=
  box27031_0_gram223_run0_eq

def box27031_0_gram223 : Tree 12 := .close 19 0x109790a4907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320
private theorem box27031_0_gram223_checked : box27031_0_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram221_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram223_run (by decide +kernel)

def box27031_0_gram221 : Tree 12 := .split 5 0x42314230213032a0a270 0 7 (132702028681120) box27031_0_gram222 box27031_0_gram223
private theorem box27031_0_gram221_checked : box27031_0_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram220_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram221_run box27031_0_gram221_left_eq box27031_0_gram221_right_eq box27031_0_gram222_checked box27031_0_gram223_checked

private def box27031_0_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram220_right.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_0_gram224_run0 : Option (Grid 12) := box27031_0_gram224_run0Rows.map Grid.ofRows
private theorem box27031_0_gram224_run0_eq : (box27031_0_gram220_right.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_0_gram224_run0 := by decide +kernel

private theorem box27031_0_gram224_run : box27031_0_gram220_right.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_0_gram224_run0 :=
  box27031_0_gram224_run0_eq

private def box27031_0_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram224_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram224_left : Option (Grid 12) := box27031_0_gram224_leftRows.map Grid.ofRows
private theorem box27031_0_gram224_left_eq : splitChild? row27031Orientation.signs box27031_0_gram224_run0 0 0 0 7 (132702028681120) false = box27031_0_gram224_left := by decide +kernel

private def box27031_0_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram224_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram224_right : Option (Grid 12) := box27031_0_gram224_rightRows.map Grid.ofRows
private theorem box27031_0_gram224_right_eq : splitChild? row27031Orientation.signs box27031_0_gram224_run0 0 0 0 7 (132702028681120) true = box27031_0_gram224_right := by decide +kernel

private def box27031_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram224_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340))).map Grid.toRows)
private def box27031_0_gram225_run0 : Option (Grid 12) := box27031_0_gram225_run0Rows.map Grid.ofRows
private theorem box27031_0_gram225_run0_eq : (box27031_0_gram224_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340)) = box27031_0_gram225_run0 := by decide +kernel

private theorem box27031_0_gram225_run : box27031_0_gram224_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340) = box27031_0_gram225_run0 :=
  box27031_0_gram225_run0_eq

def box27031_0_gram225 : Tree 12 := .close 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340
private theorem box27031_0_gram225_checked : box27031_0_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram224_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram225_run (by decide +kernel)

private def box27031_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram224_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2703270734071307320))).map Grid.toRows)
private def box27031_0_gram226_run0 : Option (Grid 12) := box27031_0_gram226_run0Rows.map Grid.ofRows
private theorem box27031_0_gram226_run0_eq : (box27031_0_gram224_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2703270734071307320)) = box27031_0_gram226_run0 := by decide +kernel

private theorem box27031_0_gram226_run : box27031_0_gram224_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2703270734071307320) = box27031_0_gram226_run0 :=
  box27031_0_gram226_run0_eq

def box27031_0_gram226 : Tree 12 := .close 17 0x429792a1a97142a0a4707140a430a130713021309174a370a2703270734071307320
private theorem box27031_0_gram226_checked : box27031_0_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram224_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram226_run (by decide +kernel)

def box27031_0_gram224 : Tree 12 := .split 2 0xa130a310 0 7 (132702028681120) box27031_0_gram225 box27031_0_gram226
private theorem box27031_0_gram224_checked : box27031_0_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram220_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram224_run box27031_0_gram224_left_eq box27031_0_gram224_right_eq box27031_0_gram225_checked box27031_0_gram226_checked

def box27031_0_gram220 : Tree 12 := .split 0 0x0 0 10 (-84448679934302) box27031_0_gram221 box27031_0_gram224
private theorem box27031_0_gram220_checked : box27031_0_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram208_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram220_run box27031_0_gram220_left_eq box27031_0_gram220_right_eq box27031_0_gram221_checked box27031_0_gram224_checked

def box27031_0_gram208 : Tree 12 := .split 1 0x7340 4 7 (-156520458802562) box27031_0_gram209 box27031_0_gram220
private theorem box27031_0_gram208_checked : box27031_0_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram207_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram208_run box27031_0_gram208_left_eq box27031_0_gram208_right_eq box27031_0_gram209_checked box27031_0_gram220_checked

private def box27031_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram207_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_0_gram227_run0 : Option (Grid 12) := box27031_0_gram227_run0Rows.map Grid.ofRows
private theorem box27031_0_gram227_run0_eq : (box27031_0_gram207_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_0_gram227_run0 := by decide +kernel

private theorem box27031_0_gram227_run : box27031_0_gram207_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_0_gram227_run0 :=
  box27031_0_gram227_run0_eq

private def box27031_0_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram227_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram227_left : Option (Grid 12) := box27031_0_gram227_leftRows.map Grid.ofRows
private theorem box27031_0_gram227_left_eq : splitChild? row27031Orientation.signs box27031_0_gram227_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram227_left := by decide +kernel

private def box27031_0_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram227_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram227_right : Option (Grid 12) := box27031_0_gram227_rightRows.map Grid.ofRows
private theorem box27031_0_gram227_right_eq : splitChild? row27031Orientation.signs box27031_0_gram227_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram227_right := by decide +kernel

private def box27031_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram227_left.bind (run row27031Orientation.signs 5 0x9174a497719473407140))).map Grid.toRows)
private def box27031_0_gram228_run0 : Option (Grid 12) := box27031_0_gram228_run0Rows.map Grid.ofRows
private theorem box27031_0_gram228_run0_eq : (box27031_0_gram227_left.bind (run row27031Orientation.signs 5 0x9174a497719473407140)) = box27031_0_gram228_run0 := by decide +kernel

private theorem box27031_0_gram228_run : box27031_0_gram227_left.bind (run row27031Orientation.signs 5 0x9174a497719473407140) = box27031_0_gram228_run0 :=
  box27031_0_gram228_run0_eq

private def box27031_0_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram228_run0 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram228_left : Option (Grid 12) := box27031_0_gram228_leftRows.map Grid.ofRows
private theorem box27031_0_gram228_left_eq : splitChild? row27031Orientation.signs box27031_0_gram228_run0 0 0 0 10 (-84448679934302) false = box27031_0_gram228_left := by decide +kernel

private def box27031_0_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram228_run0 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram228_right : Option (Grid 12) := box27031_0_gram228_rightRows.map Grid.ofRows
private theorem box27031_0_gram228_right_eq : splitChild? row27031Orientation.signs box27031_0_gram228_run0 0 0 0 10 (-84448679934302) true = box27031_0_gram228_right := by decide +kernel

private def box27031_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram228_left.bind (run row27031Orientation.signs 32 0x429792a47432423132402140a4302130a420a320421032104297214392a0324042979072703292a1a97190714231a2707340a1302130a3204297703232a0a270a340))).map Grid.toRows)
private def box27031_0_gram229_run0 : Option (Grid 12) := box27031_0_gram229_run0Rows.map Grid.ofRows
private theorem box27031_0_gram229_run0_eq : (box27031_0_gram228_left.bind (run row27031Orientation.signs 32 0x429792a47432423132402140a4302130a420a320421032104297214392a0324042979072703292a1a97190714231a2707340a1302130a3204297703232a0a270a340)) = box27031_0_gram229_run0 := by decide +kernel

private def box27031_0_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram229_run0.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram229_run32 : Option (Grid 12) := box27031_0_gram229_run32Rows.map Grid.ofRows
private theorem box27031_0_gram229_run32_eq : (box27031_0_gram229_run0.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram229_run32 := by decide +kernel

private theorem box27031_0_gram229_run : box27031_0_gram228_left.bind (run row27031Orientation.signs 33 0x429792a47432423132402140a4302130a420a320421032104297214392a0324042979072703292a1a97190714231a2707340a1302130a3204297703232a0a270a340) = box27031_0_gram229_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0x429792a47432423132402140a4302130a420a320421032104297214392a0324042979072703292a1a97190714231a2707340a1302130a3204297703232a0a270a340 box27031_0_gram229_run0_eq (box27031_0_gram229_run32_eq)

def box27031_0_gram229 : Tree 12 := .close 33 0x429792a47432423132402140a4302130a420a320421032104297214392a0324042979072703292a1a97190714231a2707340a1302130a3204297703232a0a270a340
private theorem box27031_0_gram229_checked : box27031_0_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram228_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram229_run (by decide +kernel)

private def box27031_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram228_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_0_gram230_run0 : Option (Grid 12) := box27031_0_gram230_run0Rows.map Grid.ofRows
private theorem box27031_0_gram230_run0_eq : (box27031_0_gram228_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_0_gram230_run0 := by decide +kernel

private theorem box27031_0_gram230_run : box27031_0_gram228_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_0_gram230_run0 :=
  box27031_0_gram230_run0_eq

private def box27031_0_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram230_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram230_left : Option (Grid 12) := box27031_0_gram230_leftRows.map Grid.ofRows
private theorem box27031_0_gram230_left_eq : splitChild? row27031Orientation.signs box27031_0_gram230_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram230_left := by decide +kernel

private def box27031_0_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram230_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram230_right : Option (Grid 12) := box27031_0_gram230_rightRows.map Grid.ofRows
private theorem box27031_0_gram230_right_eq : splitChild? row27031Orientation.signs box27031_0_gram230_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram230_right := by decide +kernel

private def box27031_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram230_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_0_gram231_run0 : Option (Grid 12) := box27031_0_gram231_run0Rows.map Grid.ofRows
private theorem box27031_0_gram231_run0_eq : (box27031_0_gram230_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_0_gram231_run0 := by decide +kernel

private theorem box27031_0_gram231_run : box27031_0_gram230_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_0_gram231_run0 :=
  box27031_0_gram231_run0_eq

def box27031_0_gram231 : Tree 12 := .close 1 0x7043
private theorem box27031_0_gram231_checked : box27031_0_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram230_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram231_run (by decide +kernel)

private def box27031_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram230_right.bind (run row27031Orientation.signs 12 0x42104297219792a1a971423121304297917432a0a2707140))).map Grid.toRows)
private def box27031_0_gram232_run0 : Option (Grid 12) := box27031_0_gram232_run0Rows.map Grid.ofRows
private theorem box27031_0_gram232_run0_eq : (box27031_0_gram230_right.bind (run row27031Orientation.signs 12 0x42104297219792a1a971423121304297917432a0a2707140)) = box27031_0_gram232_run0 := by decide +kernel

private theorem box27031_0_gram232_run : box27031_0_gram230_right.bind (run row27031Orientation.signs 12 0x42104297219792a1a971423121304297917432a0a2707140) = box27031_0_gram232_run0 :=
  box27031_0_gram232_run0_eq

def box27031_0_gram232 : Tree 12 := .close 12 0x42104297219792a1a971423121304297917432a0a2707140
private theorem box27031_0_gram232_checked : box27031_0_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram230_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram232_run (by decide +kernel)

def box27031_0_gram230 : Tree 12 := .split 2 0xa340a130 4 7 (-180338888924004) box27031_0_gram231 box27031_0_gram232
private theorem box27031_0_gram230_checked : box27031_0_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram228_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram230_run box27031_0_gram230_left_eq box27031_0_gram230_right_eq box27031_0_gram231_checked box27031_0_gram232_checked

def box27031_0_gram228 : Tree 12 := .split 5 0x9174a497719473407140 0 10 (-84448679934302) box27031_0_gram229 box27031_0_gram230
private theorem box27031_0_gram228_checked : box27031_0_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram227_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram228_run box27031_0_gram228_left_eq box27031_0_gram228_right_eq box27031_0_gram229_checked box27031_0_gram230_checked

private theorem box27031_0_gram233_run : box27031_0_gram227_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram227_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram227_right

private def box27031_0_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram227_right 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram233_left : Option (Grid 12) := box27031_0_gram233_leftRows.map Grid.ofRows
private theorem box27031_0_gram233_left_eq : splitChild? row27031Orientation.signs box27031_0_gram227_right 0 0 0 10 (-84448679934302) false = box27031_0_gram233_left := by decide +kernel

private def box27031_0_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram227_right 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram233_right : Option (Grid 12) := box27031_0_gram233_rightRows.map Grid.ofRows
private theorem box27031_0_gram233_right_eq : splitChild? row27031Orientation.signs box27031_0_gram227_right 0 0 0 10 (-84448679934302) true = box27031_0_gram233_right := by decide +kernel

private def box27031_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram233_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a340))).map Grid.toRows)
private def box27031_0_gram234_run0 : Option (Grid 12) := box27031_0_gram234_run0Rows.map Grid.ofRows
private theorem box27031_0_gram234_run0_eq : (box27031_0_gram233_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a340)) = box27031_0_gram234_run0 := by decide +kernel

private theorem box27031_0_gram234_run : box27031_0_gram233_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a340) = box27031_0_gram234_run0 :=
  box27031_0_gram234_run0_eq

private def box27031_0_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram234_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram234_left : Option (Grid 12) := box27031_0_gram234_leftRows.map Grid.ofRows
private theorem box27031_0_gram234_left_eq : splitChild? row27031Orientation.signs box27031_0_gram234_run0 0 0 0 7 (180338888924004) false = box27031_0_gram234_left := by decide +kernel

private def box27031_0_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram234_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram234_right : Option (Grid 12) := box27031_0_gram234_rightRows.map Grid.ofRows
private theorem box27031_0_gram234_right_eq : splitChild? row27031Orientation.signs box27031_0_gram234_run0 0 0 0 7 (180338888924004) true = box27031_0_gram234_right := by decide +kernel

private def box27031_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram234_left.bind (run row27031Orientation.signs 14 0x72407420429792a1a9712130917432a0a1307130a320a27042707340))).map Grid.toRows)
private def box27031_0_gram235_run0 : Option (Grid 12) := box27031_0_gram235_run0Rows.map Grid.ofRows
private theorem box27031_0_gram235_run0_eq : (box27031_0_gram234_left.bind (run row27031Orientation.signs 14 0x72407420429792a1a9712130917432a0a1307130a320a27042707340)) = box27031_0_gram235_run0 := by decide +kernel

private theorem box27031_0_gram235_run : box27031_0_gram234_left.bind (run row27031Orientation.signs 14 0x72407420429792a1a9712130917432a0a1307130a320a27042707340) = box27031_0_gram235_run0 :=
  box27031_0_gram235_run0_eq

def box27031_0_gram235 : Tree 12 := .close 14 0x72407420429792a1a9712130917432a0a1307130a320a27042707340
private theorem box27031_0_gram235_checked : box27031_0_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram234_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram235_run (by decide +kernel)

private def box27031_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram234_right.bind (run row27031Orientation.signs 3 0xa130a320a270))).map Grid.toRows)
private def box27031_0_gram236_run0 : Option (Grid 12) := box27031_0_gram236_run0Rows.map Grid.ofRows
private theorem box27031_0_gram236_run0_eq : (box27031_0_gram234_right.bind (run row27031Orientation.signs 3 0xa130a320a270)) = box27031_0_gram236_run0 := by decide +kernel

private theorem box27031_0_gram236_run : box27031_0_gram234_right.bind (run row27031Orientation.signs 3 0xa130a320a270) = box27031_0_gram236_run0 :=
  box27031_0_gram236_run0_eq

private def box27031_0_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram236_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram236_left : Option (Grid 12) := box27031_0_gram236_leftRows.map Grid.ofRows
private theorem box27031_0_gram236_left_eq : splitChild? row27031Orientation.signs box27031_0_gram236_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram236_left := by decide +kernel

private def box27031_0_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram236_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram236_right : Option (Grid 12) := box27031_0_gram236_rightRows.map Grid.ofRows
private theorem box27031_0_gram236_right_eq : splitChild? row27031Orientation.signs box27031_0_gram236_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram236_right := by decide +kernel

private def box27031_0_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram236_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_0_gram237_run0 : Option (Grid 12) := box27031_0_gram237_run0Rows.map Grid.ofRows
private theorem box27031_0_gram237_run0_eq : (box27031_0_gram236_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_0_gram237_run0 := by decide +kernel

private theorem box27031_0_gram237_run : box27031_0_gram236_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_0_gram237_run0 :=
  box27031_0_gram237_run0_eq

def box27031_0_gram237 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_0_gram237_checked : box27031_0_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram236_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram237_run (by decide +kernel)

private def box27031_0_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram236_right.bind (run row27031Orientation.signs 5 0x429792a1917442707140))).map Grid.toRows)
private def box27031_0_gram238_run0 : Option (Grid 12) := box27031_0_gram238_run0Rows.map Grid.ofRows
private theorem box27031_0_gram238_run0_eq : (box27031_0_gram236_right.bind (run row27031Orientation.signs 5 0x429792a1917442707140)) = box27031_0_gram238_run0 := by decide +kernel

private theorem box27031_0_gram238_run : box27031_0_gram236_right.bind (run row27031Orientation.signs 5 0x429792a1917442707140) = box27031_0_gram238_run0 :=
  box27031_0_gram238_run0_eq

def box27031_0_gram238 : Tree 12 := .close 5 0x429792a1917442707140
private theorem box27031_0_gram238_checked : box27031_0_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram238_run (by decide +kernel)

def box27031_0_gram236 : Tree 12 := .split 3 0xa130a320a270 4 7 (-132702028681120) box27031_0_gram237 box27031_0_gram238
private theorem box27031_0_gram236_checked : box27031_0_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram234_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram236_run box27031_0_gram236_left_eq box27031_0_gram236_right_eq box27031_0_gram237_checked box27031_0_gram238_checked

def box27031_0_gram234 : Tree 12 := .split 6 0x42314230213032a0a270a340 0 7 (180338888924004) box27031_0_gram235 box27031_0_gram236
private theorem box27031_0_gram234_checked : box27031_0_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram233_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram234_run box27031_0_gram234_left_eq box27031_0_gram234_right_eq box27031_0_gram235_checked box27031_0_gram236_checked

private def box27031_0_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram233_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a340a430))).map Grid.toRows)
private def box27031_0_gram239_run0 : Option (Grid 12) := box27031_0_gram239_run0Rows.map Grid.ofRows
private theorem box27031_0_gram239_run0_eq : (box27031_0_gram233_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a340a430)) = box27031_0_gram239_run0 := by decide +kernel

private theorem box27031_0_gram239_run : box27031_0_gram233_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a340a430) = box27031_0_gram239_run0 :=
  box27031_0_gram239_run0_eq

private def box27031_0_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram239_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram239_left : Option (Grid 12) := box27031_0_gram239_leftRows.map Grid.ofRows
private theorem box27031_0_gram239_left_eq : splitChild? row27031Orientation.signs box27031_0_gram239_run0 0 0 0 7 (180338888924004) false = box27031_0_gram239_left := by decide +kernel

private def box27031_0_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram239_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram239_right : Option (Grid 12) := box27031_0_gram239_rightRows.map Grid.ofRows
private theorem box27031_0_gram239_right_eq : splitChild? row27031Orientation.signs box27031_0_gram239_run0 0 0 0 7 (180338888924004) true = box27031_0_gram239_right := by decide +kernel

private def box27031_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram239_left.bind (run row27031Orientation.signs 8 0x9174a13071302130a320a27073407140))).map Grid.toRows)
private def box27031_0_gram240_run0 : Option (Grid 12) := box27031_0_gram240_run0Rows.map Grid.ofRows
private theorem box27031_0_gram240_run0_eq : (box27031_0_gram239_left.bind (run row27031Orientation.signs 8 0x9174a13071302130a320a27073407140)) = box27031_0_gram240_run0 := by decide +kernel

private theorem box27031_0_gram240_run : box27031_0_gram239_left.bind (run row27031Orientation.signs 8 0x9174a13071302130a320a27073407140) = box27031_0_gram240_run0 :=
  box27031_0_gram240_run0_eq

private def box27031_0_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram240_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram240_left : Option (Grid 12) := box27031_0_gram240_leftRows.map Grid.ofRows
private theorem box27031_0_gram240_left_eq : splitChild? row27031Orientation.signs box27031_0_gram240_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram240_left := by decide +kernel

private def box27031_0_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram240_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram240_right : Option (Grid 12) := box27031_0_gram240_rightRows.map Grid.ofRows
private theorem box27031_0_gram240_right_eq : splitChild? row27031Orientation.signs box27031_0_gram240_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram240_right := by decide +kernel

private def box27031_0_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram240_left.bind (run row27031Orientation.signs 11 0x429792a1a97171402130719491744270327073407140))).map Grid.toRows)
private def box27031_0_gram241_run0 : Option (Grid 12) := box27031_0_gram241_run0Rows.map Grid.ofRows
private theorem box27031_0_gram241_run0_eq : (box27031_0_gram240_left.bind (run row27031Orientation.signs 11 0x429792a1a97171402130719491744270327073407140)) = box27031_0_gram241_run0 := by decide +kernel

private theorem box27031_0_gram241_run : box27031_0_gram240_left.bind (run row27031Orientation.signs 11 0x429792a1a97171402130719491744270327073407140) = box27031_0_gram241_run0 :=
  box27031_0_gram241_run0_eq

def box27031_0_gram241 : Tree 12 := .close 11 0x429792a1a97171402130719491744270327073407140
private theorem box27031_0_gram241_checked : box27031_0_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram240_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram241_run (by decide +kernel)

private def box27031_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram240_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140))).map Grid.toRows)
private def box27031_0_gram242_run0 : Option (Grid 12) := box27031_0_gram242_run0Rows.map Grid.ofRows
private theorem box27031_0_gram242_run0_eq : (box27031_0_gram240_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140)) = box27031_0_gram242_run0 := by decide +kernel

private theorem box27031_0_gram242_run : box27031_0_gram240_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140) = box27031_0_gram242_run0 :=
  box27031_0_gram242_run0_eq

def box27031_0_gram242 : Tree 12 := .close 6 0x7420429792a1a97142707140
private theorem box27031_0_gram242_checked : box27031_0_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram240_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram242_run (by decide +kernel)

def box27031_0_gram240 : Tree 12 := .split 8 0x9174a13071302130a320a27073407140 4 7 (-132702028681120) box27031_0_gram241 box27031_0_gram242
private theorem box27031_0_gram240_checked : box27031_0_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram239_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram240_run box27031_0_gram240_left_eq box27031_0_gram240_right_eq box27031_0_gram241_checked box27031_0_gram242_checked

private def box27031_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram239_right.bind (run row27031Orientation.signs 6 0xa1302130a32070a2a2707320))).map Grid.toRows)
private def box27031_0_gram243_run0 : Option (Grid 12) := box27031_0_gram243_run0Rows.map Grid.ofRows
private theorem box27031_0_gram243_run0_eq : (box27031_0_gram239_right.bind (run row27031Orientation.signs 6 0xa1302130a32070a2a2707320)) = box27031_0_gram243_run0 := by decide +kernel

private theorem box27031_0_gram243_run : box27031_0_gram239_right.bind (run row27031Orientation.signs 6 0xa1302130a32070a2a2707320) = box27031_0_gram243_run0 :=
  box27031_0_gram243_run0_eq

private def box27031_0_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram243_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram243_left : Option (Grid 12) := box27031_0_gram243_leftRows.map Grid.ofRows
private theorem box27031_0_gram243_left_eq : splitChild? row27031Orientation.signs box27031_0_gram243_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram243_left := by decide +kernel

private def box27031_0_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram243_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram243_right : Option (Grid 12) := box27031_0_gram243_rightRows.map Grid.ofRows
private theorem box27031_0_gram243_right_eq : splitChild? row27031Orientation.signs box27031_0_gram243_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram243_right := by decide +kernel

private def box27031_0_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram243_left.bind (run row27031Orientation.signs 15 0x4210429721979174923132a0a3402130719493749174a470327073407140))).map Grid.toRows)
private def box27031_0_gram244_run0 : Option (Grid 12) := box27031_0_gram244_run0Rows.map Grid.ofRows
private theorem box27031_0_gram244_run0_eq : (box27031_0_gram243_left.bind (run row27031Orientation.signs 15 0x4210429721979174923132a0a3402130719493749174a470327073407140)) = box27031_0_gram244_run0 := by decide +kernel

private theorem box27031_0_gram244_run : box27031_0_gram243_left.bind (run row27031Orientation.signs 15 0x4210429721979174923132a0a3402130719493749174a470327073407140) = box27031_0_gram244_run0 :=
  box27031_0_gram244_run0_eq

def box27031_0_gram244 : Tree 12 := .close 15 0x4210429721979174923132a0a3402130719493749174a470327073407140
private theorem box27031_0_gram244_checked : box27031_0_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram243_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram244_run (by decide +kernel)

private def box27031_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram243_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_0_gram245_run0 : Option (Grid 12) := box27031_0_gram245_run0Rows.map Grid.ofRows
private theorem box27031_0_gram245_run0_eq : (box27031_0_gram243_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_0_gram245_run0 := by decide +kernel

private theorem box27031_0_gram245_run : box27031_0_gram243_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_0_gram245_run0 :=
  box27031_0_gram245_run0_eq

def box27031_0_gram245 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_0_gram245_checked : box27031_0_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram243_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram245_run (by decide +kernel)

def box27031_0_gram243 : Tree 12 := .split 6 0xa1302130a32070a2a2707320 4 7 (-132702028681120) box27031_0_gram244 box27031_0_gram245
private theorem box27031_0_gram243_checked : box27031_0_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram239_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram243_run box27031_0_gram243_left_eq box27031_0_gram243_right_eq box27031_0_gram244_checked box27031_0_gram245_checked

def box27031_0_gram239 : Tree 12 := .split 6 0x42a0423032a0a270a340a430 0 7 (180338888924004) box27031_0_gram240 box27031_0_gram243
private theorem box27031_0_gram239_checked : box27031_0_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram233_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram239_run box27031_0_gram239_left_eq box27031_0_gram239_right_eq box27031_0_gram240_checked box27031_0_gram243_checked

def box27031_0_gram233 : Tree 12 := .split 0 0x0 0 10 (-84448679934302) box27031_0_gram234 box27031_0_gram239
private theorem box27031_0_gram233_checked : box27031_0_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram227_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram233_run box27031_0_gram233_left_eq box27031_0_gram233_right_eq box27031_0_gram234_checked box27031_0_gram239_checked

def box27031_0_gram227 : Tree 12 := .split 1 0x7320 4 7 (-156520458802562) box27031_0_gram228 box27031_0_gram233
private theorem box27031_0_gram227_checked : box27031_0_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram207_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram227_run box27031_0_gram227_left_eq box27031_0_gram227_right_eq box27031_0_gram228_checked box27031_0_gram233_checked

def box27031_0_gram207 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box27031_0_gram208 box27031_0_gram227
private theorem box27031_0_gram207_checked : box27031_0_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram206_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram207_run box27031_0_gram207_left_eq box27031_0_gram207_right_eq box27031_0_gram208_checked box27031_0_gram227_checked

private theorem box27031_0_gram246_run : box27031_0_gram206_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram206_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram206_right

private def box27031_0_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram206_right 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram246_left : Option (Grid 12) := box27031_0_gram246_leftRows.map Grid.ofRows
private theorem box27031_0_gram246_left_eq : splitChild? row27031Orientation.signs box27031_0_gram206_right 0 0 0 7 (156520458802562) false = box27031_0_gram246_left := by decide +kernel

private def box27031_0_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram206_right 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram246_right : Option (Grid 12) := box27031_0_gram246_rightRows.map Grid.ofRows
private theorem box27031_0_gram246_right_eq : splitChild? row27031Orientation.signs box27031_0_gram206_right 0 0 0 7 (156520458802562) true = box27031_0_gram246_right := by decide +kernel

private def box27031_0_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram246_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_0_gram247_run0 : Option (Grid 12) := box27031_0_gram247_run0Rows.map Grid.ofRows
private theorem box27031_0_gram247_run0_eq : (box27031_0_gram246_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_0_gram247_run0 := by decide +kernel

private theorem box27031_0_gram247_run : box27031_0_gram246_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_0_gram247_run0 :=
  box27031_0_gram247_run0_eq

private def box27031_0_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram247_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram247_left : Option (Grid 12) := box27031_0_gram247_leftRows.map Grid.ofRows
private theorem box27031_0_gram247_left_eq : splitChild? row27031Orientation.signs box27031_0_gram247_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram247_left := by decide +kernel

private def box27031_0_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram247_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram247_right : Option (Grid 12) := box27031_0_gram247_rightRows.map Grid.ofRows
private theorem box27031_0_gram247_right_eq : splitChild? row27031Orientation.signs box27031_0_gram247_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram247_right := by decide +kernel

private def box27031_0_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram247_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram248_run0 : Option (Grid 12) := box27031_0_gram248_run0Rows.map Grid.ofRows
private theorem box27031_0_gram248_run0_eq : (box27031_0_gram247_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram248_run0 := by decide +kernel

private theorem box27031_0_gram248_run : box27031_0_gram247_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram248_run0 :=
  box27031_0_gram248_run0_eq

private def box27031_0_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram248_run0 0 0 0 10 (-36565224289844) false).map Grid.toRows)
private def box27031_0_gram248_left : Option (Grid 12) := box27031_0_gram248_leftRows.map Grid.ofRows
private theorem box27031_0_gram248_left_eq : splitChild? row27031Orientation.signs box27031_0_gram248_run0 0 0 0 10 (-36565224289844) false = box27031_0_gram248_left := by decide +kernel

private def box27031_0_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram248_run0 0 0 0 10 (-36565224289844) true).map Grid.toRows)
private def box27031_0_gram248_right : Option (Grid 12) := box27031_0_gram248_rightRows.map Grid.ofRows
private theorem box27031_0_gram248_right_eq : splitChild? row27031Orientation.signs box27031_0_gram248_run0 0 0 0 10 (-36565224289844) true = box27031_0_gram248_right := by decide +kernel

private def box27031_0_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram248_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_0_gram249_run0 : Option (Grid 12) := box27031_0_gram249_run0Rows.map Grid.ofRows
private theorem box27031_0_gram249_run0_eq : (box27031_0_gram248_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_0_gram249_run0 := by decide +kernel

private theorem box27031_0_gram249_run : box27031_0_gram248_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_0_gram249_run0 :=
  box27031_0_gram249_run0_eq

private def box27031_0_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram249_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram249_left : Option (Grid 12) := box27031_0_gram249_leftRows.map Grid.ofRows
private theorem box27031_0_gram249_left_eq : splitChild? row27031Orientation.signs box27031_0_gram249_run0 0 0 0 7 (132702028681120) false = box27031_0_gram249_left := by decide +kernel

private def box27031_0_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram249_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram249_right : Option (Grid 12) := box27031_0_gram249_rightRows.map Grid.ofRows
private theorem box27031_0_gram249_right_eq : splitChild? row27031Orientation.signs box27031_0_gram249_run0 0 0 0 7 (132702028681120) true = box27031_0_gram249_right := by decide +kernel

private def box27031_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram249_left.bind (run row27031Orientation.signs 4 0x213090a732a0a270))).map Grid.toRows)
private def box27031_0_gram250_run0 : Option (Grid 12) := box27031_0_gram250_run0Rows.map Grid.ofRows
private theorem box27031_0_gram250_run0_eq : (box27031_0_gram249_left.bind (run row27031Orientation.signs 4 0x213090a732a0a270)) = box27031_0_gram250_run0 := by decide +kernel

private theorem box27031_0_gram250_run : box27031_0_gram249_left.bind (run row27031Orientation.signs 4 0x213090a732a0a270) = box27031_0_gram250_run0 :=
  box27031_0_gram250_run0_eq

private def box27031_0_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram250_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram250_left : Option (Grid 12) := box27031_0_gram250_leftRows.map Grid.ofRows
private theorem box27031_0_gram250_left_eq : splitChild? row27031Orientation.signs box27031_0_gram250_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram250_left := by decide +kernel

private def box27031_0_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram250_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram250_right : Option (Grid 12) := box27031_0_gram250_rightRows.map Grid.ofRows
private theorem box27031_0_gram250_right_eq : splitChild? row27031Orientation.signs box27031_0_gram250_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram250_right := by decide +kernel

private def box27031_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram250_left.bind (run row27031Orientation.signs 11 0x974090a4a974907292a1a971a49771949174a4707140))).map Grid.toRows)
private def box27031_0_gram251_run0 : Option (Grid 12) := box27031_0_gram251_run0Rows.map Grid.ofRows
private theorem box27031_0_gram251_run0_eq : (box27031_0_gram250_left.bind (run row27031Orientation.signs 11 0x974090a4a974907292a1a971a49771949174a4707140)) = box27031_0_gram251_run0 := by decide +kernel

private theorem box27031_0_gram251_run : box27031_0_gram250_left.bind (run row27031Orientation.signs 11 0x974090a4a974907292a1a971a49771949174a4707140) = box27031_0_gram251_run0 :=
  box27031_0_gram251_run0_eq

def box27031_0_gram251 : Tree 12 := .close 11 0x974090a4a974907292a1a971a49771949174a4707140
private theorem box27031_0_gram251_checked : box27031_0_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram250_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram251_run (by decide +kernel)

private def box27031_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram250_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_0_gram252_run0 : Option (Grid 12) := box27031_0_gram252_run0Rows.map Grid.ofRows
private theorem box27031_0_gram252_run0_eq : (box27031_0_gram250_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_0_gram252_run0 := by decide +kernel

private theorem box27031_0_gram252_run : box27031_0_gram250_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_0_gram252_run0 :=
  box27031_0_gram252_run0_eq

def box27031_0_gram252 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_0_gram252_checked : box27031_0_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram250_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram252_run (by decide +kernel)

def box27031_0_gram250 : Tree 12 := .split 4 0x213090a732a0a270 4 7 (-180338888924004) box27031_0_gram251 box27031_0_gram252
private theorem box27031_0_gram250_checked : box27031_0_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram249_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram250_run box27031_0_gram250_left_eq box27031_0_gram250_right_eq box27031_0_gram251_checked box27031_0_gram252_checked

private def box27031_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram249_right.bind (run row27031Orientation.signs 13 0x907292a09072923190a7a97193412130917432a0a27071407320))).map Grid.toRows)
private def box27031_0_gram253_run0 : Option (Grid 12) := box27031_0_gram253_run0Rows.map Grid.ofRows
private theorem box27031_0_gram253_run0_eq : (box27031_0_gram249_right.bind (run row27031Orientation.signs 13 0x907292a09072923190a7a97193412130917432a0a27071407320)) = box27031_0_gram253_run0 := by decide +kernel

private theorem box27031_0_gram253_run : box27031_0_gram249_right.bind (run row27031Orientation.signs 13 0x907292a09072923190a7a97193412130917432a0a27071407320) = box27031_0_gram253_run0 :=
  box27031_0_gram253_run0_eq

private def box27031_0_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram253_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram253_left : Option (Grid 12) := box27031_0_gram253_leftRows.map Grid.ofRows
private theorem box27031_0_gram253_left_eq : splitChild? row27031Orientation.signs box27031_0_gram253_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram253_left := by decide +kernel

private def box27031_0_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram253_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram253_right : Option (Grid 12) := box27031_0_gram253_rightRows.map Grid.ofRows
private theorem box27031_0_gram253_right_eq : splitChild? row27031Orientation.signs box27031_0_gram253_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram253_right := by decide +kernel

private def box27031_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram253_left.bind (run row27031Orientation.signs 9 0x3194937292a032a0a34090a7a974a4707340))).map Grid.toRows)
private def box27031_0_gram254_run0 : Option (Grid 12) := box27031_0_gram254_run0Rows.map Grid.ofRows
private theorem box27031_0_gram254_run0_eq : (box27031_0_gram253_left.bind (run row27031Orientation.signs 9 0x3194937292a032a0a34090a7a974a4707340)) = box27031_0_gram254_run0 := by decide +kernel

private theorem box27031_0_gram254_run : box27031_0_gram253_left.bind (run row27031Orientation.signs 9 0x3194937292a032a0a34090a7a974a4707340) = box27031_0_gram254_run0 :=
  box27031_0_gram254_run0_eq

def box27031_0_gram254 : Tree 12 := .close 9 0x3194937292a032a0a34090a7a974a4707340
private theorem box27031_0_gram254_checked : box27031_0_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram253_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram254_run (by decide +kernel)

private def box27031_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram253_right.bind (run row27031Orientation.signs 9 0x974292a042a0a940a420429790a4a974a470))).map Grid.toRows)
private def box27031_0_gram255_run0 : Option (Grid 12) := box27031_0_gram255_run0Rows.map Grid.ofRows
private theorem box27031_0_gram255_run0_eq : (box27031_0_gram253_right.bind (run row27031Orientation.signs 9 0x974292a042a0a940a420429790a4a974a470)) = box27031_0_gram255_run0 := by decide +kernel

private theorem box27031_0_gram255_run : box27031_0_gram253_right.bind (run row27031Orientation.signs 9 0x974292a042a0a940a420429790a4a974a470) = box27031_0_gram255_run0 :=
  box27031_0_gram255_run0_eq

def box27031_0_gram255 : Tree 12 := .close 9 0x974292a042a0a940a420429790a4a974a470
private theorem box27031_0_gram255_checked : box27031_0_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram253_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram255_run (by decide +kernel)

def box27031_0_gram253 : Tree 12 := .split 13 0x907292a09072923190a7a97193412130917432a0a27071407320 4 7 (-180338888924004) box27031_0_gram254 box27031_0_gram255
private theorem box27031_0_gram253_checked : box27031_0_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram249_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram253_run box27031_0_gram253_left_eq box27031_0_gram253_right_eq box27031_0_gram254_checked box27031_0_gram255_checked

def box27031_0_gram249 : Tree 12 := .split 3 0xa130a340a430 0 7 (132702028681120) box27031_0_gram250 box27031_0_gram253
private theorem box27031_0_gram249_checked : box27031_0_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram248_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram249_run box27031_0_gram249_left_eq box27031_0_gram249_right_eq box27031_0_gram250_checked box27031_0_gram253_checked

private def box27031_0_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram248_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram256_run0 : Option (Grid 12) := box27031_0_gram256_run0Rows.map Grid.ofRows
private theorem box27031_0_gram256_run0_eq : (box27031_0_gram248_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram256_run0 := by decide +kernel

private theorem box27031_0_gram256_run : box27031_0_gram248_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram256_run0 :=
  box27031_0_gram256_run0_eq

private def box27031_0_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram256_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram256_left : Option (Grid 12) := box27031_0_gram256_leftRows.map Grid.ofRows
private theorem box27031_0_gram256_left_eq : splitChild? row27031Orientation.signs box27031_0_gram256_run0 0 0 0 7 (132702028681120) false = box27031_0_gram256_left := by decide +kernel

private def box27031_0_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram256_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram256_right : Option (Grid 12) := box27031_0_gram256_rightRows.map Grid.ofRows
private theorem box27031_0_gram256_right_eq : splitChild? row27031Orientation.signs box27031_0_gram256_run0 0 0 0 7 (132702028681120) true = box27031_0_gram256_right := by decide +kernel

private def box27031_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram256_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_0_gram257_run0 : Option (Grid 12) := box27031_0_gram257_run0Rows.map Grid.ofRows
private theorem box27031_0_gram257_run0_eq : (box27031_0_gram256_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_0_gram257_run0 := by decide +kernel

private theorem box27031_0_gram257_run : box27031_0_gram256_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_0_gram257_run0 :=
  box27031_0_gram257_run0_eq

private def box27031_0_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram257_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram257_left : Option (Grid 12) := box27031_0_gram257_leftRows.map Grid.ofRows
private theorem box27031_0_gram257_left_eq : splitChild? row27031Orientation.signs box27031_0_gram257_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram257_left := by decide +kernel

private def box27031_0_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram257_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram257_right : Option (Grid 12) := box27031_0_gram257_rightRows.map Grid.ofRows
private theorem box27031_0_gram257_right_eq : splitChild? row27031Orientation.signs box27031_0_gram257_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram257_right := by decide +kernel

private def box27031_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram257_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470))).map Grid.toRows)
private def box27031_0_gram258_run0 : Option (Grid 12) := box27031_0_gram258_run0Rows.map Grid.ofRows
private theorem box27031_0_gram258_run0_eq : (box27031_0_gram257_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470)) = box27031_0_gram258_run0 := by decide +kernel

private theorem box27031_0_gram258_run : box27031_0_gram257_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470) = box27031_0_gram258_run0 :=
  box27031_0_gram258_run0_eq

def box27031_0_gram258 : Tree 12 := .close 6 0x7240429792a7a97442a0a470
private theorem box27031_0_gram258_checked : box27031_0_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram257_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram258_run (by decide +kernel)

private def box27031_0_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram257_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_0_gram259_run0 : Option (Grid 12) := box27031_0_gram259_run0Rows.map Grid.ofRows
private theorem box27031_0_gram259_run0_eq : (box27031_0_gram257_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_0_gram259_run0 := by decide +kernel

private theorem box27031_0_gram259_run : box27031_0_gram257_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_0_gram259_run0 :=
  box27031_0_gram259_run0_eq

def box27031_0_gram259 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_0_gram259_checked : box27031_0_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram257_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram259_run (by decide +kernel)

def box27031_0_gram257 : Tree 12 := .split 3 0x90a79072a270 4 7 (-180338888924004) box27031_0_gram258 box27031_0_gram259
private theorem box27031_0_gram257_checked : box27031_0_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram256_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram257_run box27031_0_gram257_left_eq box27031_0_gram257_right_eq box27031_0_gram258_checked box27031_0_gram259_checked

private def box27031_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram256_right.bind (run row27031Orientation.signs 7 0x907232a0a3409174a470a2707140))).map Grid.toRows)
private def box27031_0_gram260_run0 : Option (Grid 12) := box27031_0_gram260_run0Rows.map Grid.ofRows
private theorem box27031_0_gram260_run0_eq : (box27031_0_gram256_right.bind (run row27031Orientation.signs 7 0x907232a0a3409174a470a2707140)) = box27031_0_gram260_run0 := by decide +kernel

private theorem box27031_0_gram260_run : box27031_0_gram256_right.bind (run row27031Orientation.signs 7 0x907232a0a3409174a470a2707140) = box27031_0_gram260_run0 :=
  box27031_0_gram260_run0_eq

private def box27031_0_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram260_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram260_left : Option (Grid 12) := box27031_0_gram260_leftRows.map Grid.ofRows
private theorem box27031_0_gram260_left_eq : splitChild? row27031Orientation.signs box27031_0_gram260_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram260_left := by decide +kernel

private def box27031_0_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram260_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram260_right : Option (Grid 12) := box27031_0_gram260_rightRows.map Grid.ofRows
private theorem box27031_0_gram260_right_eq : splitChild? row27031Orientation.signs box27031_0_gram260_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram260_right := by decide +kernel

private def box27031_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram260_left.bind (run row27031Orientation.signs 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140))).map Grid.toRows)
private def box27031_0_gram261_run0 : Option (Grid 12) := box27031_0_gram261_run0Rows.map Grid.ofRows
private theorem box27031_0_gram261_run0_eq : (box27031_0_gram260_left.bind (run row27031Orientation.signs 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140)) = box27031_0_gram261_run0 := by decide +kernel

private theorem box27031_0_gram261_run : box27031_0_gram260_left.bind (run row27031Orientation.signs 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140) = box27031_0_gram261_run0 :=
  box27031_0_gram261_run0_eq

def box27031_0_gram261 : Tree 12 := .close 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140
private theorem box27031_0_gram261_checked : box27031_0_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram260_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram261_run (by decide +kernel)

private def box27031_0_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram260_right.bind (run row27031Orientation.signs 12 0x904393729072934192a092a790a4a9749174907173407140))).map Grid.toRows)
private def box27031_0_gram262_run0 : Option (Grid 12) := box27031_0_gram262_run0Rows.map Grid.ofRows
private theorem box27031_0_gram262_run0_eq : (box27031_0_gram260_right.bind (run row27031Orientation.signs 12 0x904393729072934192a092a790a4a9749174907173407140)) = box27031_0_gram262_run0 := by decide +kernel

private theorem box27031_0_gram262_run : box27031_0_gram260_right.bind (run row27031Orientation.signs 12 0x904393729072934192a092a790a4a9749174907173407140) = box27031_0_gram262_run0 :=
  box27031_0_gram262_run0_eq

def box27031_0_gram262 : Tree 12 := .close 12 0x904393729072934192a092a790a4a9749174907173407140
private theorem box27031_0_gram262_checked : box27031_0_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram260_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram262_run (by decide +kernel)

def box27031_0_gram260 : Tree 12 := .split 7 0x907232a0a3409174a470a2707140 4 7 (-180338888924004) box27031_0_gram261 box27031_0_gram262
private theorem box27031_0_gram260_checked : box27031_0_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram256_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram260_run box27031_0_gram260_left_eq box27031_0_gram260_right_eq box27031_0_gram261_checked box27031_0_gram262_checked

def box27031_0_gram256 : Tree 12 := .split 1 0xa430 0 7 (132702028681120) box27031_0_gram257 box27031_0_gram260
private theorem box27031_0_gram256_checked : box27031_0_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram248_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram256_run box27031_0_gram256_left_eq box27031_0_gram256_right_eq box27031_0_gram257_checked box27031_0_gram260_checked

def box27031_0_gram248 : Tree 12 := .split 2 0xa4977194 0 10 (-36565224289844) box27031_0_gram249 box27031_0_gram256
private theorem box27031_0_gram248_checked : box27031_0_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram248_run box27031_0_gram248_left_eq box27031_0_gram248_right_eq box27031_0_gram249_checked box27031_0_gram256_checked

private theorem box27031_0_gram263_run : box27031_0_gram247_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram247_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram247_right

private def box27031_0_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram247_right 0 0 0 10 (-36565224289844) false).map Grid.toRows)
private def box27031_0_gram263_left : Option (Grid 12) := box27031_0_gram263_leftRows.map Grid.ofRows
private theorem box27031_0_gram263_left_eq : splitChild? row27031Orientation.signs box27031_0_gram247_right 0 0 0 10 (-36565224289844) false = box27031_0_gram263_left := by decide +kernel

private def box27031_0_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram247_right 0 0 0 10 (-36565224289844) true).map Grid.toRows)
private def box27031_0_gram263_right : Option (Grid 12) := box27031_0_gram263_rightRows.map Grid.ofRows
private theorem box27031_0_gram263_right_eq : splitChild? row27031Orientation.signs box27031_0_gram247_right 0 0 0 10 (-36565224289844) true = box27031_0_gram263_right := by decide +kernel

private def box27031_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram263_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram264_run0 : Option (Grid 12) := box27031_0_gram264_run0Rows.map Grid.ofRows
private theorem box27031_0_gram264_run0_eq : (box27031_0_gram263_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram264_run0 := by decide +kernel

private theorem box27031_0_gram264_run : box27031_0_gram263_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram264_run0 :=
  box27031_0_gram264_run0_eq

private def box27031_0_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram264_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram264_left : Option (Grid 12) := box27031_0_gram264_leftRows.map Grid.ofRows
private theorem box27031_0_gram264_left_eq : splitChild? row27031Orientation.signs box27031_0_gram264_run0 0 0 0 7 (132702028681120) false = box27031_0_gram264_left := by decide +kernel

private def box27031_0_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram264_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram264_right : Option (Grid 12) := box27031_0_gram264_rightRows.map Grid.ofRows
private theorem box27031_0_gram264_right_eq : splitChild? row27031Orientation.signs box27031_0_gram264_run0 0 0 0 7 (132702028681120) true = box27031_0_gram264_right := by decide +kernel

private def box27031_0_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram264_left.bind (run row27031Orientation.signs 15 0xa971a940a1407140713090a7a4979174a94242a0a470a270734071407130))).map Grid.toRows)
private def box27031_0_gram265_run0 : Option (Grid 12) := box27031_0_gram265_run0Rows.map Grid.ofRows
private theorem box27031_0_gram265_run0_eq : (box27031_0_gram264_left.bind (run row27031Orientation.signs 15 0xa971a940a1407140713090a7a4979174a94242a0a470a270734071407130)) = box27031_0_gram265_run0 := by decide +kernel

private theorem box27031_0_gram265_run : box27031_0_gram264_left.bind (run row27031Orientation.signs 15 0xa971a940a1407140713090a7a4979174a94242a0a470a270734071407130) = box27031_0_gram265_run0 :=
  box27031_0_gram265_run0_eq

def box27031_0_gram265 : Tree 12 := .close 15 0xa971a940a1407140713090a7a4979174a94242a0a470a270734071407130
private theorem box27031_0_gram265_checked : box27031_0_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram264_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram265_run (by decide +kernel)

private def box27031_0_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram264_right.bind (run row27031Orientation.signs 18 0xa0949074907292a1a9719071a1402140917442a0a4707140a4307130a370a27073407320))).map Grid.toRows)
private def box27031_0_gram266_run0 : Option (Grid 12) := box27031_0_gram266_run0Rows.map Grid.ofRows
private theorem box27031_0_gram266_run0_eq : (box27031_0_gram264_right.bind (run row27031Orientation.signs 18 0xa0949074907292a1a9719071a1402140917442a0a4707140a4307130a370a27073407320)) = box27031_0_gram266_run0 := by decide +kernel

private theorem box27031_0_gram266_run : box27031_0_gram264_right.bind (run row27031Orientation.signs 18 0xa0949074907292a1a9719071a1402140917442a0a4707140a4307130a370a27073407320) = box27031_0_gram266_run0 :=
  box27031_0_gram266_run0_eq

def box27031_0_gram266 : Tree 12 := .close 18 0xa0949074907292a1a9719071a1402140917442a0a4707140a4307130a370a27073407320
private theorem box27031_0_gram266_checked : box27031_0_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram264_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram266_run (by decide +kernel)

def box27031_0_gram264 : Tree 12 := .split 1 0xa430 0 7 (132702028681120) box27031_0_gram265 box27031_0_gram266
private theorem box27031_0_gram264_checked : box27031_0_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram263_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram264_run box27031_0_gram264_left_eq box27031_0_gram264_right_eq box27031_0_gram265_checked box27031_0_gram266_checked

private def box27031_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram263_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram267_run0 : Option (Grid 12) := box27031_0_gram267_run0Rows.map Grid.ofRows
private theorem box27031_0_gram267_run0_eq : (box27031_0_gram263_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram267_run0 := by decide +kernel

private theorem box27031_0_gram267_run : box27031_0_gram263_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram267_run0 :=
  box27031_0_gram267_run0_eq

private def box27031_0_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram267_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram267_left : Option (Grid 12) := box27031_0_gram267_leftRows.map Grid.ofRows
private theorem box27031_0_gram267_left_eq : splitChild? row27031Orientation.signs box27031_0_gram267_run0 0 0 0 7 (132702028681120) false = box27031_0_gram267_left := by decide +kernel

private def box27031_0_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram267_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram267_right : Option (Grid 12) := box27031_0_gram267_rightRows.map Grid.ofRows
private theorem box27031_0_gram267_right_eq : splitChild? row27031Orientation.signs box27031_0_gram267_run0 0 0 0 7 (132702028681120) true = box27031_0_gram267_right := by decide +kernel

private def box27031_0_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram267_left.bind (run row27031Orientation.signs 9 0xa97474a0a94090a7a497a94242a0a470a270))).map Grid.toRows)
private def box27031_0_gram268_run0 : Option (Grid 12) := box27031_0_gram268_run0Rows.map Grid.ofRows
private theorem box27031_0_gram268_run0_eq : (box27031_0_gram267_left.bind (run row27031Orientation.signs 9 0xa97474a0a94090a7a497a94242a0a470a270)) = box27031_0_gram268_run0 := by decide +kernel

private theorem box27031_0_gram268_run : box27031_0_gram267_left.bind (run row27031Orientation.signs 9 0xa97474a0a94090a7a497a94242a0a470a270) = box27031_0_gram268_run0 :=
  box27031_0_gram268_run0_eq

def box27031_0_gram268 : Tree 12 := .close 9 0xa97474a0a94090a7a497a94242a0a470a270
private theorem box27031_0_gram268_checked : box27031_0_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram267_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram268_run (by decide +kernel)

private def box27031_0_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram267_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1309174a340a1402140713042a0a470a27073407320))).map Grid.toRows)
private def box27031_0_gram269_run0 : Option (Grid 12) := box27031_0_gram269_run0Rows.map Grid.ofRows
private theorem box27031_0_gram269_run0_eq : (box27031_0_gram267_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1309174a340a1402140713042a0a470a27073407320)) = box27031_0_gram269_run0 := by decide +kernel

private theorem box27031_0_gram269_run : box27031_0_gram267_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1309174a340a1402140713042a0a470a27073407320) = box27031_0_gram269_run0 :=
  box27031_0_gram269_run0_eq

def box27031_0_gram269 : Tree 12 := .close 14 0x429792a1a971a1309174a340a1402140713042a0a470a27073407320
private theorem box27031_0_gram269_checked : box27031_0_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram267_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram269_run (by decide +kernel)

def box27031_0_gram267 : Tree 12 := .split 1 0xa430 0 7 (132702028681120) box27031_0_gram268 box27031_0_gram269
private theorem box27031_0_gram267_checked : box27031_0_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram263_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram267_run box27031_0_gram267_left_eq box27031_0_gram267_right_eq box27031_0_gram268_checked box27031_0_gram269_checked

def box27031_0_gram263 : Tree 12 := .split 0 0x0 0 10 (-36565224289844) box27031_0_gram264 box27031_0_gram267
private theorem box27031_0_gram263_checked : box27031_0_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram247_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram263_run box27031_0_gram263_left_eq box27031_0_gram263_right_eq box27031_0_gram264_checked box27031_0_gram267_checked

def box27031_0_gram247 : Tree 12 := .split 1 0x7340 4 7 (-156520458802562) box27031_0_gram248 box27031_0_gram263
private theorem box27031_0_gram247_checked : box27031_0_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram246_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram247_run box27031_0_gram247_left_eq box27031_0_gram247_right_eq box27031_0_gram248_checked box27031_0_gram263_checked

private def box27031_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram246_right.bind (run row27031Orientation.signs 2 0xa0727320))).map Grid.toRows)
private def box27031_0_gram270_run0 : Option (Grid 12) := box27031_0_gram270_run0Rows.map Grid.ofRows
private theorem box27031_0_gram270_run0_eq : (box27031_0_gram246_right.bind (run row27031Orientation.signs 2 0xa0727320)) = box27031_0_gram270_run0 := by decide +kernel

private theorem box27031_0_gram270_run : box27031_0_gram246_right.bind (run row27031Orientation.signs 2 0xa0727320) = box27031_0_gram270_run0 :=
  box27031_0_gram270_run0_eq

private def box27031_0_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram270_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram270_left : Option (Grid 12) := box27031_0_gram270_leftRows.map Grid.ofRows
private theorem box27031_0_gram270_left_eq : splitChild? row27031Orientation.signs box27031_0_gram270_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram270_left := by decide +kernel

private def box27031_0_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram270_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram270_right : Option (Grid 12) := box27031_0_gram270_rightRows.map Grid.ofRows
private theorem box27031_0_gram270_right_eq : splitChild? row27031Orientation.signs box27031_0_gram270_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram270_right := by decide +kernel

private def box27031_0_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram270_left.bind (run row27031Orientation.signs 22 0xa27370a232a0a4707340a27370a2a07232a0a340a273a072a4703270734070a2a273a3407194a47032707340))).map Grid.toRows)
private def box27031_0_gram271_run0 : Option (Grid 12) := box27031_0_gram271_run0Rows.map Grid.ofRows
private theorem box27031_0_gram271_run0_eq : (box27031_0_gram270_left.bind (run row27031Orientation.signs 22 0xa27370a232a0a4707340a27370a2a07232a0a340a273a072a4703270734070a2a273a3407194a47032707340)) = box27031_0_gram271_run0 := by decide +kernel

private theorem box27031_0_gram271_run : box27031_0_gram270_left.bind (run row27031Orientation.signs 22 0xa27370a232a0a4707340a27370a2a07232a0a340a273a072a4703270734070a2a273a3407194a47032707340) = box27031_0_gram271_run0 :=
  box27031_0_gram271_run0_eq

private def box27031_0_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram271_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram271_left : Option (Grid 12) := box27031_0_gram271_leftRows.map Grid.ofRows
private theorem box27031_0_gram271_left_eq : splitChild? row27031Orientation.signs box27031_0_gram271_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram271_left := by decide +kernel

private def box27031_0_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram271_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram271_right : Option (Grid 12) := box27031_0_gram271_rightRows.map Grid.ofRows
private theorem box27031_0_gram271_right_eq : splitChild? row27031Orientation.signs box27031_0_gram271_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram271_right := by decide +kernel

private def box27031_0_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram271_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_0_gram272_run0 : Option (Grid 12) := box27031_0_gram272_run0Rows.map Grid.ofRows
private theorem box27031_0_gram272_run0_eq : (box27031_0_gram271_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_0_gram272_run0 := by decide +kernel

private theorem box27031_0_gram272_run : box27031_0_gram271_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_0_gram272_run0 :=
  box27031_0_gram272_run0_eq

def box27031_0_gram272 : Tree 12 := .close 1 0x7043
private theorem box27031_0_gram272_checked : box27031_0_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram271_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram272_run (by decide +kernel)

private def box27031_0_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram271_right.bind (run row27031Orientation.signs 25 0x42104297219792a3a273a971934142a032a0a34073407140a430a130213042979174a27370a2a07232a0a470a34073407140))).map Grid.toRows)
private def box27031_0_gram273_run0 : Option (Grid 12) := box27031_0_gram273_run0Rows.map Grid.ofRows
private theorem box27031_0_gram273_run0_eq : (box27031_0_gram271_right.bind (run row27031Orientation.signs 25 0x42104297219792a3a273a971934142a032a0a34073407140a430a130213042979174a27370a2a07232a0a470a34073407140)) = box27031_0_gram273_run0 := by decide +kernel

private theorem box27031_0_gram273_run : box27031_0_gram271_right.bind (run row27031Orientation.signs 25 0x42104297219792a3a273a971934142a032a0a34073407140a430a130213042979174a27370a2a07232a0a470a34073407140) = box27031_0_gram273_run0 :=
  box27031_0_gram273_run0_eq

def box27031_0_gram273 : Tree 12 := .close 25 0x42104297219792a3a273a971934142a032a0a34073407140a430a130213042979174a27370a2a07232a0a470a34073407140
private theorem box27031_0_gram273_checked : box27031_0_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram271_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram273_run (by decide +kernel)

def box27031_0_gram271 : Tree 12 := .split 22 0xa27370a232a0a4707340a27370a2a07232a0a340a273a072a4703270734070a2a273a3407194a47032707340 4 7 (-180338888924004) box27031_0_gram272 box27031_0_gram273
private theorem box27031_0_gram271_checked : box27031_0_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram270_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram271_run box27031_0_gram271_left_eq box27031_0_gram271_right_eq box27031_0_gram272_checked box27031_0_gram273_checked

private theorem box27031_0_gram274_run : box27031_0_gram270_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram270_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram270_right

private def box27031_0_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram270_right 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram274_left : Option (Grid 12) := box27031_0_gram274_leftRows.map Grid.ofRows
private theorem box27031_0_gram274_left_eq : splitChild? row27031Orientation.signs box27031_0_gram270_right 0 0 0 7 (180338888924004) false = box27031_0_gram274_left := by decide +kernel

private def box27031_0_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram270_right 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram274_right : Option (Grid 12) := box27031_0_gram274_rightRows.map Grid.ofRows
private theorem box27031_0_gram274_right_eq : splitChild? row27031Orientation.signs box27031_0_gram270_right 0 0 0 7 (180338888924004) true = box27031_0_gram274_right := by decide +kernel

private def box27031_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram274_left.bind (run row27031Orientation.signs 6 0x42a0a2704230713032707340))).map Grid.toRows)
private def box27031_0_gram275_run0 : Option (Grid 12) := box27031_0_gram275_run0Rows.map Grid.ofRows
private theorem box27031_0_gram275_run0_eq : (box27031_0_gram274_left.bind (run row27031Orientation.signs 6 0x42a0a2704230713032707340)) = box27031_0_gram275_run0 := by decide +kernel

private theorem box27031_0_gram275_run : box27031_0_gram274_left.bind (run row27031Orientation.signs 6 0x42a0a2704230713032707340) = box27031_0_gram275_run0 :=
  box27031_0_gram275_run0_eq

private def box27031_0_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram275_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram275_left : Option (Grid 12) := box27031_0_gram275_leftRows.map Grid.ofRows
private theorem box27031_0_gram275_left_eq : splitChild? row27031Orientation.signs box27031_0_gram275_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram275_left := by decide +kernel

private def box27031_0_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram275_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram275_right : Option (Grid 12) := box27031_0_gram275_rightRows.map Grid.ofRows
private theorem box27031_0_gram275_right_eq : splitChild? row27031Orientation.signs box27031_0_gram275_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram275_right := by decide +kernel

private def box27031_0_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram275_left.bind (run row27031Orientation.signs 12 0x742042979231917493412130719491744270327073407140))).map Grid.toRows)
private def box27031_0_gram276_run0 : Option (Grid 12) := box27031_0_gram276_run0Rows.map Grid.ofRows
private theorem box27031_0_gram276_run0_eq : (box27031_0_gram275_left.bind (run row27031Orientation.signs 12 0x742042979231917493412130719491744270327073407140)) = box27031_0_gram276_run0 := by decide +kernel

private theorem box27031_0_gram276_run : box27031_0_gram275_left.bind (run row27031Orientation.signs 12 0x742042979231917493412130719491744270327073407140) = box27031_0_gram276_run0 :=
  box27031_0_gram276_run0_eq

def box27031_0_gram276 : Tree 12 := .close 12 0x742042979231917493412130719491744270327073407140
private theorem box27031_0_gram276_checked : box27031_0_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram275_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram276_run (by decide +kernel)

private def box27031_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram275_right.bind (run row27031Orientation.signs 8 0x42979231213093749174427032707340))).map Grid.toRows)
private def box27031_0_gram277_run0 : Option (Grid 12) := box27031_0_gram277_run0Rows.map Grid.ofRows
private theorem box27031_0_gram277_run0_eq : (box27031_0_gram275_right.bind (run row27031Orientation.signs 8 0x42979231213093749174427032707340)) = box27031_0_gram277_run0 := by decide +kernel

private theorem box27031_0_gram277_run : box27031_0_gram275_right.bind (run row27031Orientation.signs 8 0x42979231213093749174427032707340) = box27031_0_gram277_run0 :=
  box27031_0_gram277_run0_eq

def box27031_0_gram277 : Tree 12 := .close 8 0x42979231213093749174427032707340
private theorem box27031_0_gram277_checked : box27031_0_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram275_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram277_run (by decide +kernel)

def box27031_0_gram275 : Tree 12 := .split 6 0x42a0a2704230713032707340 4 7 (-132702028681120) box27031_0_gram276 box27031_0_gram277
private theorem box27031_0_gram275_checked : box27031_0_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram274_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram275_run box27031_0_gram275_left_eq box27031_0_gram275_right_eq box27031_0_gram276_checked box27031_0_gram277_checked

private def box27031_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram274_right.bind (run row27031Orientation.signs 26 0xa430a420a3204297a07292a1a97132a0a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320))).map Grid.toRows)
private def box27031_0_gram278_run0 : Option (Grid 12) := box27031_0_gram278_run0Rows.map Grid.ofRows
private theorem box27031_0_gram278_run0_eq : (box27031_0_gram274_right.bind (run row27031Orientation.signs 26 0xa430a420a3204297a07292a1a97132a0a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320)) = box27031_0_gram278_run0 := by decide +kernel

private theorem box27031_0_gram278_run : box27031_0_gram274_right.bind (run row27031Orientation.signs 26 0xa430a420a3204297a07292a1a97132a0a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320) = box27031_0_gram278_run0 :=
  box27031_0_gram278_run0_eq

def box27031_0_gram278 : Tree 12 := .close 26 0xa430a420a3204297a07292a1a97132a0a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320
private theorem box27031_0_gram278_checked : box27031_0_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram274_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram278_run (by decide +kernel)

def box27031_0_gram274 : Tree 12 := .split 0 0x0 0 7 (180338888924004) box27031_0_gram275 box27031_0_gram278
private theorem box27031_0_gram274_checked : box27031_0_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram270_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram274_run box27031_0_gram274_left_eq box27031_0_gram274_right_eq box27031_0_gram275_checked box27031_0_gram278_checked

def box27031_0_gram270 : Tree 12 := .split 2 0xa0727320 4 7 (-156520458802562) box27031_0_gram271 box27031_0_gram274
private theorem box27031_0_gram270_checked : box27031_0_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram246_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram270_run box27031_0_gram270_left_eq box27031_0_gram270_right_eq box27031_0_gram271_checked box27031_0_gram274_checked

def box27031_0_gram246 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box27031_0_gram247 box27031_0_gram270
private theorem box27031_0_gram246_checked : box27031_0_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram206_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram246_run box27031_0_gram246_left_eq box27031_0_gram246_right_eq box27031_0_gram247_checked box27031_0_gram270_checked

def box27031_0_gram206 : Tree 12 := .split 2 0xa4977194 0 10 (-60506952112073) box27031_0_gram207 box27031_0_gram246
theorem box27031_0_gram206_checked : box27031_0_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram205_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram206_run box27031_0_gram206_left_eq box27031_0_gram206_right_eq box27031_0_gram207_checked box27031_0_gram246_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
