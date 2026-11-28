module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12157_15_start : Option (Grid 12) := box12157_15_startRows.map Grid.ofRows
private theorem box12157_15_start_eq : (some (angleStart row12157Pattern row12157Cuts (209329421742506, 209698857649439))) = box12157_15_start := by decide +kernel

private def box12157_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_start.bind (run row12157Orientation.signs 32 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6b9a697a6b4a693a6a896b5969576b276a375506221303210a7b9a6b986b9b6a9a9b697b6b9a697a695a621303210a7b9a6b964b9b6a9b9a697a6b2964285a964))).map Grid.toRows)
private def box12157_15_gram0_run0 : Option (Grid 12) := box12157_15_gram0_run0Rows.map Grid.ofRows
private theorem box12157_15_gram0_run0_eq : (box12157_15_start.bind (run row12157Orientation.signs 32 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6b9a697a6b4a693a6a896b5969576b276a375506221303210a7b9a6b986b9b6a9a9b697b6b9a697a695a621303210a7b9a6b964b9b6a9b9a697a6b2964285a964)) = box12157_15_gram0_run0 := by decide +kernel

private def box12157_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_gram0_run0.bind (run row12157Orientation.signs 13 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6))).map Grid.toRows)
private def box12157_15_gram0_run32 : Option (Grid 12) := box12157_15_gram0_run32Rows.map Grid.ofRows
private theorem box12157_15_gram0_run32_eq : (box12157_15_gram0_run0.bind (run row12157Orientation.signs 13 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6)) = box12157_15_gram0_run32 := by decide +kernel

private theorem box12157_15_gram0_run : box12157_15_start.bind (run row12157Orientation.signs 45 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6b9a697a6b4a693a6a896b5969576b276a375506221303210a7b9a6b986b9b6a9a9b697b6b9a697a695a621303210a7b9a6b964b9b6a9b9a697a6b2964285a964) = box12157_15_gram0_run32 :=
  run_from_eq row12157Orientation.signs 32 13 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6b9a697a6b4a693a6a896b5969576b276a375506221303210a7b9a6b986b9b6a9a9b697b6b9a697a695a621303210a7b9a6b964b9b6a9b9a697a6b2964285a964 box12157_15_gram0_run0_eq (box12157_15_gram0_run32_eq)

private def box12157_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_15_gram0_run32 0 0 5 11 (-120700322960743) false).map Grid.toRows)
private def box12157_15_gram0_left : Option (Grid 12) := box12157_15_gram0_leftRows.map Grid.ofRows
private theorem box12157_15_gram0_left_eq : splitChild? row12157Orientation.signs box12157_15_gram0_run32 0 0 5 11 (-120700322960743) false = box12157_15_gram0_left := by decide +kernel

private def box12157_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_15_gram0_run32 0 0 5 11 (-120700322960743) true).map Grid.toRows)
private def box12157_15_gram0_right : Option (Grid 12) := box12157_15_gram0_rightRows.map Grid.ofRows
private theorem box12157_15_gram0_right_eq : splitChild? row12157Orientation.signs box12157_15_gram0_run32 0 0 5 11 (-120700322960743) true = box12157_15_gram0_right := by decide +kernel

private def box12157_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_gram0_left.bind (run row12157Orientation.signs 32 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a5437595ba53b8a3b774a6b596a375817395baa7b987b964b995b697a6b4a693a6b596b375a375))).map Grid.toRows)
private def box12157_15_gram1_run0 : Option (Grid 12) := box12157_15_gram1_run0Rows.map Grid.ofRows
private theorem box12157_15_gram1_run0_eq : (box12157_15_gram0_left.bind (run row12157Orientation.signs 32 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a5437595ba53b8a3b774a6b596a375817395baa7b987b964b995b697a6b4a693a6b596b375a375)) = box12157_15_gram1_run0 := by decide +kernel

private def box12157_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_gram1_run0.bind (run row12157Orientation.signs 29 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596))).map Grid.toRows)
private def box12157_15_gram1_run32 : Option (Grid 12) := box12157_15_gram1_run32Rows.map Grid.ofRows
private theorem box12157_15_gram1_run32_eq : (box12157_15_gram1_run0.bind (run row12157Orientation.signs 29 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596)) = box12157_15_gram1_run32 := by decide +kernel

private theorem box12157_15_gram1_run : box12157_15_gram0_left.bind (run row12157Orientation.signs 61 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a5437595ba53b8a3b774a6b596a375817395baa7b987b964b995b697a6b4a693a6b596b375a375) = box12157_15_gram1_run32 :=
  run_from_eq row12157Orientation.signs 32 29 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a5437595ba53b8a3b774a6b596a375817395baa7b987b964b995b697a6b4a693a6b596b375a375 box12157_15_gram1_run0_eq (box12157_15_gram1_run32_eq)

private def box12157_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_15_gram1_run32 0 0 5 11 (-144249447655682) false).map Grid.toRows)
private def box12157_15_gram1_left : Option (Grid 12) := box12157_15_gram1_leftRows.map Grid.ofRows
private theorem box12157_15_gram1_left_eq : splitChild? row12157Orientation.signs box12157_15_gram1_run32 0 0 5 11 (-144249447655682) false = box12157_15_gram1_left := by decide +kernel

private def box12157_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_15_gram1_run32 0 0 5 11 (-144249447655682) true).map Grid.toRows)
private def box12157_15_gram1_right : Option (Grid 12) := box12157_15_gram1_rightRows.map Grid.ofRows
private theorem box12157_15_gram1_right_eq : splitChild? row12157Orientation.signs box12157_15_gram1_run32 0 0 5 11 (-144249447655682) true = box12157_15_gram1_right := by decide +kernel

private def box12157_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_gram1_left.bind (run row12157Orientation.signs 29 0x32414321213032b842b6b3a5b2a5a295a36592658265635232412130321086a9a3b853b832b895b642b6b596a8b586b5b295b375b26521303210))).map Grid.toRows)
private def box12157_15_gram2_run0 : Option (Grid 12) := box12157_15_gram2_run0Rows.map Grid.ofRows
private theorem box12157_15_gram2_run0_eq : (box12157_15_gram1_left.bind (run row12157Orientation.signs 29 0x32414321213032b842b6b3a5b2a5a295a36592658265635232412130321086a9a3b853b832b895b642b6b596a8b586b5b295b375b26521303210)) = box12157_15_gram2_run0 := by decide +kernel

private theorem box12157_15_gram2_run : box12157_15_gram1_left.bind (run row12157Orientation.signs 29 0x32414321213032b842b6b3a5b2a5a295a36592658265635232412130321086a9a3b853b832b895b642b6b596a8b586b5b295b375b26521303210) = box12157_15_gram2_run0 :=
  box12157_15_gram2_run0_eq

def box12157_15_gram2 : Tree 12 := .close 29 0x32414321213032b842b6b3a5b2a5a295a36592658265635232412130321086a9a3b853b832b895b642b6b596a8b586b5b295b375b26521303210
private theorem box12157_15_gram2_checked : box12157_15_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_15_gram2_run (by decide +kernel)

private def box12157_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_gram1_right.bind (run row12157Orientation.signs 28 0x321021b9329593659265b16461a3b183816391b261b2b3626352324161302130321095ba86a963a9a3b8329842b6a8b593b5b295b265b173))).map Grid.toRows)
private def box12157_15_gram3_run0 : Option (Grid 12) := box12157_15_gram3_run0Rows.map Grid.ofRows
private theorem box12157_15_gram3_run0_eq : (box12157_15_gram1_right.bind (run row12157Orientation.signs 28 0x321021b9329593659265b16461a3b183816391b261b2b3626352324161302130321095ba86a963a9a3b8329842b6a8b593b5b295b265b173)) = box12157_15_gram3_run0 := by decide +kernel

private theorem box12157_15_gram3_run : box12157_15_gram1_right.bind (run row12157Orientation.signs 28 0x321021b9329593659265b16461a3b183816391b261b2b3626352324161302130321095ba86a963a9a3b8329842b6a8b593b5b295b265b173) = box12157_15_gram3_run0 :=
  box12157_15_gram3_run0_eq

def box12157_15_gram3 : Tree 12 := .close 28 0x321021b9329593659265b16461a3b183816391b261b2b3626352324161302130321095ba86a963a9a3b8329842b6a8b593b5b295b265b173
private theorem box12157_15_gram3_checked : box12157_15_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_15_gram3_run (by decide +kernel)

def box12157_15_gram1 : Tree 12 := .split 61 0x95bab59632959385b1832130321095ba53b8b596b3a5329593852130321095ba53b8b596213095bab596b3a53295938595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a595ba53b8b59695bab596b3a5437595ba53b8a3b774a6b596a375817395baa7b987b964b995b697a6b4a693a6b596b375a375 5 11 (-144249447655682) box12157_15_gram2 box12157_15_gram3
private theorem box12157_15_gram1_checked : box12157_15_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_15_gram1_run box12157_15_gram1_left_eq box12157_15_gram1_right_eq box12157_15_gram2_checked box12157_15_gram3_checked

private def box12157_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_15_gram0_right.bind (run row12157Orientation.signs 21 0x329893a693b5926582653241213095ba86a9b5a995b8a398329842b6b4a693a6a8b593b5b395b295a375))).map Grid.toRows)
private def box12157_15_gram4_run0 : Option (Grid 12) := box12157_15_gram4_run0Rows.map Grid.ofRows
private theorem box12157_15_gram4_run0_eq : (box12157_15_gram0_right.bind (run row12157Orientation.signs 21 0x329893a693b5926582653241213095ba86a9b5a995b8a398329842b6b4a693a6a8b593b5b395b295a375)) = box12157_15_gram4_run0 := by decide +kernel

private theorem box12157_15_gram4_run : box12157_15_gram0_right.bind (run row12157Orientation.signs 21 0x329893a693b5926582653241213095ba86a9b5a995b8a398329842b6b4a693a6a8b593b5b395b295a375) = box12157_15_gram4_run0 :=
  box12157_15_gram4_run0_eq

def box12157_15_gram4 : Tree 12 := .close 21 0x329893a693b5926582653241213095ba86a9b5a995b8a398329842b6b4a693a6a8b593b5b395b295a375
private theorem box12157_15_gram4_checked : box12157_15_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_15_gram4_run (by decide +kernel)

def box12157_15_gram0 : Tree 12 := .split 45 0xa9b6a7b6a2656052321095baa7b964b9b6a9b5a9b4a964a9a9b6b9a697a6b4a693a6a896b5969576b276a375506221303210a7b9a6b986b9b6a9a9b697b6b9a697a695a621303210a7b9a6b964b9b6a9b9a697a6b2964285a964 5 11 (-120700322960743) box12157_15_gram1 box12157_15_gram4
private theorem box12157_15_gram0_checked : box12157_15_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_15_start = true :=
  Tree.checkToFrom_split_eq box12157_15_gram0_run box12157_15_gram0_left_eq box12157_15_gram0_right_eq box12157_15_gram1_checked box12157_15_gram4_checked

def box12157_15 : CoherenceTree 12 := .box box12157_15_gram0

theorem box12157_15_checked : box12157_15.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12157_15_gram0)
    box12157_15_start_eq box12157_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
