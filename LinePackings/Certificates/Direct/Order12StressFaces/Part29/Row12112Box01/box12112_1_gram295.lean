module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_1_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram247_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_1_gram295_run0 : Option (Grid 12) := box12112_1_gram295_run0Rows.map Grid.ofRows
private theorem box12112_1_gram295_run0_eq : (box12112_1_gram247_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_1_gram295_run0 := by decide +kernel

private theorem box12112_1_gram295_run : box12112_1_gram247_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_1_gram295_run0 :=
  box12112_1_gram295_run0_eq

private def box12112_1_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram295_run0 0 0 2 8 (-156654255211450) false).map Grid.toRows)
private def box12112_1_gram295_left : Option (Grid 12) := box12112_1_gram295_leftRows.map Grid.ofRows
private theorem box12112_1_gram295_left_eq : splitChild? row12112Orientation.signs box12112_1_gram295_run0 0 0 2 8 (-156654255211450) false = box12112_1_gram295_left := by decide +kernel

private def box12112_1_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram295_run0 0 0 2 8 (-156654255211450) true).map Grid.toRows)
private def box12112_1_gram295_right : Option (Grid 12) := box12112_1_gram295_rightRows.map Grid.ofRows
private theorem box12112_1_gram295_right_eq : splitChild? row12112Orientation.signs box12112_1_gram295_run0 0 0 2 8 (-156654255211450) true = box12112_1_gram295_right := by decide +kernel

private def box12112_1_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram295_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_1_gram296_run0 : Option (Grid 12) := box12112_1_gram296_run0Rows.map Grid.ofRows
private theorem box12112_1_gram296_run0_eq : (box12112_1_gram295_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_1_gram296_run0 := by decide +kernel

private theorem box12112_1_gram296_run : box12112_1_gram295_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_1_gram296_run0 :=
  box12112_1_gram296_run0_eq

private def box12112_1_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram296_run0 0 0 2 3 (45718393557831) false).map Grid.toRows)
private def box12112_1_gram296_left : Option (Grid 12) := box12112_1_gram296_leftRows.map Grid.ofRows
private theorem box12112_1_gram296_left_eq : splitChild? row12112Orientation.signs box12112_1_gram296_run0 0 0 2 3 (45718393557831) false = box12112_1_gram296_left := by decide +kernel

private def box12112_1_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram296_run0 0 0 2 3 (45718393557831) true).map Grid.toRows)
private def box12112_1_gram296_right : Option (Grid 12) := box12112_1_gram296_rightRows.map Grid.ofRows
private theorem box12112_1_gram296_right_eq : splitChild? row12112Orientation.signs box12112_1_gram296_run0 0 0 2 3 (45718393557831) true = box12112_1_gram296_right := by decide +kernel

private def box12112_1_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram296_left.bind (run row12112Orientation.signs 12 0xb387b873b263b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_1_gram297_run0 : Option (Grid 12) := box12112_1_gram297_run0Rows.map Grid.ofRows
private theorem box12112_1_gram297_run0_eq : (box12112_1_gram296_left.bind (run row12112Orientation.signs 12 0xb387b873b263b362b387b873b263b387b873b362b2632130)) = box12112_1_gram297_run0 := by decide +kernel

private theorem box12112_1_gram297_run : box12112_1_gram296_left.bind (run row12112Orientation.signs 12 0xb387b873b263b362b387b873b263b387b873b362b2632130) = box12112_1_gram297_run0 :=
  box12112_1_gram297_run0_eq

private def box12112_1_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram297_run0 0 0 3 6 (82722108124927) false).map Grid.toRows)
private def box12112_1_gram297_left : Option (Grid 12) := box12112_1_gram297_leftRows.map Grid.ofRows
private theorem box12112_1_gram297_left_eq : splitChild? row12112Orientation.signs box12112_1_gram297_run0 0 0 3 6 (82722108124927) false = box12112_1_gram297_left := by decide +kernel

private def box12112_1_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram297_run0 0 0 3 6 (82722108124927) true).map Grid.toRows)
private def box12112_1_gram297_right : Option (Grid 12) := box12112_1_gram297_rightRows.map Grid.ofRows
private theorem box12112_1_gram297_right_eq : splitChild? row12112Orientation.signs box12112_1_gram297_run0 0 0 3 6 (82722108124927) true = box12112_1_gram297_right := by decide +kernel

private def box12112_1_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram297_left.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_1_gram298_run0 : Option (Grid 12) := box12112_1_gram298_run0Rows.map Grid.ofRows
private theorem box12112_1_gram298_run0_eq : (box12112_1_gram297_left.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_1_gram298_run0 := by decide +kernel

private theorem box12112_1_gram298_run : box12112_1_gram297_left.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_1_gram298_run0 :=
  box12112_1_gram298_run0_eq

private def box12112_1_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram298_run0 0 0 2 8 (-180405787128448) false).map Grid.toRows)
private def box12112_1_gram298_left : Option (Grid 12) := box12112_1_gram298_leftRows.map Grid.ofRows
private theorem box12112_1_gram298_left_eq : splitChild? row12112Orientation.signs box12112_1_gram298_run0 0 0 2 8 (-180405787128448) false = box12112_1_gram298_left := by decide +kernel

private def box12112_1_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram298_run0 0 0 2 8 (-180405787128448) true).map Grid.toRows)
private def box12112_1_gram298_right : Option (Grid 12) := box12112_1_gram298_rightRows.map Grid.ofRows
private theorem box12112_1_gram298_right_eq : splitChild? row12112Orientation.signs box12112_1_gram298_run0 0 0 2 8 (-180405787128448) true = box12112_1_gram298_right := by decide +kernel

private def box12112_1_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram298_left.bind (run row12112Orientation.signs 32 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b26386535386865376b2b36265323280b38753867283b873b263b362865286328032))).map Grid.toRows)
private def box12112_1_gram299_run0 : Option (Grid 12) := box12112_1_gram299_run0Rows.map Grid.ofRows
private theorem box12112_1_gram299_run0_eq : (box12112_1_gram298_left.bind (run row12112Orientation.signs 32 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b26386535386865376b2b36265323280b38753867283b873b263b362865286328032)) = box12112_1_gram299_run0 := by decide +kernel

private def box12112_1_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram299_run0.bind (run row12112Orientation.signs 32 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386))).map Grid.toRows)
private def box12112_1_gram299_run32 : Option (Grid 12) := box12112_1_gram299_run32Rows.map Grid.ofRows
private theorem box12112_1_gram299_run32_eq : (box12112_1_gram299_run0.bind (run row12112Orientation.signs 32 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386)) = box12112_1_gram299_run32 := by decide +kernel

private def box12112_1_gram299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram299_run32.bind (run row12112Orientation.signs 12 0x5386728572837563b263865376b2b372b362653253867285))).map Grid.toRows)
private def box12112_1_gram299_run64 : Option (Grid 12) := box12112_1_gram299_run64Rows.map Grid.ofRows
private theorem box12112_1_gram299_run64_eq : (box12112_1_gram299_run32.bind (run row12112Orientation.signs 12 0x5386728572837563b263865376b2b372b362653253867285)) = box12112_1_gram299_run64 := by decide +kernel

private theorem box12112_1_gram299_run : box12112_1_gram298_left.bind (run row12112Orientation.signs 76 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b26386535386865376b2b36265323280b38753867283b873b263b362865286328032) = box12112_1_gram299_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b26386535386865376b2b36265323280b38753867283b873b263b362865286328032 box12112_1_gram299_run0_eq (run_from_eq row12112Orientation.signs 32 12 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386 box12112_1_gram299_run32_eq (box12112_1_gram299_run64_eq))

private def box12112_1_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram299_run64 0 0 2 3 (28019581824962) false).map Grid.toRows)
private def box12112_1_gram299_left : Option (Grid 12) := box12112_1_gram299_leftRows.map Grid.ofRows
private theorem box12112_1_gram299_left_eq : splitChild? row12112Orientation.signs box12112_1_gram299_run64 0 0 2 3 (28019581824962) false = box12112_1_gram299_left := by decide +kernel

private def box12112_1_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram299_run64 0 0 2 3 (28019581824962) true).map Grid.toRows)
private def box12112_1_gram299_right : Option (Grid 12) := box12112_1_gram299_rightRows.map Grid.ofRows
private theorem box12112_1_gram299_right_eq : splitChild? row12112Orientation.signs box12112_1_gram299_run64 0 0 2 3 (28019581824962) true = box12112_1_gram299_right := by decide +kernel

private def box12112_1_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram299_left.bind (run row12112Orientation.signs 19 0x326565b3b583b873b372b362b532653253b8728582b3b873b5637563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_1_gram300_run0 : Option (Grid 12) := box12112_1_gram300_run0Rows.map Grid.ofRows
private theorem box12112_1_gram300_run0_eq : (box12112_1_gram299_left.bind (run row12112Orientation.signs 19 0x326565b3b583b873b372b362b532653253b8728582b3b873b5637563b26376b2b372b3626532)) = box12112_1_gram300_run0 := by decide +kernel

private theorem box12112_1_gram300_run : box12112_1_gram299_left.bind (run row12112Orientation.signs 19 0x326565b3b583b873b372b362b532653253b8728582b3b873b5637563b26376b2b372b3626532) = box12112_1_gram300_run0 :=
  box12112_1_gram300_run0_eq

def box12112_1_gram300 : Tree 12 := .close 19 0x326565b3b583b873b372b362b532653253b8728582b3b873b5637563b26376b2b372b3626532
private theorem box12112_1_gram300_checked : box12112_1_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram300_run (by decide +kernel)

private def box12112_1_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram299_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_1_gram301_run0 : Option (Grid 12) := box12112_1_gram301_run0Rows.map Grid.ofRows
private theorem box12112_1_gram301_run0_eq : (box12112_1_gram299_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_1_gram301_run0 := by decide +kernel

private theorem box12112_1_gram301_run : box12112_1_gram299_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_1_gram301_run0 :=
  box12112_1_gram301_run0_eq

def box12112_1_gram301 : Tree 12 := .close 1 0x8032
private theorem box12112_1_gram301_checked : box12112_1_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram301_run (by decide +kernel)

def box12112_1_gram299 : Tree 12 := .split 76 0x5386728572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b26386535386865376b2b36265323280b38753867283b873b263b362865286328032 2 3 (28019581824962) box12112_1_gram300 box12112_1_gram301
private theorem box12112_1_gram299_checked : box12112_1_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram299_run box12112_1_gram299_left_eq box12112_1_gram299_right_eq box12112_1_gram300_checked box12112_1_gram301_checked

private def box12112_1_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram298_right.bind (run row12112Orientation.signs 32 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362a721a2b8a8b5a285728572b3b873b5637563b2637263b372728576b37563b263b372b362a8b576b3b873b563b263b372b362b263b372b263b372b3627285b263))).map Grid.toRows)
private def box12112_1_gram302_run0 : Option (Grid 12) := box12112_1_gram302_run0Rows.map Grid.ofRows
private theorem box12112_1_gram302_run0_eq : (box12112_1_gram298_right.bind (run row12112Orientation.signs 32 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362a721a2b8a8b5a285728572b3b873b5637563b2637263b372728576b37563b263b372b362a8b576b3b873b563b263b372b362b263b372b263b372b3627285b263)) = box12112_1_gram302_run0 := by decide +kernel

private def box12112_1_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram302_run0.bind (run row12112Orientation.signs 32 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362))).map Grid.toRows)
private def box12112_1_gram302_run32 : Option (Grid 12) := box12112_1_gram302_run32Rows.map Grid.ofRows
private theorem box12112_1_gram302_run32_eq : (box12112_1_gram302_run0.bind (run row12112Orientation.signs 32 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362)) = box12112_1_gram302_run32 := by decide +kernel

private def box12112_1_gram302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram302_run32.bind (run row12112Orientation.signs 13 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2))).map Grid.toRows)
private def box12112_1_gram302_run64 : Option (Grid 12) := box12112_1_gram302_run64Rows.map Grid.ofRows
private theorem box12112_1_gram302_run64_eq : (box12112_1_gram302_run32.bind (run row12112Orientation.signs 13 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2)) = box12112_1_gram302_run64 := by decide +kernel

private theorem box12112_1_gram302_run : box12112_1_gram298_right.bind (run row12112Orientation.signs 77 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362a721a2b8a8b5a285728572b3b873b5637563b2637263b372728576b37563b263b372b362a8b576b3b873b563b263b372b362b263b372b263b372b3627285b263) = box12112_1_gram302_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362a721a2b8a8b5a285728572b3b873b5637563b2637263b372728576b37563b263b372b362a8b576b3b873b563b263b372b362b263b372b263b372b3627285b263 box12112_1_gram302_run0_eq (run_from_eq row12112Orientation.signs 32 13 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362 box12112_1_gram302_run32_eq (box12112_1_gram302_run64_eq))

def box12112_1_gram302 : Tree 12 := .close 77 0x326565b3b5a3b3726532a321213032b6a28572857563b26376b2b372b362a8526532a1322130a3b8a2b832b6728572b3b8737563b26376b2a3b2b372a172b362a852a352a2b8a3b7a285728572b3b8737563b26376b2b372b362a721a2b8a8b5a285728572b3b873b5637563b2637263b372728576b37563b263b372b362a8b576b3b873b563b263b372b362b263b372b263b372b3627285b263
private theorem box12112_1_gram302_checked : box12112_1_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram302_run (by decide +kernel)

def box12112_1_gram298 : Tree 12 := .split 3 0x756376836532 2 8 (-180405787128448) box12112_1_gram299 box12112_1_gram302
private theorem box12112_1_gram298_checked : box12112_1_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram298_run box12112_1_gram298_left_eq box12112_1_gram298_right_eq box12112_1_gram299_checked box12112_1_gram302_checked

private def box12112_1_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram297_right.bind (run row12112Orientation.signs 32 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a8b5a28576b3b583b873b563b263b3626532a7b853b8b387a8b5b873b563b263b362b387b873b263b3626532))).map Grid.toRows)
private def box12112_1_gram303_run0 : Option (Grid 12) := box12112_1_gram303_run0Rows.map Grid.ofRows
private theorem box12112_1_gram303_run0_eq : (box12112_1_gram297_right.bind (run row12112Orientation.signs 32 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a8b5a28576b3b583b873b563b263b3626532a7b853b8b387a8b5b873b563b263b362b387b873b263b3626532)) = box12112_1_gram303_run0 := by decide +kernel

private def box12112_1_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram303_run0.bind (run row12112Orientation.signs 32 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873))).map Grid.toRows)
private def box12112_1_gram303_run32 : Option (Grid 12) := box12112_1_gram303_run32Rows.map Grid.ofRows
private theorem box12112_1_gram303_run32_eq : (box12112_1_gram303_run0.bind (run row12112Orientation.signs 32 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873)) = box12112_1_gram303_run32 := by decide +kernel

private def box12112_1_gram303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram303_run32.bind (run row12112Orientation.signs 8 0x21a3a253a352a231a321213032b6a365))).map Grid.toRows)
private def box12112_1_gram303_run64 : Option (Grid 12) := box12112_1_gram303_run64Rows.map Grid.ofRows
private theorem box12112_1_gram303_run64_eq : (box12112_1_gram303_run32.bind (run row12112Orientation.signs 8 0x21a3a253a352a231a321213032b6a365)) = box12112_1_gram303_run64 := by decide +kernel

private theorem box12112_1_gram303_run : box12112_1_gram297_right.bind (run row12112Orientation.signs 72 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a8b5a28576b3b583b873b563b263b3626532a7b853b8b387a8b5b873b563b263b362b387b873b263b3626532) = box12112_1_gram303_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a8b5a28576b3b583b873b563b263b3626532a7b853b8b387a8b5b873b563b263b362b387b873b263b3626532 box12112_1_gram303_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873 box12112_1_gram303_run32_eq (box12112_1_gram303_run64_eq))

def box12112_1_gram303 : Tree 12 := .close 72 0x21a3a253a352a231a321213032b6a365a253b3726532a132a6b8a3b853b8a2b8a8b5a3b57285b583b8738673b5637563b2638653a253b372b362a6326532a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a8b5a28576b3b583b873b563b263b3626532a7b853b8b387a8b5b873b563b263b362b387b873b263b3626532
private theorem box12112_1_gram303_checked : box12112_1_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram303_run (by decide +kernel)

def box12112_1_gram297 : Tree 12 := .split 12 0xb387b873b263b362b387b873b263b387b873b362b2632130 3 6 (82722108124927) box12112_1_gram298 box12112_1_gram303
private theorem box12112_1_gram297_checked : box12112_1_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram296_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram297_run box12112_1_gram297_left_eq box12112_1_gram297_right_eq box12112_1_gram298_checked box12112_1_gram303_checked

private def box12112_1_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram296_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285a194b263a172917281328231a7217521b387a2857285a1947183b873b3729172815281325132823175215120b38772835063b832653281325132603282312130))).map Grid.toRows)
private def box12112_1_gram304_run0 : Option (Grid 12) := box12112_1_gram304_run0Rows.map Grid.ofRows
private theorem box12112_1_gram304_run0_eq : (box12112_1_gram296_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285a194b263a172917281328231a7217521b387a2857285a1947183b873b3729172815281325132823175215120b38772835063b832653281325132603282312130)) = box12112_1_gram304_run0 := by decide +kernel

private def box12112_1_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram304_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285))).map Grid.toRows)
private def box12112_1_gram304_run32 : Option (Grid 12) := box12112_1_gram304_run32Rows.map Grid.ofRows
private theorem box12112_1_gram304_run32_eq : (box12112_1_gram304_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285)) = box12112_1_gram304_run32 := by decide +kernel

private def box12112_1_gram304_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram304_run32.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a172a721a2b7b1a5))).map Grid.toRows)
private def box12112_1_gram304_run64 : Option (Grid 12) := box12112_1_gram304_run64Rows.map Grid.ofRows
private theorem box12112_1_gram304_run64_eq : (box12112_1_gram304_run32.bind (run row12112Orientation.signs 7 0xa1b2b1a2b172a172a721a2b7b1a5)) = box12112_1_gram304_run64 := by decide +kernel

private theorem box12112_1_gram304_run : box12112_1_gram296_right.bind (run row12112Orientation.signs 71 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285a194b263a172917281328231a7217521b387a2857285a1947183b873b3729172815281325132823175215120b38772835063b832653281325132603282312130) = box12112_1_gram304_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285a194b263a172917281328231a7217521b387a2857285a1947183b873b3729172815281325132823175215120b38772835063b832653281325132603282312130 box12112_1_gram304_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285 box12112_1_gram304_run32_eq (box12112_1_gram304_run64_eq))

def box12112_1_gram304 : Tree 12 := .close 71 0xa1b2b1a2b172a172a721a2b7b1a57285a194b563b263a253b3729172a721a32175baa3b7a3877285b563b263b372a172a251a72175217285a194b173b263b372a17291729271a9418231a2857285a194b263a172917281328231a7217521b387a2857285a1947183b873b3729172815281325132823175215120b38772835063b832653281325132603282312130
private theorem box12112_1_gram304_checked : box12112_1_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram304_run (by decide +kernel)

def box12112_1_gram296 : Tree 12 := .split 1 0x8652 2 3 (45718393557831) box12112_1_gram297 box12112_1_gram304
private theorem box12112_1_gram296_checked : box12112_1_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram296_run box12112_1_gram296_left_eq box12112_1_gram296_right_eq box12112_1_gram297_checked box12112_1_gram304_checked

private theorem box12112_1_gram305_run : box12112_1_gram295_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram295_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram295_right

private def box12112_1_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram295_right 0 0 2 3 (45718393557831) false).map Grid.toRows)
private def box12112_1_gram305_left : Option (Grid 12) := box12112_1_gram305_leftRows.map Grid.ofRows
private theorem box12112_1_gram305_left_eq : splitChild? row12112Orientation.signs box12112_1_gram295_right 0 0 2 3 (45718393557831) false = box12112_1_gram305_left := by decide +kernel

private def box12112_1_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram295_right 0 0 2 3 (45718393557831) true).map Grid.toRows)
private def box12112_1_gram305_right : Option (Grid 12) := box12112_1_gram305_rightRows.map Grid.ofRows
private theorem box12112_1_gram305_right_eq : splitChild? row12112Orientation.signs box12112_1_gram295_right 0 0 2 3 (45718393557831) true = box12112_1_gram305_right := by decide +kernel

private def box12112_1_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram305_left.bind (run row12112Orientation.signs 6 0xb173b387b873b362b2632130))).map Grid.toRows)
private def box12112_1_gram306_run0 : Option (Grid 12) := box12112_1_gram306_run0Rows.map Grid.ofRows
private theorem box12112_1_gram306_run0_eq : (box12112_1_gram305_left.bind (run row12112Orientation.signs 6 0xb173b387b873b362b2632130)) = box12112_1_gram306_run0 := by decide +kernel

private theorem box12112_1_gram306_run : box12112_1_gram305_left.bind (run row12112Orientation.signs 6 0xb173b387b873b362b2632130) = box12112_1_gram306_run0 :=
  box12112_1_gram306_run0_eq

private def box12112_1_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram306_run0 0 0 3 6 (82722108124927) false).map Grid.toRows)
private def box12112_1_gram306_left : Option (Grid 12) := box12112_1_gram306_leftRows.map Grid.ofRows
private theorem box12112_1_gram306_left_eq : splitChild? row12112Orientation.signs box12112_1_gram306_run0 0 0 3 6 (82722108124927) false = box12112_1_gram306_left := by decide +kernel

private def box12112_1_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram306_run0 0 0 3 6 (82722108124927) true).map Grid.toRows)
private def box12112_1_gram306_right : Option (Grid 12) := box12112_1_gram306_rightRows.map Grid.ofRows
private theorem box12112_1_gram306_right_eq : splitChild? row12112Orientation.signs box12112_1_gram306_run0 0 0 3 6 (82722108124927) true = box12112_1_gram306_right := by decide +kernel

private def box12112_1_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram306_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3b873b263726351b2b372b172b362728576b382b3b873b5637563b2637263b37276b3b263b372b362b13272857563b2637263b372728576837563b26372636532))).map Grid.toRows)
private def box12112_1_gram307_run0 : Option (Grid 12) := box12112_1_gram307_run0Rows.map Grid.ofRows
private theorem box12112_1_gram307_run0_eq : (box12112_1_gram306_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3b873b263726351b2b372b172b362728576b382b3b873b5637563b2637263b37276b3b263b372b362b13272857563b2637263b372728576837563b26372636532)) = box12112_1_gram307_run0 := by decide +kernel

private def box12112_1_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram307_run0.bind (run row12112Orientation.signs 12 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3))).map Grid.toRows)
private def box12112_1_gram307_run32 : Option (Grid 12) := box12112_1_gram307_run32Rows.map Grid.ofRows
private theorem box12112_1_gram307_run32_eq : (box12112_1_gram307_run0.bind (run row12112Orientation.signs 12 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3)) = box12112_1_gram307_run32 := by decide +kernel

private theorem box12112_1_gram307_run : box12112_1_gram306_left.bind (run row12112Orientation.signs 44 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3b873b263726351b2b372b172b362728576b382b3b873b5637563b2637263b37276b3b263b372b362b13272857563b2637263b372728576837563b26372636532) = box12112_1_gram307_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3b873b263726351b2b372b172b362728576b382b3b873b5637563b2637263b37276b3b263b372b362b13272857563b2637263b372728576837563b26372636532 box12112_1_gram307_run0_eq (box12112_1_gram307_run32_eq)

def box12112_1_gram307 : Tree 12 := .close 44 0x21a5a1949172a1525132213053b8a2b832b8a8b582b372b3b873b263726351b2b372b172b362728576b382b3b873b5637563b2637263b37276b3b263b372b362b13272857563b2637263b372728576837563b26372636532
private theorem box12112_1_gram307_checked : box12112_1_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram306_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram307_run (by decide +kernel)

private def box12112_1_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram306_right.bind (run row12112Orientation.signs 9 0x32b6b273b372b36272857563b26372636532))).map Grid.toRows)
private def box12112_1_gram308_run0 : Option (Grid 12) := box12112_1_gram308_run0Rows.map Grid.ofRows
private theorem box12112_1_gram308_run0_eq : (box12112_1_gram306_right.bind (run row12112Orientation.signs 9 0x32b6b273b372b36272857563b26372636532)) = box12112_1_gram308_run0 := by decide +kernel

private theorem box12112_1_gram308_run : box12112_1_gram306_right.bind (run row12112Orientation.signs 9 0x32b6b273b372b36272857563b26372636532) = box12112_1_gram308_run0 :=
  box12112_1_gram308_run0_eq

def box12112_1_gram308 : Tree 12 := .close 9 0x32b6b273b372b36272857563b26372636532
private theorem box12112_1_gram308_checked : box12112_1_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram308_run (by decide +kernel)

def box12112_1_gram306 : Tree 12 := .split 6 0xb173b387b873b362b2632130 3 6 (82722108124927) box12112_1_gram307 box12112_1_gram308
private theorem box12112_1_gram306_checked : box12112_1_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram306_run box12112_1_gram306_left_eq box12112_1_gram306_right_eq box12112_1_gram307_checked box12112_1_gram308_checked

private def box12112_1_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram305_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130))).map Grid.toRows)
private def box12112_1_gram309_run0 : Option (Grid 12) := box12112_1_gram309_run0Rows.map Grid.ofRows
private theorem box12112_1_gram309_run0_eq : (box12112_1_gram305_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130)) = box12112_1_gram309_run0 := by decide +kernel

private theorem box12112_1_gram309_run : box12112_1_gram305_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130) = box12112_1_gram309_run0 :=
  box12112_1_gram309_run0_eq

private def box12112_1_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram309_run0 0 0 3 6 (82722108124927) false).map Grid.toRows)
private def box12112_1_gram309_left : Option (Grid 12) := box12112_1_gram309_leftRows.map Grid.ofRows
private theorem box12112_1_gram309_left_eq : splitChild? row12112Orientation.signs box12112_1_gram309_run0 0 0 3 6 (82722108124927) false = box12112_1_gram309_left := by decide +kernel

private def box12112_1_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram309_run0 0 0 3 6 (82722108124927) true).map Grid.toRows)
private def box12112_1_gram309_right : Option (Grid 12) := box12112_1_gram309_rightRows.map Grid.ofRows
private theorem box12112_1_gram309_right_eq : splitChild? row12112Orientation.signs box12112_1_gram309_run0 0 0 3 6 (82722108124927) true = box12112_1_gram309_right := by decide +kernel

private def box12112_1_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram309_left.bind (run row12112Orientation.signs 5 0x75637263768365326132))).map Grid.toRows)
private def box12112_1_gram310_run0 : Option (Grid 12) := box12112_1_gram310_run0Rows.map Grid.ofRows
private theorem box12112_1_gram310_run0_eq : (box12112_1_gram309_left.bind (run row12112Orientation.signs 5 0x75637263768365326132)) = box12112_1_gram310_run0 := by decide +kernel

private theorem box12112_1_gram310_run : box12112_1_gram309_left.bind (run row12112Orientation.signs 5 0x75637263768365326132) = box12112_1_gram310_run0 :=
  box12112_1_gram310_run0_eq

private def box12112_1_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram310_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram310_left : Option (Grid 12) := box12112_1_gram310_leftRows.map Grid.ofRows
private theorem box12112_1_gram310_left_eq : splitChild? row12112Orientation.signs box12112_1_gram310_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram310_left := by decide +kernel

private def box12112_1_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram310_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram310_right : Option (Grid 12) := box12112_1_gram310_rightRows.map Grid.ofRows
private theorem box12112_1_gram310_right_eq : splitChild? row12112Orientation.signs box12112_1_gram310_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram310_right := by decide +kernel

private def box12112_1_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram310_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b16572857283))).map Grid.toRows)
private def box12112_1_gram311_run0 : Option (Grid 12) := box12112_1_gram311_run0Rows.map Grid.ofRows
private theorem box12112_1_gram311_run0_eq : (box12112_1_gram310_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b16572857283)) = box12112_1_gram311_run0 := by decide +kernel

private theorem box12112_1_gram311_run : box12112_1_gram310_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b16572857283) = box12112_1_gram311_run0 :=
  box12112_1_gram311_run0_eq

private def box12112_1_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram311_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram311_left : Option (Grid 12) := box12112_1_gram311_leftRows.map Grid.ofRows
private theorem box12112_1_gram311_left_eq : splitChild? row12112Orientation.signs box12112_1_gram311_run0 0 0 2 3 (61505058482015) false = box12112_1_gram311_left := by decide +kernel

private def box12112_1_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram311_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram311_right : Option (Grid 12) := box12112_1_gram311_rightRows.map Grid.ofRows
private theorem box12112_1_gram311_right_eq : splitChild? row12112Orientation.signs box12112_1_gram311_run0 0 0 2 3 (61505058482015) true = box12112_1_gram311_right := by decide +kernel

private def box12112_1_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram311_left.bind (run row12112Orientation.signs 21 0xb372b362b271b1a57285a19472837183b563b263b372b362916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_1_gram312_run0 : Option (Grid 12) := box12112_1_gram312_run0Rows.map Grid.ofRows
private theorem box12112_1_gram312_run0_eq : (box12112_1_gram311_left.bind (run row12112Orientation.signs 21 0xb372b362b271b1a57285a19472837183b563b263b372b362916281527532653281326132513292712130)) = box12112_1_gram312_run0 := by decide +kernel

private theorem box12112_1_gram312_run : box12112_1_gram311_left.bind (run row12112Orientation.signs 21 0xb372b362b271b1a57285a19472837183b563b263b372b362916281527532653281326132513292712130) = box12112_1_gram312_run0 :=
  box12112_1_gram312_run0_eq

def box12112_1_gram312 : Tree 12 := .close 21 0xb372b362b271b1a57285a19472837183b563b263b372b362916281527532653281326132513292712130
private theorem box12112_1_gram312_checked : box12112_1_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram312_run (by decide +kernel)

private def box12112_1_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram311_right.bind (run row12112Orientation.signs 21 0xb273b263b372b362b271b1a57285a19472837183b5637563b37291628152653281326132513292712130))).map Grid.toRows)
private def box12112_1_gram313_run0 : Option (Grid 12) := box12112_1_gram313_run0Rows.map Grid.ofRows
private theorem box12112_1_gram313_run0_eq : (box12112_1_gram311_right.bind (run row12112Orientation.signs 21 0xb273b263b372b362b271b1a57285a19472837183b5637563b37291628152653281326132513292712130)) = box12112_1_gram313_run0 := by decide +kernel

private theorem box12112_1_gram313_run : box12112_1_gram311_right.bind (run row12112Orientation.signs 21 0xb273b263b372b362b271b1a57285a19472837183b5637563b37291628152653281326132513292712130) = box12112_1_gram313_run0 :=
  box12112_1_gram313_run0_eq

def box12112_1_gram313 : Tree 12 := .close 21 0xb273b263b372b362b271b1a57285a19472837183b5637563b37291628152653281326132513292712130
private theorem box12112_1_gram313_checked : box12112_1_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram313_run (by decide +kernel)

def box12112_1_gram311 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263b16572857283 2 3 (61505058482015) box12112_1_gram312 box12112_1_gram313
private theorem box12112_1_gram311_checked : box12112_1_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram311_run box12112_1_gram311_left_eq box12112_1_gram311_right_eq box12112_1_gram312_checked box12112_1_gram313_checked

private def box12112_1_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram310_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285))).map Grid.toRows)
private def box12112_1_gram314_run0 : Option (Grid 12) := box12112_1_gram314_run0Rows.map Grid.ofRows
private theorem box12112_1_gram314_run0_eq : (box12112_1_gram310_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285)) = box12112_1_gram314_run0 := by decide +kernel

private theorem box12112_1_gram314_run : box12112_1_gram310_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285) = box12112_1_gram314_run0 :=
  box12112_1_gram314_run0_eq

private def box12112_1_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram314_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram314_left : Option (Grid 12) := box12112_1_gram314_leftRows.map Grid.ofRows
private theorem box12112_1_gram314_left_eq : splitChild? row12112Orientation.signs box12112_1_gram314_run0 0 0 2 3 (61505058482015) false = box12112_1_gram314_left := by decide +kernel

private def box12112_1_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram314_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram314_right : Option (Grid 12) := box12112_1_gram314_rightRows.map Grid.ofRows
private theorem box12112_1_gram314_right_eq : splitChild? row12112Orientation.signs box12112_1_gram314_run0 0 0 2 3 (61505058482015) true = box12112_1_gram314_right := by decide +kernel

private def box12112_1_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram314_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263b3729162653271326132513292712130))).map Grid.toRows)
private def box12112_1_gram315_run0 : Option (Grid 12) := box12112_1_gram315_run0Rows.map Grid.ofRows
private theorem box12112_1_gram315_run0_eq : (box12112_1_gram314_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263b3729162653271326132513292712130)) = box12112_1_gram315_run0 := by decide +kernel

private theorem box12112_1_gram315_run : box12112_1_gram314_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263b3729162653271326132513292712130) = box12112_1_gram315_run0 :=
  box12112_1_gram315_run0_eq

def box12112_1_gram315 : Tree 12 := .close 14 0x21b7b1a5a1947283b563b263b3729162653271326132513292712130
private theorem box12112_1_gram315_checked : box12112_1_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram315_run (by decide +kernel)

private def box12112_1_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram314_right.bind (run row12112Orientation.signs 31 0xb632b2a1a251325151bab387b1a5b873b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130))).map Grid.toRows)
private def box12112_1_gram316_run0 : Option (Grid 12) := box12112_1_gram316_run0Rows.map Grid.ofRows
private theorem box12112_1_gram316_run0_eq : (box12112_1_gram314_right.bind (run row12112Orientation.signs 31 0xb632b2a1a251325151bab387b1a5b873b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130)) = box12112_1_gram316_run0 := by decide +kernel

private theorem box12112_1_gram316_run : box12112_1_gram314_right.bind (run row12112Orientation.signs 31 0xb632b2a1a251325151bab387b1a5b873b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130) = box12112_1_gram316_run0 :=
  box12112_1_gram316_run0_eq

def box12112_1_gram316 : Tree 12 := .close 31 0xb632b2a1a251325151bab387b1a5b873b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130
private theorem box12112_1_gram316_checked : box12112_1_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram316_run (by decide +kernel)

def box12112_1_gram314 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285 2 3 (61505058482015) box12112_1_gram315 box12112_1_gram316
private theorem box12112_1_gram314_checked : box12112_1_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram314_run box12112_1_gram314_left_eq box12112_1_gram314_right_eq box12112_1_gram315_checked box12112_1_gram316_checked

def box12112_1_gram310 : Tree 12 := .split 5 0x75637263768365326132 2 8 (-132902723294452) box12112_1_gram311 box12112_1_gram314
private theorem box12112_1_gram310_checked : box12112_1_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram309_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram310_run box12112_1_gram310_left_eq box12112_1_gram310_right_eq box12112_1_gram311_checked box12112_1_gram314_checked

private def box12112_1_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram309_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b362b263b372b362b12072857563b2637263b06376836532))).map Grid.toRows)
private def box12112_1_gram317_run0 : Option (Grid 12) := box12112_1_gram317_run0Rows.map Grid.ofRows
private theorem box12112_1_gram317_run0_eq : (box12112_1_gram309_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b362b263b372b362b12072857563b2637263b06376836532)) = box12112_1_gram317_run0 := by decide +kernel

private theorem box12112_1_gram317_run : box12112_1_gram309_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b362b263b372b362b12072857563b2637263b06376836532) = box12112_1_gram317_run0 :=
  box12112_1_gram317_run0_eq

private def box12112_1_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram317_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram317_left : Option (Grid 12) := box12112_1_gram317_leftRows.map Grid.ofRows
private theorem box12112_1_gram317_left_eq : splitChild? row12112Orientation.signs box12112_1_gram317_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram317_left := by decide +kernel

private def box12112_1_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram317_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram317_right : Option (Grid 12) := box12112_1_gram317_rightRows.map Grid.ofRows
private theorem box12112_1_gram317_right_eq : splitChild? row12112Orientation.signs box12112_1_gram317_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram317_right := by decide +kernel

private def box12112_1_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram317_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b37272857283b263b372b362))).map Grid.toRows)
private def box12112_1_gram318_run0 : Option (Grid 12) := box12112_1_gram318_run0Rows.map Grid.ofRows
private theorem box12112_1_gram318_run0_eq : (box12112_1_gram317_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b37272857283b263b372b362)) = box12112_1_gram318_run0 := by decide +kernel

private def box12112_1_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram318_run0.bind (run row12112Orientation.signs 20 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b57285))).map Grid.toRows)
private def box12112_1_gram318_run32 : Option (Grid 12) := box12112_1_gram318_run32Rows.map Grid.ofRows
private theorem box12112_1_gram318_run32_eq : (box12112_1_gram318_run0.bind (run row12112Orientation.signs 20 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b57285)) = box12112_1_gram318_run32 := by decide +kernel

private theorem box12112_1_gram318_run : box12112_1_gram317_left.bind (run row12112Orientation.signs 52 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b37272857283b263b372b362) = box12112_1_gram318_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b37272857283b263b372b362 box12112_1_gram318_run0_eq (box12112_1_gram318_run32_eq)

def box12112_1_gram318 : Tree 12 := .close 52 0xb1a2a152a25151baa2b8b1a5a194b873b372b172917272b3b2637263b372b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b37272857283b263b372b362
private theorem box12112_1_gram318_checked : box12112_1_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram318_run (by decide +kernel)

private def box12112_1_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram317_right.bind (run row12112Orientation.signs 32 0xb1a5a194b17291727132a9417285a19472b3b5637563b263b3729172b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285b263b372))).map Grid.toRows)
private def box12112_1_gram319_run0 : Option (Grid 12) := box12112_1_gram319_run0Rows.map Grid.ofRows
private theorem box12112_1_gram319_run0_eq : (box12112_1_gram317_right.bind (run row12112Orientation.signs 32 0xb1a5a194b17291727132a9417285a19472b3b5637563b263b3729172b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285b263b372)) = box12112_1_gram319_run0 := by decide +kernel

private def box12112_1_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram319_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b17291727132a9417285a194))).map Grid.toRows)
private def box12112_1_gram319_run32 : Option (Grid 12) := box12112_1_gram319_run32Rows.map Grid.ofRows
private theorem box12112_1_gram319_run32_eq : (box12112_1_gram319_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b17291727132a9417285a194)) = box12112_1_gram319_run32 := by decide +kernel

private theorem box12112_1_gram319_run : box12112_1_gram317_right.bind (run row12112Orientation.signs 40 0xb1a5a194b17291727132a9417285a19472b3b5637563b263b3729172b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285b263b372) = box12112_1_gram319_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a194b17291727132a9417285a19472b3b5637563b263b3729172b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285b263b372 box12112_1_gram319_run0_eq (box12112_1_gram319_run32_eq)

def box12112_1_gram319 : Tree 12 := .close 40 0xb1a5a194b17291727132a9417285a19472b3b5637563b263b3729172b362a152a2b8a8b5728576b3b8737563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285b263b372
private theorem box12112_1_gram319_checked : box12112_1_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram319_run (by decide +kernel)

def box12112_1_gram317 : Tree 12 := .split 16 0xb263b372b263b372b362b263b372b362b12072857563b2637263b06376836532 2 8 (-132902723294452) box12112_1_gram318 box12112_1_gram319
private theorem box12112_1_gram317_checked : box12112_1_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram317_run box12112_1_gram317_left_eq box12112_1_gram317_right_eq box12112_1_gram318_checked box12112_1_gram319_checked

def box12112_1_gram309 : Tree 12 := .split 6 0x513251205063653260322130 3 6 (82722108124927) box12112_1_gram310 box12112_1_gram317
private theorem box12112_1_gram309_checked : box12112_1_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram309_run box12112_1_gram309_left_eq box12112_1_gram309_right_eq box12112_1_gram310_checked box12112_1_gram317_checked

def box12112_1_gram305 : Tree 12 := .split 0 0x0 2 3 (45718393557831) box12112_1_gram306 box12112_1_gram309
private theorem box12112_1_gram305_checked : box12112_1_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram305_run box12112_1_gram305_left_eq box12112_1_gram305_right_eq box12112_1_gram306_checked box12112_1_gram309_checked

def box12112_1_gram295 : Tree 12 := .split 1 0x6130 2 8 (-156654255211450) box12112_1_gram296 box12112_1_gram305
theorem box12112_1_gram295_checked : box12112_1_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram247_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram295_run box12112_1_gram295_left_eq box12112_1_gram295_right_eq box12112_1_gram296_checked box12112_1_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
