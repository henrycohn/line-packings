module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box5375_8_start : Option (Grid 12) := box5375_8_startRows.map Grid.ofRows
private theorem box5375_8_start_eq : (some (angleStart row5375Pattern row5375Cuts (206743370393976, 207112806300908))) = box5375_8_start := by decide +kernel

private def box5375_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_start.bind (run row5375Orientation.signs 8 0x74a8ba87b07351633261403121305120))).map Grid.toRows)
private def box5375_8_gram0_run0 : Option (Grid 12) := box5375_8_gram0_run0Rows.map Grid.ofRows
private theorem box5375_8_gram0_run0_eq : (box5375_8_start.bind (run row5375Orientation.signs 8 0x74a8ba87b07351633261403121305120)) = box5375_8_gram0_run0 := by decide +kernel

private theorem box5375_8_gram0_run : box5375_8_start.bind (run row5375Orientation.signs 8 0x74a8ba87b07351633261403121305120) = box5375_8_gram0_run0 :=
  box5375_8_gram0_run0_eq

private def box5375_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram0_run0 0 0 6 8 (-114671920349500) false).map Grid.toRows)
private def box5375_8_gram0_left : Option (Grid 12) := box5375_8_gram0_leftRows.map Grid.ofRows
private theorem box5375_8_gram0_left_eq : splitChild? row5375Orientation.signs box5375_8_gram0_run0 0 0 6 8 (-114671920349500) false = box5375_8_gram0_left := by decide +kernel

private def box5375_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram0_run0 0 0 6 8 (-114671920349500) true).map Grid.toRows)
private def box5375_8_gram0_right : Option (Grid 12) := box5375_8_gram0_rightRows.map Grid.ofRows
private theorem box5375_8_gram0_right_eq : splitChild? row5375Orientation.signs box5375_8_gram0_run0 0 0 6 8 (-114671920349500) true = box5375_8_gram0_right := by decide +kernel

private def box5375_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram0_left.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130a687326121303210))).map Grid.toRows)
private def box5375_8_gram1_run0 : Option (Grid 12) := box5375_8_gram1_run0Rows.map Grid.ofRows
private theorem box5375_8_gram1_run0_eq : (box5375_8_gram0_left.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130a687326121303210)) = box5375_8_gram1_run0 := by decide +kernel

private def box5375_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram1_run0.bind (run row5375Orientation.signs 4 0x6032213032103261))).map Grid.toRows)
private def box5375_8_gram1_run8 : Option (Grid 12) := box5375_8_gram1_run8Rows.map Grid.ofRows
private theorem box5375_8_gram1_run8_eq : (box5375_8_gram1_run0.bind (run row5375Orientation.signs 4 0x6032213032103261)) = box5375_8_gram1_run8 := by decide +kernel

private theorem box5375_8_gram1_run : box5375_8_gram0_left.bind (run row5375Orientation.signs 12 0x60322130321032612130321032612130a687326121303210) = box5375_8_gram1_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x60322130321032612130321032612130a687326121303210 box5375_8_gram1_run0_eq (box5375_8_gram1_run8_eq)

private def box5375_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram1_run8 0 0 10 11 (-103734510759302) false).map Grid.toRows)
private def box5375_8_gram1_left : Option (Grid 12) := box5375_8_gram1_leftRows.map Grid.ofRows
private theorem box5375_8_gram1_left_eq : splitChild? row5375Orientation.signs box5375_8_gram1_run8 0 0 10 11 (-103734510759302) false = box5375_8_gram1_left := by decide +kernel

private def box5375_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram1_run8 0 0 10 11 (-103734510759302) true).map Grid.toRows)
private def box5375_8_gram1_right : Option (Grid 12) := box5375_8_gram1_rightRows.map Grid.ofRows
private theorem box5375_8_gram1_right_eq : splitChild? row5375Orientation.signs box5375_8_gram1_run8 0 0 10 11 (-103734510759302) true = box5375_8_gram1_right := by decide +kernel

private def box5375_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram1_left.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8))).map Grid.toRows)
private def box5375_8_gram2_run0 : Option (Grid 12) := box5375_8_gram2_run0Rows.map Grid.ofRows
private theorem box5375_8_gram2_run0_eq : (box5375_8_gram1_left.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8)) = box5375_8_gram2_run0 := by decide +kernel

private def box5375_8_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram2_run0.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174))).map Grid.toRows)
private def box5375_8_gram2_run8 : Option (Grid 12) := box5375_8_gram2_run8Rows.map Grid.ofRows
private theorem box5375_8_gram2_run8_eq : (box5375_8_gram2_run0.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174)) = box5375_8_gram2_run8 := by decide +kernel

private def box5375_8_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram2_run8.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a551848174))).map Grid.toRows)
private def box5375_8_gram2_run16 : Option (Grid 12) := box5375_8_gram2_run16Rows.map Grid.ofRows
private theorem box5375_8_gram2_run16_eq : (box5375_8_gram2_run8.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a551848174)) = box5375_8_gram2_run16 := by decide +kernel

private def box5375_8_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram2_run16.bind (run row5375Orientation.signs 1 0x5432))).map Grid.toRows)
private def box5375_8_gram2_run24 : Option (Grid 12) := box5375_8_gram2_run24Rows.map Grid.ofRows
private theorem box5375_8_gram2_run24_eq : (box5375_8_gram2_run16.bind (run row5375Orientation.signs 1 0x5432)) = box5375_8_gram2_run24 := by decide +kernel

private theorem box5375_8_gram2_run : box5375_8_gram1_left.bind (run row5375Orientation.signs 25 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8) = box5375_8_gram2_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8 box5375_8_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174 box5375_8_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x543243514251324142a8438782a551848174 box5375_8_gram2_run16_eq (box5375_8_gram2_run24_eq)))

def box5375_8_gram2 : Tree 12 := .close 25 0x543243514251324142a8438782a551848174a2545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8
private theorem box5375_8_gram2_checked : box5375_8_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_8_gram2_run (by decide +kernel)

private def box5375_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram1_right.bind (run row5375Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box5375_8_gram3_run0 : Option (Grid 12) := box5375_8_gram3_run0Rows.map Grid.ofRows
private theorem box5375_8_gram3_run0_eq : (box5375_8_gram1_right.bind (run row5375Orientation.signs 1 0xb5a7)) = box5375_8_gram3_run0 := by decide +kernel

private theorem box5375_8_gram3_run : box5375_8_gram1_right.bind (run row5375Orientation.signs 1 0xb5a7) = box5375_8_gram3_run0 :=
  box5375_8_gram3_run0_eq

private def box5375_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram3_run0 0 0 6 8 (-160892363325204) false).map Grid.toRows)
private def box5375_8_gram3_left : Option (Grid 12) := box5375_8_gram3_leftRows.map Grid.ofRows
private theorem box5375_8_gram3_left_eq : splitChild? row5375Orientation.signs box5375_8_gram3_run0 0 0 6 8 (-160892363325204) false = box5375_8_gram3_left := by decide +kernel

private def box5375_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram3_run0 0 0 6 8 (-160892363325204) true).map Grid.toRows)
private def box5375_8_gram3_right : Option (Grid 12) := box5375_8_gram3_rightRows.map Grid.ofRows
private theorem box5375_8_gram3_right_eq : splitChild? row5375Orientation.signs box5375_8_gram3_run0 0 0 6 8 (-160892363325204) true = box5375_8_gram3_right := by decide +kernel

private def box5375_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8))).map Grid.toRows)
private def box5375_8_gram4_run0 : Option (Grid 12) := box5375_8_gram4_run0Rows.map Grid.ofRows
private theorem box5375_8_gram4_run0_eq : (box5375_8_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8)) = box5375_8_gram4_run0 := by decide +kernel

private theorem box5375_8_gram4_run : box5375_8_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8) = box5375_8_gram4_run0 :=
  box5375_8_gram4_run0_eq

def box5375_8_gram4 : Tree 12 := .close 3 0x2063607276b8
private theorem box5375_8_gram4_checked : box5375_8_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_8_gram4_run (by decide +kernel)

private def box5375_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram3_right.bind (run row5375Orientation.signs 2 0x506265b8))).map Grid.toRows)
private def box5375_8_gram5_run0 : Option (Grid 12) := box5375_8_gram5_run0Rows.map Grid.ofRows
private theorem box5375_8_gram5_run0_eq : (box5375_8_gram3_right.bind (run row5375Orientation.signs 2 0x506265b8)) = box5375_8_gram5_run0 := by decide +kernel

private theorem box5375_8_gram5_run : box5375_8_gram3_right.bind (run row5375Orientation.signs 2 0x506265b8) = box5375_8_gram5_run0 :=
  box5375_8_gram5_run0_eq

private def box5375_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram5_run0 0 0 10 11 (-62982772578697) false).map Grid.toRows)
private def box5375_8_gram5_left : Option (Grid 12) := box5375_8_gram5_leftRows.map Grid.ofRows
private theorem box5375_8_gram5_left_eq : splitChild? row5375Orientation.signs box5375_8_gram5_run0 0 0 10 11 (-62982772578697) false = box5375_8_gram5_left := by decide +kernel

private def box5375_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram5_run0 0 0 10 11 (-62982772578697) true).map Grid.toRows)
private def box5375_8_gram5_right : Option (Grid 12) := box5375_8_gram5_rightRows.map Grid.ofRows
private theorem box5375_8_gram5_right_eq : splitChild? row5375Orientation.signs box5375_8_gram5_run0 0 0 10 11 (-62982772578697) true = box5375_8_gram5_right := by decide +kernel

private def box5375_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram5_left.bind (run row5375Orientation.signs 8 0x807670b57685b0758075b06280625062605265b8b5a8b5a765a776b8b7a8))).map Grid.toRows)
private def box5375_8_gram6_run0 : Option (Grid 12) := box5375_8_gram6_run0Rows.map Grid.ofRows
private theorem box5375_8_gram6_run0_eq : (box5375_8_gram5_left.bind (run row5375Orientation.signs 8 0x807670b57685b0758075b06280625062605265b8b5a8b5a765a776b8b7a8)) = box5375_8_gram6_run0 := by decide +kernel

private def box5375_8_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram6_run0.bind (run row5375Orientation.signs 7 0x807670b57685b0758075b0628062))).map Grid.toRows)
private def box5375_8_gram6_run8 : Option (Grid 12) := box5375_8_gram6_run8Rows.map Grid.ofRows
private theorem box5375_8_gram6_run8_eq : (box5375_8_gram6_run0.bind (run row5375Orientation.signs 7 0x807670b57685b0758075b0628062)) = box5375_8_gram6_run8 := by decide +kernel

private theorem box5375_8_gram6_run : box5375_8_gram5_left.bind (run row5375Orientation.signs 15 0x807670b57685b0758075b06280625062605265b8b5a8b5a765a776b8b7a8) = box5375_8_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x807670b57685b0758075b06280625062605265b8b5a8b5a765a776b8b7a8 box5375_8_gram6_run0_eq (box5375_8_gram6_run8_eq)

def box5375_8_gram6 : Tree 12 := .close 15 0x807670b57685b0758075b06280625062605265b8b5a8b5a765a776b8b7a8
private theorem box5375_8_gram6_checked : box5375_8_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_8_gram6_run (by decide +kernel)

private def box5375_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7))).map Grid.toRows)
private def box5375_8_gram7_run0 : Option (Grid 12) := box5375_8_gram7_run0Rows.map Grid.ofRows
private theorem box5375_8_gram7_run0_eq : (box5375_8_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7)) = box5375_8_gram7_run0 := by decide +kernel

private theorem box5375_8_gram7_run : box5375_8_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7) = box5375_8_gram7_run0 :=
  box5375_8_gram7_run0_eq

def box5375_8_gram7 : Tree 12 := .close 5 0x65a9a6b865b8b5a8b5a7
private theorem box5375_8_gram7_checked : box5375_8_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_8_gram7_run (by decide +kernel)

def box5375_8_gram5 : Tree 12 := .split 2 0x506265b8 10 11 (-62982772578697) box5375_8_gram6 box5375_8_gram7
private theorem box5375_8_gram5_checked : box5375_8_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_8_gram5_run box5375_8_gram5_left_eq box5375_8_gram5_right_eq box5375_8_gram6_checked box5375_8_gram7_checked

def box5375_8_gram3 : Tree 12 := .split 1 0xb5a7 6 8 (-160892363325204) box5375_8_gram4 box5375_8_gram5
private theorem box5375_8_gram3_checked : box5375_8_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_8_gram3_run box5375_8_gram3_left_eq box5375_8_gram3_right_eq box5375_8_gram4_checked box5375_8_gram5_checked

def box5375_8_gram1 : Tree 12 := .split 12 0x60322130321032612130321032612130a687326121303210 10 11 (-103734510759302) box5375_8_gram2 box5375_8_gram3
private theorem box5375_8_gram1_checked : box5375_8_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_8_gram1_run box5375_8_gram1_left_eq box5375_8_gram1_right_eq box5375_8_gram2_checked box5375_8_gram3_checked

private def box5375_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram0_right.bind (run row5375Orientation.signs 8 0x60322130321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_8_gram8_run0 : Option (Grid 12) := box5375_8_gram8_run0Rows.map Grid.ofRows
private theorem box5375_8_gram8_run0_eq : (box5375_8_gram0_right.bind (run row5375Orientation.signs 8 0x60322130321021303210326121303210326121303210326121303210326121303210)) = box5375_8_gram8_run0 := by decide +kernel

private def box5375_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram8_run0.bind (run row5375Orientation.signs 8 0x603221303210213032103261213032103261))).map Grid.toRows)
private def box5375_8_gram8_run8 : Option (Grid 12) := box5375_8_gram8_run8Rows.map Grid.ofRows
private theorem box5375_8_gram8_run8_eq : (box5375_8_gram8_run0.bind (run row5375Orientation.signs 8 0x603221303210213032103261213032103261)) = box5375_8_gram8_run8 := by decide +kernel

private def box5375_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram8_run8.bind (run row5375Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5375_8_gram8_run16 : Option (Grid 12) := box5375_8_gram8_run16Rows.map Grid.ofRows
private theorem box5375_8_gram8_run16_eq : (box5375_8_gram8_run8.bind (run row5375Orientation.signs 1 0x6032)) = box5375_8_gram8_run16 := by decide +kernel

private theorem box5375_8_gram8_run : box5375_8_gram0_right.bind (run row5375Orientation.signs 17 0x60322130321021303210326121303210326121303210326121303210326121303210) = box5375_8_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0x60322130321021303210326121303210326121303210326121303210326121303210 box5375_8_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 1 0x603221303210213032103261213032103261 box5375_8_gram8_run8_eq (box5375_8_gram8_run16_eq))

private def box5375_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram8_run16 0 0 10 11 (-103734510759302) false).map Grid.toRows)
private def box5375_8_gram8_left : Option (Grid 12) := box5375_8_gram8_leftRows.map Grid.ofRows
private theorem box5375_8_gram8_left_eq : splitChild? row5375Orientation.signs box5375_8_gram8_run16 0 0 10 11 (-103734510759302) false = box5375_8_gram8_left := by decide +kernel

private def box5375_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram8_run16 0 0 10 11 (-103734510759302) true).map Grid.toRows)
private def box5375_8_gram8_right : Option (Grid 12) := box5375_8_gram8_rightRows.map Grid.ofRows
private theorem box5375_8_gram8_right_eq : splitChild? row5375Orientation.signs box5375_8_gram8_run16 0 0 10 11 (-103734510759302) true = box5375_8_gram8_right := by decide +kernel

private def box5375_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram8_left.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a5a2545142425174a8427551848174a4b974a854a874a5ba84a4b9b4a9b4a8))).map Grid.toRows)
private def box5375_8_gram9_run0 : Option (Grid 12) := box5375_8_gram9_run0Rows.map Grid.ofRows
private theorem box5375_8_gram9_run0_eq : (box5375_8_gram8_left.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a5a2545142425174a8427551848174a4b974a854a874a5ba84a4b9b4a9b4a8)) = box5375_8_gram9_run0 := by decide +kernel

private def box5375_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram9_run0.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a5a2545142425174a8427551848174))).map Grid.toRows)
private def box5375_8_gram9_run8 : Option (Grid 12) := box5375_8_gram9_run8Rows.map Grid.ofRows
private theorem box5375_8_gram9_run8_eq : (box5375_8_gram9_run0.bind (run row5375Orientation.signs 8 0x543243514251324142a8438782a5a2545142425174a8427551848174)) = box5375_8_gram9_run8 := by decide +kernel

private def box5375_8_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram9_run8.bind (run row5375Orientation.signs 6 0x543243514251324142a84387))).map Grid.toRows)
private def box5375_8_gram9_run16 : Option (Grid 12) := box5375_8_gram9_run16Rows.map Grid.ofRows
private theorem box5375_8_gram9_run16_eq : (box5375_8_gram9_run8.bind (run row5375Orientation.signs 6 0x543243514251324142a84387)) = box5375_8_gram9_run16 := by decide +kernel

private theorem box5375_8_gram9_run : box5375_8_gram8_left.bind (run row5375Orientation.signs 22 0x543243514251324142a8438782a5a2545142425174a8427551848174a4b974a854a874a5ba84a4b9b4a9b4a8) = box5375_8_gram9_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x543243514251324142a8438782a5a2545142425174a8427551848174a4b974a854a874a5ba84a4b9b4a9b4a8 box5375_8_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x543243514251324142a8438782a5a2545142425174a8427551848174 box5375_8_gram9_run8_eq (box5375_8_gram9_run16_eq))

def box5375_8_gram9 : Tree 12 := .close 22 0x543243514251324142a8438782a5a2545142425174a8427551848174a4b974a854a874a5ba84a4b9b4a9b4a8
private theorem box5375_8_gram9_checked : box5375_8_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_8_gram9_run (by decide +kernel)

private theorem box5375_8_gram10_run : box5375_8_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_8_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_8_gram8_right

private def box5375_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram8_right 0 0 6 8 (-68451477373796) false).map Grid.toRows)
private def box5375_8_gram10_left : Option (Grid 12) := box5375_8_gram10_leftRows.map Grid.ofRows
private theorem box5375_8_gram10_left_eq : splitChild? row5375Orientation.signs box5375_8_gram8_right 0 0 6 8 (-68451477373796) false = box5375_8_gram10_left := by decide +kernel

private def box5375_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram8_right 0 0 6 8 (-68451477373796) true).map Grid.toRows)
private def box5375_8_gram10_right : Option (Grid 12) := box5375_8_gram10_rightRows.map Grid.ofRows
private theorem box5375_8_gram10_right_eq : splitChild? row5375Orientation.signs box5375_8_gram8_right 0 0 6 8 (-68451477373796) true = box5375_8_gram10_right := by decide +kernel

private theorem box5375_8_gram11_run : box5375_8_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_8_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_8_gram10_left

private def box5375_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram10_left 0 0 10 11 (-62982772578697) false).map Grid.toRows)
private def box5375_8_gram11_left : Option (Grid 12) := box5375_8_gram11_leftRows.map Grid.ofRows
private theorem box5375_8_gram11_left_eq : splitChild? row5375Orientation.signs box5375_8_gram10_left 0 0 10 11 (-62982772578697) false = box5375_8_gram11_left := by decide +kernel

private def box5375_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram10_left 0 0 10 11 (-62982772578697) true).map Grid.toRows)
private def box5375_8_gram11_right : Option (Grid 12) := box5375_8_gram11_rightRows.map Grid.ofRows
private theorem box5375_8_gram11_right_eq : splitChild? row5375Orientation.signs box5375_8_gram10_left 0 0 10 11 (-62982772578697) true = box5375_8_gram11_right := by decide +kernel

private def box5375_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram11_left.bind (run row5375Orientation.signs 8 0x803181a6a173a3b7b37676a8a6b882b5a685a15471535162506265b8b5a8a6b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_8_gram12_run0 : Option (Grid 12) := box5375_8_gram12_run0Rows.map Grid.ofRows
private theorem box5375_8_gram12_run0_eq : (box5375_8_gram11_left.bind (run row5375Orientation.signs 8 0x803181a6a173a3b7b37676a8a6b882b5a685a15471535162506265b8b5a8a6b783b7b5a7a4b9b7a8b4a8)) = box5375_8_gram12_run0 := by decide +kernel

private def box5375_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram12_run0.bind (run row5375Orientation.signs 8 0x803181a6a173a3b7b37676a8a6b882b5a685a154715351625062))).map Grid.toRows)
private def box5375_8_gram12_run8 : Option (Grid 12) := box5375_8_gram12_run8Rows.map Grid.ofRows
private theorem box5375_8_gram12_run8_eq : (box5375_8_gram12_run0.bind (run row5375Orientation.signs 8 0x803181a6a173a3b7b37676a8a6b882b5a685a154715351625062)) = box5375_8_gram12_run8 := by decide +kernel

private def box5375_8_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram12_run8.bind (run row5375Orientation.signs 5 0x803181a6a173a3b7b376))).map Grid.toRows)
private def box5375_8_gram12_run16 : Option (Grid 12) := box5375_8_gram12_run16Rows.map Grid.ofRows
private theorem box5375_8_gram12_run16_eq : (box5375_8_gram12_run8.bind (run row5375Orientation.signs 5 0x803181a6a173a3b7b376)) = box5375_8_gram12_run16 := by decide +kernel

private theorem box5375_8_gram12_run : box5375_8_gram11_left.bind (run row5375Orientation.signs 21 0x803181a6a173a3b7b37676a8a6b882b5a685a15471535162506265b8b5a8a6b783b7b5a7a4b9b7a8b4a8) = box5375_8_gram12_run16 :=
  run_from_eq row5375Orientation.signs 8 13 0x803181a6a173a3b7b37676a8a6b882b5a685a15471535162506265b8b5a8a6b783b7b5a7a4b9b7a8b4a8 box5375_8_gram12_run0_eq (run_from_eq row5375Orientation.signs 8 5 0x803181a6a173a3b7b37676a8a6b882b5a685a154715351625062 box5375_8_gram12_run8_eq (box5375_8_gram12_run16_eq))

private def box5375_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram12_run16 0 0 6 8 (-91561698861648) false).map Grid.toRows)
private def box5375_8_gram12_left : Option (Grid 12) := box5375_8_gram12_leftRows.map Grid.ofRows
private theorem box5375_8_gram12_left_eq : splitChild? row5375Orientation.signs box5375_8_gram12_run16 0 0 6 8 (-91561698861648) false = box5375_8_gram12_left := by decide +kernel

private def box5375_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram12_run16 0 0 6 8 (-91561698861648) true).map Grid.toRows)
private def box5375_8_gram12_right : Option (Grid 12) := box5375_8_gram12_rightRows.map Grid.ofRows
private theorem box5375_8_gram12_right_eq : splitChild? row5375Orientation.signs box5375_8_gram12_run16 0 0 6 8 (-91561698861648) true = box5375_8_gram12_right := by decide +kernel

private def box5375_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram12_left.bind (run row5375Orientation.signs 8 0x40b840b5b0758075b06380625062605265b865a8))).map Grid.toRows)
private def box5375_8_gram13_run0 : Option (Grid 12) := box5375_8_gram13_run0Rows.map Grid.ofRows
private theorem box5375_8_gram13_run0_eq : (box5375_8_gram12_left.bind (run row5375Orientation.signs 8 0x40b840b5b0758075b06380625062605265b865a8)) = box5375_8_gram13_run0 := by decide +kernel

private def box5375_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram13_run0.bind (run row5375Orientation.signs 2 0x40b840b5))).map Grid.toRows)
private def box5375_8_gram13_run8 : Option (Grid 12) := box5375_8_gram13_run8Rows.map Grid.ofRows
private theorem box5375_8_gram13_run8_eq : (box5375_8_gram13_run0.bind (run row5375Orientation.signs 2 0x40b840b5)) = box5375_8_gram13_run8 := by decide +kernel

private theorem box5375_8_gram13_run : box5375_8_gram12_left.bind (run row5375Orientation.signs 10 0x40b840b5b0758075b06380625062605265b865a8) = box5375_8_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x40b840b5b0758075b06380625062605265b865a8 box5375_8_gram13_run0_eq (box5375_8_gram13_run8_eq)

def box5375_8_gram13 : Tree 12 := .close 10 0x40b840b5b0758075b06380625062605265b865a8
private theorem box5375_8_gram13_checked : box5375_8_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_8_gram13_run (by decide +kernel)

private def box5375_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram12_right.bind (run row5375Orientation.signs 8 0x8130831083a7a3878075506260528031837050b7b08781a6807580628261))).map Grid.toRows)
private def box5375_8_gram14_run0 : Option (Grid 12) := box5375_8_gram14_run0Rows.map Grid.ofRows
private theorem box5375_8_gram14_run0_eq : (box5375_8_gram12_right.bind (run row5375Orientation.signs 8 0x8130831083a7a3878075506260528031837050b7b08781a6807580628261)) = box5375_8_gram14_run0 := by decide +kernel

private def box5375_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram14_run0.bind (run row5375Orientation.signs 7 0x8130831083a7a387807550626052))).map Grid.toRows)
private def box5375_8_gram14_run8 : Option (Grid 12) := box5375_8_gram14_run8Rows.map Grid.ofRows
private theorem box5375_8_gram14_run8_eq : (box5375_8_gram14_run0.bind (run row5375Orientation.signs 7 0x8130831083a7a387807550626052)) = box5375_8_gram14_run8 := by decide +kernel

private theorem box5375_8_gram14_run : box5375_8_gram12_right.bind (run row5375Orientation.signs 15 0x8130831083a7a3878075506260528031837050b7b08781a6807580628261) = box5375_8_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x8130831083a7a3878075506260528031837050b7b08781a6807580628261 box5375_8_gram14_run0_eq (box5375_8_gram14_run8_eq)

def box5375_8_gram14 : Tree 12 := .close 15 0x8130831083a7a3878075506260528031837050b7b08781a6807580628261
private theorem box5375_8_gram14_checked : box5375_8_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_8_gram14_run (by decide +kernel)

def box5375_8_gram12 : Tree 12 := .split 21 0x803181a6a173a3b7b37676a8a6b882b5a685a15471535162506265b8b5a8a6b783b7b5a7a4b9b7a8b4a8 6 8 (-91561698861648) box5375_8_gram13 box5375_8_gram14
private theorem box5375_8_gram12_checked : box5375_8_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_8_gram12_run box5375_8_gram12_left_eq box5375_8_gram12_right_eq box5375_8_gram13_checked box5375_8_gram14_checked

private def box5375_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_8_gram15_run0 : Option (Grid 12) := box5375_8_gram15_run0Rows.map Grid.ofRows
private theorem box5375_8_gram15_run0_eq : (box5375_8_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_8_gram15_run0 := by decide +kernel

private def box5375_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310))).map Grid.toRows)
private def box5375_8_gram15_run8 : Option (Grid 12) := box5375_8_gram15_run8Rows.map Grid.ofRows
private theorem box5375_8_gram15_run8_eq : (box5375_8_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310)) = box5375_8_gram15_run8 := by decide +kernel

private theorem box5375_8_gram15_run : box5375_8_gram11_right.bind (run row5375Orientation.signs 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_8_gram15_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_8_gram15_run0_eq (box5375_8_gram15_run8_eq)

def box5375_8_gram15 : Tree 12 := .close 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_8_gram15_checked : box5375_8_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_8_gram15_run (by decide +kernel)

def box5375_8_gram11 : Tree 12 := .split 0 0x0 10 11 (-62982772578697) box5375_8_gram12 box5375_8_gram15
private theorem box5375_8_gram11_checked : box5375_8_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_8_gram11_run box5375_8_gram11_left_eq box5375_8_gram11_right_eq box5375_8_gram12_checked box5375_8_gram15_checked

private def box5375_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram10_right.bind (run row5375Orientation.signs 1 0xa685))).map Grid.toRows)
private def box5375_8_gram16_run0 : Option (Grid 12) := box5375_8_gram16_run0Rows.map Grid.ofRows
private theorem box5375_8_gram16_run0_eq : (box5375_8_gram10_right.bind (run row5375Orientation.signs 1 0xa685)) = box5375_8_gram16_run0 := by decide +kernel

private theorem box5375_8_gram16_run : box5375_8_gram10_right.bind (run row5375Orientation.signs 1 0xa685) = box5375_8_gram16_run0 :=
  box5375_8_gram16_run0_eq

private def box5375_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram16_run0 0 0 10 11 (-62982772578697) false).map Grid.toRows)
private def box5375_8_gram16_left : Option (Grid 12) := box5375_8_gram16_leftRows.map Grid.ofRows
private theorem box5375_8_gram16_left_eq : splitChild? row5375Orientation.signs box5375_8_gram16_run0 0 0 10 11 (-62982772578697) false = box5375_8_gram16_left := by decide +kernel

private def box5375_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram16_run0 0 0 10 11 (-62982772578697) true).map Grid.toRows)
private def box5375_8_gram16_right : Option (Grid 12) := box5375_8_gram16_rightRows.map Grid.ofRows
private theorem box5375_8_gram16_right_eq : splitChild? row5375Orientation.signs box5375_8_gram16_run0 0 0 10 11 (-62982772578697) true = box5375_8_gram16_right := by decide +kernel

private def box5375_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram16_left.bind (run row5375Orientation.signs 8 0x716376b3a3b7b37676b3b37676a8b5a883b7b5a7a4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_8_gram17_run0 : Option (Grid 12) := box5375_8_gram17_run0Rows.map Grid.ofRows
private theorem box5375_8_gram17_run0_eq : (box5375_8_gram16_left.bind (run row5375Orientation.signs 8 0x716376b3a3b7b37676b3b37676a8b5a883b7b5a7a4b9a6b865b8b7a8b5a8b4a8)) = box5375_8_gram17_run0 := by decide +kernel

private def box5375_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram17_run0.bind (run row5375Orientation.signs 8 0x716376b3a3b7b37676b3b37676a8b5a8))).map Grid.toRows)
private def box5375_8_gram17_run8 : Option (Grid 12) := box5375_8_gram17_run8Rows.map Grid.ofRows
private theorem box5375_8_gram17_run8_eq : (box5375_8_gram17_run0.bind (run row5375Orientation.signs 8 0x716376b3a3b7b37676b3b37676a8b5a8)) = box5375_8_gram17_run8 := by decide +kernel

private theorem box5375_8_gram17_run : box5375_8_gram16_left.bind (run row5375Orientation.signs 16 0x716376b3a3b7b37676b3b37676a8b5a883b7b5a7a4b9a6b865b8b7a8b5a8b4a8) = box5375_8_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 8 0x716376b3a3b7b37676b3b37676a8b5a883b7b5a7a4b9a6b865b8b7a8b5a8b4a8 box5375_8_gram17_run0_eq (box5375_8_gram17_run8_eq)

private def box5375_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram17_run8 0 0 6 8 (-45341255885944) false).map Grid.toRows)
private def box5375_8_gram17_left : Option (Grid 12) := box5375_8_gram17_leftRows.map Grid.ofRows
private theorem box5375_8_gram17_left_eq : splitChild? row5375Orientation.signs box5375_8_gram17_run8 0 0 6 8 (-45341255885944) false = box5375_8_gram17_left := by decide +kernel

private def box5375_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram17_run8 0 0 6 8 (-45341255885944) true).map Grid.toRows)
private def box5375_8_gram17_right : Option (Grid 12) := box5375_8_gram17_rightRows.map Grid.ofRows
private theorem box5375_8_gram17_right_eq : splitChild? row5375Orientation.signs box5375_8_gram17_run8 0 0 6 8 (-45341255885944) true = box5375_8_gram17_right := by decide +kernel

private def box5375_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram17_left.bind (run row5375Orientation.signs 8 0xb37696b750b7b072b06276a8b2868261a6b8))).map Grid.toRows)
private def box5375_8_gram18_run0 : Option (Grid 12) := box5375_8_gram18_run0Rows.map Grid.ofRows
private theorem box5375_8_gram18_run0_eq : (box5375_8_gram17_left.bind (run row5375Orientation.signs 8 0xb37696b750b7b072b06276a8b2868261a6b8)) = box5375_8_gram18_run0 := by decide +kernel

private def box5375_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram18_run0.bind (run row5375Orientation.signs 1 0xb376))).map Grid.toRows)
private def box5375_8_gram18_run8 : Option (Grid 12) := box5375_8_gram18_run8Rows.map Grid.ofRows
private theorem box5375_8_gram18_run8_eq : (box5375_8_gram18_run0.bind (run row5375Orientation.signs 1 0xb376)) = box5375_8_gram18_run8 := by decide +kernel

private theorem box5375_8_gram18_run : box5375_8_gram17_left.bind (run row5375Orientation.signs 9 0xb37696b750b7b072b06276a8b2868261a6b8) = box5375_8_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0xb37696b750b7b072b06276a8b2868261a6b8 box5375_8_gram18_run0_eq (box5375_8_gram18_run8_eq)

private def box5375_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram18_run8 0 0 10 11 (-83358641669000) false).map Grid.toRows)
private def box5375_8_gram18_left : Option (Grid 12) := box5375_8_gram18_leftRows.map Grid.ofRows
private theorem box5375_8_gram18_left_eq : splitChild? row5375Orientation.signs box5375_8_gram18_run8 0 0 10 11 (-83358641669000) false = box5375_8_gram18_left := by decide +kernel

private def box5375_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_8_gram18_run8 0 0 10 11 (-83358641669000) true).map Grid.toRows)
private def box5375_8_gram18_right : Option (Grid 12) := box5375_8_gram18_rightRows.map Grid.ofRows
private theorem box5375_8_gram18_right_eq : splitChild? row5375Orientation.signs box5375_8_gram18_run8 0 0 10 11 (-83358641669000) true = box5375_8_gram18_right := by decide +kernel

private def box5375_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram18_left.bind (run row5375Orientation.signs 8 0xb19491849172b162816298bab4a898b792b792b682b5b17397ba96baa4b9b7a8b5a8))).map Grid.toRows)
private def box5375_8_gram19_run0 : Option (Grid 12) := box5375_8_gram19_run0Rows.map Grid.ofRows
private theorem box5375_8_gram19_run0_eq : (box5375_8_gram18_left.bind (run row5375Orientation.signs 8 0xb19491849172b162816298bab4a898b792b792b682b5b17397ba96baa4b9b7a8b5a8)) = box5375_8_gram19_run0 := by decide +kernel

private def box5375_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram19_run0.bind (run row5375Orientation.signs 8 0xb19491849172b162816298bab4a898b792b7))).map Grid.toRows)
private def box5375_8_gram19_run8 : Option (Grid 12) := box5375_8_gram19_run8Rows.map Grid.ofRows
private theorem box5375_8_gram19_run8_eq : (box5375_8_gram19_run0.bind (run row5375Orientation.signs 8 0xb19491849172b162816298bab4a898b792b7)) = box5375_8_gram19_run8 := by decide +kernel

private def box5375_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram19_run8.bind (run row5375Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5375_8_gram19_run16 : Option (Grid 12) := box5375_8_gram19_run16Rows.map Grid.ofRows
private theorem box5375_8_gram19_run16_eq : (box5375_8_gram19_run8.bind (run row5375Orientation.signs 1 0xb194)) = box5375_8_gram19_run16 := by decide +kernel

private theorem box5375_8_gram19_run : box5375_8_gram18_left.bind (run row5375Orientation.signs 17 0xb19491849172b162816298bab4a898b792b792b682b5b17397ba96baa4b9b7a8b5a8) = box5375_8_gram19_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0xb19491849172b162816298bab4a898b792b792b682b5b17397ba96baa4b9b7a8b5a8 box5375_8_gram19_run0_eq (run_from_eq row5375Orientation.signs 8 1 0xb19491849172b162816298bab4a898b792b7 box5375_8_gram19_run8_eq (box5375_8_gram19_run16_eq))

def box5375_8_gram19 : Tree 12 := .close 17 0xb19491849172b162816298bab4a898b792b792b682b5b17397ba96baa4b9b7a8b5a8
private theorem box5375_8_gram19_checked : box5375_8_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box5375_8_gram19_run (by decide +kernel)

private def box5375_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram18_right.bind (run row5375Orientation.signs 8 0xb054b453b0625062604164314031431040b5b285b075506265b864b854b8b5a8b4a8))).map Grid.toRows)
private def box5375_8_gram20_run0 : Option (Grid 12) := box5375_8_gram20_run0Rows.map Grid.ofRows
private theorem box5375_8_gram20_run0_eq : (box5375_8_gram18_right.bind (run row5375Orientation.signs 8 0xb054b453b0625062604164314031431040b5b285b075506265b864b854b8b5a8b4a8)) = box5375_8_gram20_run0 := by decide +kernel

private def box5375_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram20_run0.bind (run row5375Orientation.signs 8 0xb054b453b0625062604164314031431040b5))).map Grid.toRows)
private def box5375_8_gram20_run8 : Option (Grid 12) := box5375_8_gram20_run8Rows.map Grid.ofRows
private theorem box5375_8_gram20_run8_eq : (box5375_8_gram20_run0.bind (run row5375Orientation.signs 8 0xb054b453b0625062604164314031431040b5)) = box5375_8_gram20_run8 := by decide +kernel

private def box5375_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram20_run8.bind (run row5375Orientation.signs 1 0xb054))).map Grid.toRows)
private def box5375_8_gram20_run16 : Option (Grid 12) := box5375_8_gram20_run16Rows.map Grid.ofRows
private theorem box5375_8_gram20_run16_eq : (box5375_8_gram20_run8.bind (run row5375Orientation.signs 1 0xb054)) = box5375_8_gram20_run16 := by decide +kernel

private theorem box5375_8_gram20_run : box5375_8_gram18_right.bind (run row5375Orientation.signs 17 0xb054b453b0625062604164314031431040b5b285b075506265b864b854b8b5a8b4a8) = box5375_8_gram20_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0xb054b453b0625062604164314031431040b5b285b075506265b864b854b8b5a8b4a8 box5375_8_gram20_run0_eq (run_from_eq row5375Orientation.signs 8 1 0xb054b453b0625062604164314031431040b5 box5375_8_gram20_run8_eq (box5375_8_gram20_run16_eq))

def box5375_8_gram20 : Tree 12 := .close 17 0xb054b453b0625062604164314031431040b5b285b075506265b864b854b8b5a8b4a8
private theorem box5375_8_gram20_checked : box5375_8_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box5375_8_gram20_run (by decide +kernel)

def box5375_8_gram18 : Tree 12 := .split 9 0xb37696b750b7b072b06276a8b2868261a6b8 10 11 (-83358641669000) box5375_8_gram19 box5375_8_gram20
private theorem box5375_8_gram18_checked : box5375_8_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box5375_8_gram18_run box5375_8_gram18_left_eq box5375_8_gram18_right_eq box5375_8_gram19_checked box5375_8_gram20_checked

private def box5375_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram17_right.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a385836582658162a6b865b864b8b186a6858265))).map Grid.toRows)
private def box5375_8_gram21_run0 : Option (Grid 12) := box5375_8_gram21_run0Rows.map Grid.ofRows
private theorem box5375_8_gram21_run0_eq : (box5375_8_gram17_right.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a385836582658162a6b865b864b8b186a6858265)) = box5375_8_gram21_run0 := by decide +kernel

private def box5375_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram21_run0.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a3858365))).map Grid.toRows)
private def box5375_8_gram21_run8 : Option (Grid 12) := box5375_8_gram21_run8Rows.map Grid.ofRows
private theorem box5375_8_gram21_run8_eq : (box5375_8_gram21_run0.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a3858365)) = box5375_8_gram21_run8 := by decide +kernel

private def box5375_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram21_run8.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162))).map Grid.toRows)
private def box5375_8_gram21_run16 : Option (Grid 12) := box5375_8_gram21_run16Rows.map Grid.ofRows
private theorem box5375_8_gram21_run16_eq : (box5375_8_gram21_run8.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162)) = box5375_8_gram21_run16 := by decide +kernel

private def box5375_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram21_run16.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b7))).map Grid.toRows)
private def box5375_8_gram21_run24 : Option (Grid 12) := box5375_8_gram21_run24Rows.map Grid.ofRows
private theorem box5375_8_gram21_run24_eq : (box5375_8_gram21_run16.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b7)) = box5375_8_gram21_run24 := by decide +kernel

private def box5375_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram21_run24.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186))).map Grid.toRows)
private def box5375_8_gram21_run32 : Option (Grid 12) := box5375_8_gram21_run32Rows.map Grid.ofRows
private theorem box5375_8_gram21_run32_eq : (box5375_8_gram21_run24.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186)) = box5375_8_gram21_run32 := by decide +kernel

private def box5375_8_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram21_run32.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130))).map Grid.toRows)
private def box5375_8_gram21_run40 : Option (Grid 12) := box5375_8_gram21_run40Rows.map Grid.ofRows
private theorem box5375_8_gram21_run40_eq : (box5375_8_gram21_run32.bind (run row5375Orientation.signs 8 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130)) = box5375_8_gram21_run40 := by decide +kernel

private def box5375_8_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram21_run40.bind (run row5375Orientation.signs 7 0xa1b9b1a9a1b691a6b1849184a154))).map Grid.toRows)
private def box5375_8_gram21_run48 : Option (Grid 12) := box5375_8_gram21_run48Rows.map Grid.ofRows
private theorem box5375_8_gram21_run48_eq : (box5375_8_gram21_run40.bind (run row5375Orientation.signs 7 0xa1b9b1a9a1b691a6b1849184a154)) = box5375_8_gram21_run48 := by decide +kernel

private theorem box5375_8_gram21_run : box5375_8_gram17_right.bind (run row5375Orientation.signs 55 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a385836582658162a6b865b864b8b186a6858265) = box5375_8_gram21_run48 :=
  run_from_eq row5375Orientation.signs 8 47 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a385836582658162a6b865b864b8b186a6858265 box5375_8_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 39 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a3858365 box5375_8_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 31 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162 box5375_8_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 23 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b7 box5375_8_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 15 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186 box5375_8_gram21_run32_eq (run_from_eq row5375Orientation.signs 8 7 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130 box5375_8_gram21_run40_eq (box5375_8_gram21_run48_eq))))))

def box5375_8_gram21 : Tree 12 := .close 55 0xa1b9b1a9a1b691a6b1849184a1546154b1628162b4526452514242512130321096ba42b832b7a68798b6b2865186b37651a476b38261213096ba76a896b732b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a385836582658162a6b865b864b8b186a6858265
private theorem box5375_8_gram21_checked : box5375_8_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box5375_8_gram21_run (by decide +kernel)

def box5375_8_gram17 : Tree 12 := .split 16 0x716376b3a3b7b37676b3b37676a8b5a883b7b5a7a4b9a6b865b8b7a8b5a8b4a8 6 8 (-45341255885944) box5375_8_gram18 box5375_8_gram21
private theorem box5375_8_gram17_checked : box5375_8_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box5375_8_gram17_run box5375_8_gram17_left_eq box5375_8_gram17_right_eq box5375_8_gram18_checked box5375_8_gram21_checked

private def box5375_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram16_right.bind (run row5375Orientation.signs 8 0x632121306120321021b6b2858261b184816282b5b495b5a8b5a7))).map Grid.toRows)
private def box5375_8_gram22_run0 : Option (Grid 12) := box5375_8_gram22_run0Rows.map Grid.ofRows
private theorem box5375_8_gram22_run0_eq : (box5375_8_gram16_right.bind (run row5375Orientation.signs 8 0x632121306120321021b6b2858261b184816282b5b495b5a8b5a7)) = box5375_8_gram22_run0 := by decide +kernel

private def box5375_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_8_gram22_run0.bind (run row5375Orientation.signs 5 0x632121306120321021b6))).map Grid.toRows)
private def box5375_8_gram22_run8 : Option (Grid 12) := box5375_8_gram22_run8Rows.map Grid.ofRows
private theorem box5375_8_gram22_run8_eq : (box5375_8_gram22_run0.bind (run row5375Orientation.signs 5 0x632121306120321021b6)) = box5375_8_gram22_run8 := by decide +kernel

private theorem box5375_8_gram22_run : box5375_8_gram16_right.bind (run row5375Orientation.signs 13 0x632121306120321021b6b2858261b184816282b5b495b5a8b5a7) = box5375_8_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x632121306120321021b6b2858261b184816282b5b495b5a8b5a7 box5375_8_gram22_run0_eq (box5375_8_gram22_run8_eq)

def box5375_8_gram22 : Tree 12 := .close 13 0x632121306120321021b6b2858261b184816282b5b495b5a8b5a7
private theorem box5375_8_gram22_checked : box5375_8_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box5375_8_gram22_run (by decide +kernel)

def box5375_8_gram16 : Tree 12 := .split 1 0xa685 10 11 (-62982772578697) box5375_8_gram17 box5375_8_gram22
private theorem box5375_8_gram16_checked : box5375_8_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_8_gram16_run box5375_8_gram16_left_eq box5375_8_gram16_right_eq box5375_8_gram17_checked box5375_8_gram22_checked

def box5375_8_gram10 : Tree 12 := .split 0 0x0 6 8 (-68451477373796) box5375_8_gram11 box5375_8_gram16
private theorem box5375_8_gram10_checked : box5375_8_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_8_gram10_run box5375_8_gram10_left_eq box5375_8_gram10_right_eq box5375_8_gram11_checked box5375_8_gram16_checked

def box5375_8_gram8 : Tree 12 := .split 17 0x60322130321021303210326121303210326121303210326121303210326121303210 10 11 (-103734510759302) box5375_8_gram9 box5375_8_gram10
private theorem box5375_8_gram8_checked : box5375_8_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_8_gram8_run box5375_8_gram8_left_eq box5375_8_gram8_right_eq box5375_8_gram9_checked box5375_8_gram10_checked

def box5375_8_gram0 : Tree 12 := .split 8 0x74a8ba87b07351633261403121305120 6 8 (-114671920349500) box5375_8_gram1 box5375_8_gram8
private theorem box5375_8_gram0_checked : box5375_8_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_8_start = true :=
  Tree.checkToFrom_split_eq box5375_8_gram0_run box5375_8_gram0_left_eq box5375_8_gram0_right_eq box5375_8_gram1_checked box5375_8_gram8_checked

def box5375_8 : CoherenceTree 12 := .box box5375_8_gram0

theorem box5375_8_checked : box5375_8.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5375_8_gram0)
    box5375_8_start_eq box5375_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
