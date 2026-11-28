module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram213_left.bind (run row12112Orientation.signs 2 0x75637263))).map Grid.toRows)
private def box12112_27_gram214_run0 : Option (Grid 12) := box12112_27_gram214_run0Rows.map Grid.ofRows
private theorem box12112_27_gram214_run0_eq : (box12112_27_gram213_left.bind (run row12112Orientation.signs 2 0x75637263)) = box12112_27_gram214_run0 := by decide +kernel

private theorem box12112_27_gram214_run : box12112_27_gram213_left.bind (run row12112Orientation.signs 2 0x75637263) = box12112_27_gram214_run0 :=
  box12112_27_gram214_run0_eq

private def box12112_27_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram214_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram214_left : Option (Grid 12) := box12112_27_gram214_leftRows.map Grid.ofRows
private theorem box12112_27_gram214_left_eq : splitChild? row12112Orientation.signs box12112_27_gram214_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram214_left := by decide +kernel

private def box12112_27_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram214_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram214_right : Option (Grid 12) := box12112_27_gram214_rightRows.map Grid.ofRows
private theorem box12112_27_gram214_right_eq : splitChild? row12112Orientation.signs box12112_27_gram214_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram214_right := by decide +kernel

private def box12112_27_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram214_left.bind (run row12112Orientation.signs 6 0x713272857532928672838632))).map Grid.toRows)
private def box12112_27_gram215_run0 : Option (Grid 12) := box12112_27_gram215_run0Rows.map Grid.ofRows
private theorem box12112_27_gram215_run0_eq : (box12112_27_gram214_left.bind (run row12112Orientation.signs 6 0x713272857532928672838632)) = box12112_27_gram215_run0 := by decide +kernel

private theorem box12112_27_gram215_run : box12112_27_gram214_left.bind (run row12112Orientation.signs 6 0x713272857532928672838632) = box12112_27_gram215_run0 :=
  box12112_27_gram215_run0_eq

private def box12112_27_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram215_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram215_left : Option (Grid 12) := box12112_27_gram215_leftRows.map Grid.ofRows
private theorem box12112_27_gram215_left_eq : splitChild? row12112Orientation.signs box12112_27_gram215_run0 0 0 2 3 (34420791643567) false = box12112_27_gram215_left := by decide +kernel

private def box12112_27_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram215_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram215_right : Option (Grid 12) := box12112_27_gram215_rightRows.map Grid.ofRows
private theorem box12112_27_gram215_right_eq : splitChild? row12112Orientation.signs box12112_27_gram215_run0 0 0 2 3 (34420791643567) true = box12112_27_gram215_right := by decide +kernel

private def box12112_27_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram215_left.bind (run row12112Orientation.signs 4 0x7285753272832130))).map Grid.toRows)
private def box12112_27_gram216_run0 : Option (Grid 12) := box12112_27_gram216_run0Rows.map Grid.ofRows
private theorem box12112_27_gram216_run0_eq : (box12112_27_gram215_left.bind (run row12112Orientation.signs 4 0x7285753272832130)) = box12112_27_gram216_run0 := by decide +kernel

private theorem box12112_27_gram216_run : box12112_27_gram215_left.bind (run row12112Orientation.signs 4 0x7285753272832130) = box12112_27_gram216_run0 :=
  box12112_27_gram216_run0_eq

private def box12112_27_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram216_run0 0 0 3 6 (-20688045019044) false).map Grid.toRows)
private def box12112_27_gram216_left : Option (Grid 12) := box12112_27_gram216_leftRows.map Grid.ofRows
private theorem box12112_27_gram216_left_eq : splitChild? row12112Orientation.signs box12112_27_gram216_run0 0 0 3 6 (-20688045019044) false = box12112_27_gram216_left := by decide +kernel

private def box12112_27_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram216_run0 0 0 3 6 (-20688045019044) true).map Grid.toRows)
private def box12112_27_gram216_right : Option (Grid 12) := box12112_27_gram216_rightRows.map Grid.ofRows
private theorem box12112_27_gram216_right_eq : splitChild? row12112Orientation.signs box12112_27_gram216_run0 0 0 3 6 (-20688045019044) true = box12112_27_gram216_right := by decide +kernel

private def box12112_27_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram216_left.bind (run row12112Orientation.signs 4 0x7632653261326032))).map Grid.toRows)
private def box12112_27_gram217_run0 : Option (Grid 12) := box12112_27_gram217_run0Rows.map Grid.ofRows
private theorem box12112_27_gram217_run0_eq : (box12112_27_gram216_left.bind (run row12112Orientation.signs 4 0x7632653261326032)) = box12112_27_gram217_run0 := by decide +kernel

private theorem box12112_27_gram217_run : box12112_27_gram216_left.bind (run row12112Orientation.signs 4 0x7632653261326032) = box12112_27_gram217_run0 :=
  box12112_27_gram217_run0_eq

private def box12112_27_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram217_run0 0 0 2 8 (-158129701151939) false).map Grid.toRows)
private def box12112_27_gram217_left : Option (Grid 12) := box12112_27_gram217_leftRows.map Grid.ofRows
private theorem box12112_27_gram217_left_eq : splitChild? row12112Orientation.signs box12112_27_gram217_run0 0 0 2 8 (-158129701151939) false = box12112_27_gram217_left := by decide +kernel

private def box12112_27_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram217_run0 0 0 2 8 (-158129701151939) true).map Grid.toRows)
private def box12112_27_gram217_right : Option (Grid 12) := box12112_27_gram217_rightRows.map Grid.ofRows
private theorem box12112_27_gram217_right_eq : splitChild? row12112Orientation.signs box12112_27_gram217_run0 0 0 2 8 (-158129701151939) true = box12112_27_gram217_right := by decide +kernel

private def box12112_27_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram217_left.bind (run row12112Orientation.signs 32 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b37261979783b263b3729365b2639582b372b263b372b263b3729271b263b372b263b37271327285a1947563b263917265329286b376768372835382508286528632))).map Grid.toRows)
private def box12112_27_gram218_run0 : Option (Grid 12) := box12112_27_gram218_run0Rows.map Grid.ofRows
private theorem box12112_27_gram218_run0_eq : (box12112_27_gram217_left.bind (run row12112Orientation.signs 32 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b37261979783b263b3729365b2639582b372b263b372b263b3729271b263b372b263b37271327285a1947563b263917265329286b376768372835382508286528632)) = box12112_27_gram218_run0 := by decide +kernel

private def box12112_27_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram218_run0.bind (run row12112Orientation.signs 16 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b372))).map Grid.toRows)
private def box12112_27_gram218_run32 : Option (Grid 12) := box12112_27_gram218_run32Rows.map Grid.ofRows
private theorem box12112_27_gram218_run32_eq : (box12112_27_gram218_run0.bind (run row12112Orientation.signs 16 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b372)) = box12112_27_gram218_run32 := by decide +kernel

private theorem box12112_27_gram218_run : box12112_27_gram217_left.bind (run row12112Orientation.signs 48 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b37261979783b263b3729365b2639582b372b263b372b263b3729271b263b372b263b37271327285a1947563b263917265329286b376768372835382508286528632) = box12112_27_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b37261979783b263b3729365b2639582b372b263b372b263b3729271b263b372b263b37271327285a1947563b263917265329286b376768372835382508286528632 box12112_27_gram218_run0_eq (box12112_27_gram218_run32_eq)

private def box12112_27_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram218_run32 0 0 2 3 (31325438190885) false).map Grid.toRows)
private def box12112_27_gram218_left : Option (Grid 12) := box12112_27_gram218_leftRows.map Grid.ofRows
private theorem box12112_27_gram218_left_eq : splitChild? row12112Orientation.signs box12112_27_gram218_run32 0 0 2 3 (31325438190885) false = box12112_27_gram218_left := by decide +kernel

private def box12112_27_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram218_run32 0 0 2 3 (31325438190885) true).map Grid.toRows)
private def box12112_27_gram218_right : Option (Grid 12) := box12112_27_gram218_rightRows.map Grid.ofRows
private theorem box12112_27_gram218_right_eq : splitChild? row12112Orientation.signs box12112_27_gram218_run32 0 0 2 3 (31325438190885) true = box12112_27_gram218_right := by decide +kernel

private def box12112_27_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram218_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872b3726532b132a941a15051baa0b8a0b7a8b5b1a57283b563b26381635163b0635382b872b372a1729172506286526532b13271326132803270326032a7212130))).map Grid.toRows)
private def box12112_27_gram219_run0 : Option (Grid 12) := box12112_27_gram219_run0Rows.map Grid.ofRows
private theorem box12112_27_gram219_run0_eq : (box12112_27_gram218_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872b3726532b132a941a15051baa0b8a0b7a8b5b1a57283b563b26381635163b0635382b872b372a1729172506286526532b13271326132803270326032a7212130)) = box12112_27_gram219_run0 := by decide +kernel

private def box12112_27_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram219_run0.bind (run row12112Orientation.signs 22 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872))).map Grid.toRows)
private def box12112_27_gram219_run32 : Option (Grid 12) := box12112_27_gram219_run32Rows.map Grid.ofRows
private theorem box12112_27_gram219_run32_eq : (box12112_27_gram219_run0.bind (run row12112Orientation.signs 22 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872)) = box12112_27_gram219_run32 := by decide +kernel

private theorem box12112_27_gram219_run : box12112_27_gram218_left.bind (run row12112Orientation.signs 54 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872b3726532b132a941a15051baa0b8a0b7a8b5b1a57283b563b26381635163b0635382b872b372a1729172506286526532b13271326132803270326032a7212130) = box12112_27_gram219_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872b3726532b132a941a15051baa0b8a0b7a8b5b1a57283b563b26381635163b0635382b872b372a1729172506286526532b13271326132803270326032a7212130 box12112_27_gram219_run0_eq (box12112_27_gram219_run32_eq)

def box12112_27_gram219 : Tree 12 := .close 54 0x21a3a163a653a253a3b2b372a372a251a721a321a150a31051baa1b8a0b8a8b5b1a5a194b563b263b063b872b3726532b132a941a15051baa0b8a0b7a8b5b1a57283b563b26381635163b0635382b872b372a1729172506286526532b13271326132803270326032a7212130
private theorem box12112_27_gram219_checked : box12112_27_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram219_run (by decide +kernel)

private def box12112_27_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram218_right.bind (run row12112Orientation.signs 18 0x51baa1b88196a8b5b1a5b863b56351635382b372865286326532b1328132613251322130))).map Grid.toRows)
private def box12112_27_gram220_run0 : Option (Grid 12) := box12112_27_gram220_run0Rows.map Grid.ofRows
private theorem box12112_27_gram220_run0_eq : (box12112_27_gram218_right.bind (run row12112Orientation.signs 18 0x51baa1b88196a8b5b1a5b863b56351635382b372865286326532b1328132613251322130)) = box12112_27_gram220_run0 := by decide +kernel

private theorem box12112_27_gram220_run : box12112_27_gram218_right.bind (run row12112Orientation.signs 18 0x51baa1b88196a8b5b1a5b863b56351635382b372865286326532b1328132613251322130) = box12112_27_gram220_run0 :=
  box12112_27_gram220_run0_eq

def box12112_27_gram220 : Tree 12 := .close 18 0x51baa1b88196a8b5b1a5b863b56351635382b372865286326532b1328132613251322130
private theorem box12112_27_gram220_checked : box12112_27_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram220_run (by decide +kernel)

def box12112_27_gram218 : Tree 12 := .split 48 0xa285b263b372a051a8b5b563b2635163b872b372b863b263b372b263b163b37261979783b263b3729365b2639582b372b263b372b263b3729271b263b372b263b37271327285a1947563b263917265329286b376768372835382508286528632 2 3 (31325438190885) box12112_27_gram219 box12112_27_gram220
private theorem box12112_27_gram218_checked : box12112_27_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram218_run box12112_27_gram218_left_eq box12112_27_gram218_right_eq box12112_27_gram219_checked box12112_27_gram220_checked

private def box12112_27_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram217_right.bind (run row12112Orientation.signs 32 0xa6b3a653b372a321a150a31051baa0b8a3b7a2b7a8b5b1a5b563b263b163b063b872b372a052b132a051a721a194b863b263b1635163b37291725062653271329286b276a285768372835382508286328032))).map Grid.toRows)
private def box12112_27_gram221_run0 : Option (Grid 12) := box12112_27_gram221_run0Rows.map Grid.ofRows
private theorem box12112_27_gram221_run0_eq : (box12112_27_gram217_right.bind (run row12112Orientation.signs 32 0xa6b3a653b372a321a150a31051baa0b8a3b7a2b7a8b5b1a5b563b263b163b063b872b372a052b132a051a721a194b863b263b1635163b37291725062653271329286b276a285768372835382508286328032)) = box12112_27_gram221_run0 := by decide +kernel

private def box12112_27_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram221_run0.bind (run row12112Orientation.signs 9 0xa6b3a653b372a321a150a31051baa0b8a3b7))).map Grid.toRows)
private def box12112_27_gram221_run32 : Option (Grid 12) := box12112_27_gram221_run32Rows.map Grid.ofRows
private theorem box12112_27_gram221_run32_eq : (box12112_27_gram221_run0.bind (run row12112Orientation.signs 9 0xa6b3a653b372a321a150a31051baa0b8a3b7)) = box12112_27_gram221_run32 := by decide +kernel

private theorem box12112_27_gram221_run : box12112_27_gram217_right.bind (run row12112Orientation.signs 41 0xa6b3a653b372a321a150a31051baa0b8a3b7a2b7a8b5b1a5b563b263b163b063b872b372a052b132a051a721a194b863b263b1635163b37291725062653271329286b276a285768372835382508286328032) = box12112_27_gram221_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa6b3a653b372a321a150a31051baa0b8a3b7a2b7a8b5b1a5b563b263b163b063b872b372a052b132a051a721a194b863b263b1635163b37291725062653271329286b276a285768372835382508286328032 box12112_27_gram221_run0_eq (box12112_27_gram221_run32_eq)

def box12112_27_gram221 : Tree 12 := .close 41 0xa6b3a653b372a321a150a31051baa0b8a3b7a2b7a8b5b1a5b563b263b163b063b872b372a052b132a051a721a194b863b263b1635163b37291725062653271329286b276a285768372835382508286328032
private theorem box12112_27_gram221_checked : box12112_27_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram221_run (by decide +kernel)

def box12112_27_gram217 : Tree 12 := .split 4 0x7632653261326032 2 8 (-158129701151939) box12112_27_gram218 box12112_27_gram221
private theorem box12112_27_gram217_checked : box12112_27_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram217_run box12112_27_gram217_left_eq box12112_27_gram217_right_eq box12112_27_gram218_checked box12112_27_gram221_checked

private def box12112_27_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram216_right.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b263b3729172713272857563b263a0529286b376506286527632653261326032))).map Grid.toRows)
private def box12112_27_gram222_run0 : Option (Grid 12) := box12112_27_gram222_run0Rows.map Grid.ofRows
private theorem box12112_27_gram222_run0_eq : (box12112_27_gram216_right.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b263b3729172713272857563b263a0529286b376506286527632653261326032)) = box12112_27_gram222_run0 := by decide +kernel

private def box12112_27_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram222_run0.bind (run row12112Orientation.signs 9 0xa8b5b863b563b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_27_gram222_run32 : Option (Grid 12) := box12112_27_gram222_run32Rows.map Grid.ofRows
private theorem box12112_27_gram222_run32_eq : (box12112_27_gram222_run0.bind (run row12112Orientation.signs 9 0xa8b5b863b563b263b372b263b372b263b372)) = box12112_27_gram222_run32 := by decide +kernel

private theorem box12112_27_gram222_run : box12112_27_gram216_right.bind (run row12112Orientation.signs 41 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b263b3729172713272857563b263a0529286b376506286527632653261326032) = box12112_27_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b263b3729172713272857563b263a0529286b376506286527632653261326032 box12112_27_gram222_run0_eq (box12112_27_gram222_run32_eq)

private def box12112_27_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram222_run32 0 0 2 8 (-158129701151939) false).map Grid.toRows)
private def box12112_27_gram222_left : Option (Grid 12) := box12112_27_gram222_leftRows.map Grid.ofRows
private theorem box12112_27_gram222_left_eq : splitChild? row12112Orientation.signs box12112_27_gram222_run32 0 0 2 8 (-158129701151939) false = box12112_27_gram222_left := by decide +kernel

private def box12112_27_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram222_run32 0 0 2 8 (-158129701151939) true).map Grid.toRows)
private def box12112_27_gram222_right : Option (Grid 12) := box12112_27_gram222_rightRows.map Grid.ofRows
private theorem box12112_27_gram222_right_eq : splitChild? row12112Orientation.signs box12112_27_gram222_run32 0 0 2 8 (-158129701151939) true = box12112_27_gram222_right := by decide +kernel

private def box12112_27_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram222_left.bind (run row12112Orientation.signs 32 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194b5637563b2635163b0639582b872b372a17291726532b13271329271a0519286a2857285a1947683758372839183b2638163516353825082b372865286328032))).map Grid.toRows)
private def box12112_27_gram223_run0 : Option (Grid 12) := box12112_27_gram223_run0Rows.map Grid.ofRows
private theorem box12112_27_gram223_run0_eq : (box12112_27_gram222_left.bind (run row12112Orientation.signs 32 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194b5637563b2635163b0639582b872b372a17291726532b13271329271a0519286a2857285a1947683758372839183b2638163516353825082b372865286328032)) = box12112_27_gram223_run0 := by decide +kernel

private def box12112_27_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram223_run0.bind (run row12112Orientation.signs 32 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194))).map Grid.toRows)
private def box12112_27_gram223_run32 : Option (Grid 12) := box12112_27_gram223_run32Rows.map Grid.ofRows
private theorem box12112_27_gram223_run32_eq : (box12112_27_gram223_run0.bind (run row12112Orientation.signs 32 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194)) = box12112_27_gram223_run32 := by decide +kernel

private def box12112_27_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram223_run32.bind (run row12112Orientation.signs 14 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941))).map Grid.toRows)
private def box12112_27_gram223_run64 : Option (Grid 12) := box12112_27_gram223_run64Rows.map Grid.ofRows
private theorem box12112_27_gram223_run64_eq : (box12112_27_gram223_run32.bind (run row12112Orientation.signs 14 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941)) = box12112_27_gram223_run64 := by decide +kernel

private theorem box12112_27_gram223_run : box12112_27_gram222_left.bind (run row12112Orientation.signs 78 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194b5637563b2635163b0639582b872b372a17291726532b13271329271a0519286a2857285a1947683758372839183b2638163516353825082b372865286328032) = box12112_27_gram223_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194b5637563b2635163b0639582b872b372a17291726532b13271329271a0519286a2857285a1947683758372839183b2638163516353825082b372865286328032 box12112_27_gram223_run0_eq (run_from_eq row12112Orientation.signs 32 14 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194 box12112_27_gram223_run32_eq (box12112_27_gram223_run64_eq))

def box12112_27_gram223 : Tree 12 := .close 78 0xa194a163a953a653a3b29582b372a3729172a732a2b19271a251a941a321a150a31051baa0b8a3b7a8b5b1a5a2859365a1949783b563b263b0639582b872b372b1327132b0329271a051a941a15051baa0b8a8b5b1a572859365a194b5637563b2635163b0639582b872b372a17291726532b13271329271a0519286a2857285a1947683758372839183b2638163516353825082b372865286328032
private theorem box12112_27_gram223_checked : box12112_27_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram223_run (by decide +kernel)

private def box12112_27_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram222_right.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b5635163b872b372b1729172653292867283816353828632))).map Grid.toRows)
private def box12112_27_gram224_run0 : Option (Grid 12) := box12112_27_gram224_run0Rows.map Grid.ofRows
private theorem box12112_27_gram224_run0_eq : (box12112_27_gram222_right.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b5635163b872b372b1729172653292867283816353828632)) = box12112_27_gram224_run0 := by decide +kernel

private theorem box12112_27_gram224_run : box12112_27_gram222_right.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b5635163b872b372b1729172653292867283816353828632) = box12112_27_gram224_run0 :=
  box12112_27_gram224_run0_eq

def box12112_27_gram224 : Tree 12 := .close 17 0x51baa1b8a8b5b1a5a194b5635163b872b372b1729172653292867283816353828632
private theorem box12112_27_gram224_checked : box12112_27_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram224_run (by decide +kernel)

def box12112_27_gram222 : Tree 12 := .split 41 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b263b3729172713272857563b263a0529286b376506286527632653261326032 2 8 (-158129701151939) box12112_27_gram223 box12112_27_gram224
private theorem box12112_27_gram222_checked : box12112_27_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram222_run box12112_27_gram222_left_eq box12112_27_gram222_right_eq box12112_27_gram223_checked box12112_27_gram224_checked

def box12112_27_gram216 : Tree 12 := .split 4 0x7285753272832130 3 6 (-20688045019044) box12112_27_gram217 box12112_27_gram222
private theorem box12112_27_gram216_checked : box12112_27_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram216_run box12112_27_gram216_left_eq box12112_27_gram216_right_eq box12112_27_gram217_checked box12112_27_gram222_checked

private def box12112_27_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram215_right.bind (run row12112Orientation.signs 32 0x61946481819686918491619781969783918371839362763292716197819692867285768372839183936286528152863275326532813271326132513292712130))).map Grid.toRows)
private def box12112_27_gram225_run0 : Option (Grid 12) := box12112_27_gram225_run0Rows.map Grid.ofRows
private theorem box12112_27_gram225_run0_eq : (box12112_27_gram215_right.bind (run row12112Orientation.signs 32 0x61946481819686918491619781969783918371839362763292716197819692867285768372839183936286528152863275326532813271326132513292712130)) = box12112_27_gram225_run0 := by decide +kernel

private theorem box12112_27_gram225_run : box12112_27_gram215_right.bind (run row12112Orientation.signs 32 0x61946481819686918491619781969783918371839362763292716197819692867285768372839183936286528152863275326532813271326132513292712130) = box12112_27_gram225_run0 :=
  box12112_27_gram225_run0_eq

def box12112_27_gram225 : Tree 12 := .close 32 0x61946481819686918491619781969783918371839362763292716197819692867285768372839183936286528152863275326532813271326132513292712130
private theorem box12112_27_gram225_checked : box12112_27_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram225_run (by decide +kernel)

def box12112_27_gram215 : Tree 12 := .split 6 0x713272857532928672838632 2 3 (34420791643567) box12112_27_gram216 box12112_27_gram225
private theorem box12112_27_gram215_checked : box12112_27_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram215_run box12112_27_gram215_left_eq box12112_27_gram215_right_eq box12112_27_gram216_checked box12112_27_gram225_checked

private def box12112_27_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram214_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b372b263b37291729286b276863276327132728350828652))).map Grid.toRows)
private def box12112_27_gram226_run0 : Option (Grid 12) := box12112_27_gram226_run0Rows.map Grid.ofRows
private theorem box12112_27_gram226_run0_eq : (box12112_27_gram214_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b372b263b37291729286b276863276327132728350828652)) = box12112_27_gram226_run0 := by decide +kernel

private theorem box12112_27_gram226_run : box12112_27_gram214_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b372b263b37291729286b276863276327132728350828652) = box12112_27_gram226_run0 :=
  box12112_27_gram226_run0_eq

private def box12112_27_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram226_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram226_left : Option (Grid 12) := box12112_27_gram226_leftRows.map Grid.ofRows
private theorem box12112_27_gram226_left_eq : splitChild? row12112Orientation.signs box12112_27_gram226_run0 0 0 2 3 (34420791643567) false = box12112_27_gram226_left := by decide +kernel

private def box12112_27_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram226_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram226_right : Option (Grid 12) := box12112_27_gram226_rightRows.map Grid.ofRows
private theorem box12112_27_gram226_right_eq : splitChild? row12112Orientation.signs box12112_27_gram226_run0 0 0 2 3 (34420791643567) true = box12112_27_gram226_right := by decide +kernel

private def box12112_27_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram226_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194b983b972a152b832b532b432b1324251431054baa2859283b263b372b4324251405154baa8b59365b863b563b2635163b37291726532713251324210958692867283b2638163538286326532613250322130))).map Grid.toRows)
private def box12112_27_gram227_run0 : Option (Grid 12) := box12112_27_gram227_run0Rows.map Grid.ofRows
private theorem box12112_27_gram227_run0_eq : (box12112_27_gram226_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194b983b972a152b832b532b432b1324251431054baa2859283b263b372b4324251405154baa8b59365b863b563b2635163b37291726532713251324210958692867283b2638163538286326532613250322130)) = box12112_27_gram227_run0 := by decide +kernel

private def box12112_27_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram227_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b194b983b972a152b832b532b432b13242514310))).map Grid.toRows)
private def box12112_27_gram227_run32 : Option (Grid 12) := box12112_27_gram227_run32Rows.map Grid.ofRows
private theorem box12112_27_gram227_run32_eq : (box12112_27_gram227_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b194b983b972a152b832b532b432b13242514310)) = box12112_27_gram227_run32 := by decide +kernel

private theorem box12112_27_gram227_run : box12112_27_gram226_left.bind (run row12112Orientation.signs 45 0x51baa1b8a8b5b194b983b972a152b832b532b432b1324251431054baa2859283b263b372b4324251405154baa8b59365b863b563b2635163b37291726532713251324210958692867283b2638163538286326532613250322130) = box12112_27_gram227_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b8a8b5b194b983b972a152b832b532b432b1324251431054baa2859283b263b372b4324251405154baa8b59365b863b563b2635163b37291726532713251324210958692867283b2638163538286326532613250322130 box12112_27_gram227_run0_eq (box12112_27_gram227_run32_eq)

def box12112_27_gram227 : Tree 12 := .close 45 0x51baa1b8a8b5b194b983b972a152b832b532b432b1324251431054baa2859283b263b372b4324251405154baa8b59365b863b563b2635163b37291726532713251324210958692867283b2638163538286326532613250322130
private theorem box12112_27_gram227_checked : box12112_27_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram227_run (by decide +kernel)

private def box12112_27_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram226_right.bind (run row12112Orientation.signs 32 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5b1a5a1948073b563b263b37291725062b8326532b13271325132b0327032a051a7219286a19472839183b263b0635382b3729362863281325132603292712130))).map Grid.toRows)
private def box12112_27_gram228_run0 : Option (Grid 12) := box12112_27_gram228_run0Rows.map Grid.ofRows
private theorem box12112_27_gram228_run0_eq : (box12112_27_gram226_right.bind (run row12112Orientation.signs 32 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5b1a5a1948073b563b263b37291725062b8326532b13271325132b0327032a051a7219286a19472839183b263b0635382b3729362863281325132603292712130)) = box12112_27_gram228_run0 := by decide +kernel

private def box12112_27_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram228_run0.bind (run row12112Orientation.signs 12 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5))).map Grid.toRows)
private def box12112_27_gram228_run32 : Option (Grid 12) := box12112_27_gram228_run32Rows.map Grid.ofRows
private theorem box12112_27_gram228_run32_eq : (box12112_27_gram228_run0.bind (run row12112Orientation.signs 12 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5)) = box12112_27_gram228_run32 := by decide +kernel

private theorem box12112_27_gram228_run : box12112_27_gram226_right.bind (run row12112Orientation.signs 44 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5b1a5a1948073b563b263b37291725062b8326532b13271325132b0327032a051a7219286a19472839183b263b0635382b3729362863281325132603292712130) = box12112_27_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5b1a5a1948073b563b263b37291725062b8326532b13271325132b0327032a051a7219286a19472839183b263b0635382b3729362863281325132603292712130 box12112_27_gram228_run0_eq (box12112_27_gram228_run32_eq)

def box12112_27_gram228 : Tree 12 := .close 44 0x21a5a194a982a152a2b19271a251a15051baa0b8a0b7a8b5b1a5a1948073b563b263b37291725062b8326532b13271325132b0327032a051a7219286a19472839183b263b0635382b3729362863281325132603292712130
private theorem box12112_27_gram228_checked : box12112_27_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram228_run (by decide +kernel)

def box12112_27_gram226 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b372b263b37291729286b276863276327132728350828652 2 3 (34420791643567) box12112_27_gram227 box12112_27_gram228
private theorem box12112_27_gram226_checked : box12112_27_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram214_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram226_run box12112_27_gram226_left_eq box12112_27_gram226_right_eq box12112_27_gram227_checked box12112_27_gram228_checked

def box12112_27_gram214 : Tree 12 := .split 2 0x75637263 2 8 (-152481891742646) box12112_27_gram215 box12112_27_gram226
theorem box12112_27_gram214_checked : box12112_27_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram214_run box12112_27_gram214_left_eq box12112_27_gram214_right_eq box12112_27_gram215_checked box12112_27_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
