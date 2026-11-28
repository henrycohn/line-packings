module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1508_left.bind (run row27686Orientation.signs 5 0x849397839830807387a1))).map Grid.toRows)
private def box27686_29_gram1509_run0 : Option (Grid 12) := box27686_29_gram1509_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1509_run0_eq : (box27686_29_gram1508_left.bind (run row27686Orientation.signs 5 0x849397839830807387a1)) = box27686_29_gram1509_run0 := by decide +kernel

private theorem box27686_29_gram1509_run : box27686_29_gram1508_left.bind (run row27686Orientation.signs 5 0x849397839830807387a1) = box27686_29_gram1509_run0 :=
  box27686_29_gram1509_run0_eq

private def box27686_29_gram1509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1509_run0 0 0 1 7 (-51388617415179) false).map Grid.toRows)
private def box27686_29_gram1509_left : Option (Grid 12) := box27686_29_gram1509_leftRows.map Grid.ofRows
private theorem box27686_29_gram1509_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1509_run0 0 0 1 7 (-51388617415179) false = box27686_29_gram1509_left := by decide +kernel

private def box27686_29_gram1509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1509_run0 0 0 1 7 (-51388617415179) true).map Grid.toRows)
private def box27686_29_gram1509_right : Option (Grid 12) := box27686_29_gram1509_rightRows.map Grid.ofRows
private theorem box27686_29_gram1509_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1509_run0 0 0 1 7 (-51388617415179) true = box27686_29_gram1509_right := by decide +kernel

private def box27686_29_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1509_left.bind (run row27686Orientation.signs 20 0x8174817387a1849098408193807387a14081847184909180983084a791748173807387a1a4717031))).map Grid.toRows)
private def box27686_29_gram1510_run0 : Option (Grid 12) := box27686_29_gram1510_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1510_run0_eq : (box27686_29_gram1509_left.bind (run row27686Orientation.signs 20 0x8174817387a1849098408193807387a14081847184909180983084a791748173807387a1a4717031)) = box27686_29_gram1510_run0 := by decide +kernel

private theorem box27686_29_gram1510_run : box27686_29_gram1509_left.bind (run row27686Orientation.signs 20 0x8174817387a1849098408193807387a14081847184909180983084a791748173807387a1a4717031) = box27686_29_gram1510_run0 :=
  box27686_29_gram1510_run0_eq

def box27686_29_gram1510 : Tree 12 := .close 20 0x8174817387a1849098408193807387a14081847184909180983084a791748173807387a1a4717031
private theorem box27686_29_gram1510_checked : box27686_29_gram1510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1509_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1510_run (by decide +kernel)

private theorem box27686_29_gram1511_run : box27686_29_gram1509_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1509_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1509_right

private def box27686_29_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1509_right 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1511_left : Option (Grid 12) := box27686_29_gram1511_leftRows.map Grid.ofRows
private theorem box27686_29_gram1511_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1509_right 0 0 3 7 (80115272322727) false = box27686_29_gram1511_left := by decide +kernel

private def box27686_29_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1509_right 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1511_right : Option (Grid 12) := box27686_29_gram1511_rightRows.map Grid.ofRows
private theorem box27686_29_gram1511_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1509_right 0 0 3 7 (80115272322727) true = box27686_29_gram1511_right := by decide +kernel

private def box27686_29_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1511_left.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_29_gram1512_run0 : Option (Grid 12) := box27686_29_gram1512_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1512_run0_eq : (box27686_29_gram1511_left.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_29_gram1512_run0 := by decide +kernel

private theorem box27686_29_gram1512_run : box27686_29_gram1511_left.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_29_gram1512_run0 :=
  box27686_29_gram1512_run0_eq

private def box27686_29_gram1512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1512_run0 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1512_left : Option (Grid 12) := box27686_29_gram1512_leftRows.map Grid.ofRows
private theorem box27686_29_gram1512_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1512_run0 0 0 1 10 (40577268231256) false = box27686_29_gram1512_left := by decide +kernel

private def box27686_29_gram1512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1512_run0 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1512_right : Option (Grid 12) := box27686_29_gram1512_rightRows.map Grid.ofRows
private theorem box27686_29_gram1512_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1512_run0 0 0 1 10 (40577268231256) true = box27686_29_gram1512_right := by decide +kernel

private def box27686_29_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1512_left.bind (run row27686Orientation.signs 17 0x984097838173807387a140818490984084a14081849084a78173807387a1a471a451))).map Grid.toRows)
private def box27686_29_gram1513_run0 : Option (Grid 12) := box27686_29_gram1513_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1513_run0_eq : (box27686_29_gram1512_left.bind (run row27686Orientation.signs 17 0x984097838173807387a140818490984084a14081849084a78173807387a1a471a451)) = box27686_29_gram1513_run0 := by decide +kernel

private theorem box27686_29_gram1513_run : box27686_29_gram1512_left.bind (run row27686Orientation.signs 17 0x984097838173807387a140818490984084a14081849084a78173807387a1a471a451) = box27686_29_gram1513_run0 :=
  box27686_29_gram1513_run0_eq

private def box27686_29_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1513_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1513_left : Option (Grid 12) := box27686_29_gram1513_leftRows.map Grid.ofRows
private theorem box27686_29_gram1513_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1513_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1513_left := by decide +kernel

private def box27686_29_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1513_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1513_right : Option (Grid 12) := box27686_29_gram1513_rightRows.map Grid.ofRows
private theorem box27686_29_gram1513_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1513_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1513_right := by decide +kernel

private def box27686_29_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1513_left.bind (run row27686Orientation.signs 20 0x9184849381939183817387a143918471437143a771949174978391839173817387a184a1a471a371))).map Grid.toRows)
private def box27686_29_gram1514_run0 : Option (Grid 12) := box27686_29_gram1514_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1514_run0_eq : (box27686_29_gram1513_left.bind (run row27686Orientation.signs 20 0x9184849381939183817387a143918471437143a771949174978391839173817387a184a1a471a371)) = box27686_29_gram1514_run0 := by decide +kernel

private theorem box27686_29_gram1514_run : box27686_29_gram1513_left.bind (run row27686Orientation.signs 20 0x9184849381939183817387a143918471437143a771949174978391839173817387a184a1a471a371) = box27686_29_gram1514_run0 :=
  box27686_29_gram1514_run0_eq

def box27686_29_gram1514 : Tree 12 := .close 20 0x9184849381939183817387a143918471437143a771949174978391839173817387a184a1a471a371
private theorem box27686_29_gram1514_checked : box27686_29_gram1514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1513_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1514_run (by decide +kernel)

private def box27686_29_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1513_right.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a140818541849063706387b083867385738273527381738073765387a184a140815371a4517541849063703270b3a860876375817380737653607287a175a154a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1515_run0 : Option (Grid 12) := box27686_29_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1515_run0_eq : (box27686_29_gram1513_right.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a140818541849063706387b083867385738273527381738073765387a184a140815371a4517541849063703270b3a860876375817380737653607287a175a154a1a471a3717031)) = box27686_29_gram1515_run0 := by decide +kernel

private def box27686_29_gram1515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1515_run0.bind (run row27686Orientation.signs 26 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a1408185418490))).map Grid.toRows)
private def box27686_29_gram1515_run32 : Option (Grid 12) := box27686_29_gram1515_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1515_run32_eq : (box27686_29_gram1515_run0.bind (run row27686Orientation.signs 26 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a1408185418490)) = box27686_29_gram1515_run32 := by decide +kernel

private theorem box27686_29_gram1515_run : box27686_29_gram1513_right.bind (run row27686Orientation.signs 58 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a140818541849063706387b083867385738273527381738073765387a184a140815371a4517541849063703270b3a860876375817380737653607287a175a154a1a471a3717031) = box27686_29_gram1515_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a140818541849063706387b083867385738273527381738073765387a184a140815371a4517541849063703270b3a860876375817380737653607287a175a154a1a471a3717031 box27686_29_gram1515_run0_eq (box27686_29_gram1515_run32_eq)

def box27686_29_gram1515 : Tree 12 := .close 58 0x875454a1a48184b0b490b0626087b2858073b253763287a1b398b0986387b58698408640608764a5a653763284a140818541849063706387b083867385738273527381738073765387a184a140815371a4517541849063703270b3a860876375817380737653607287a175a154a1a471a3717031
private theorem box27686_29_gram1515_checked : box27686_29_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1513_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1515_run (by decide +kernel)

def box27686_29_gram1513 : Tree 12 := .split 17 0x984097838173807387a140818490984084a14081849084a78173807387a1a471a451 1 7 (-40357871039510) box27686_29_gram1514 box27686_29_gram1515
private theorem box27686_29_gram1513_checked : box27686_29_gram1513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1512_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1513_run box27686_29_gram1513_left_eq box27686_29_gram1513_right_eq box27686_29_gram1514_checked box27686_29_gram1515_checked

private def box27686_29_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1512_right.bind (run row27686Orientation.signs 4 0x97839830807375a1))).map Grid.toRows)
private def box27686_29_gram1516_run0 : Option (Grid 12) := box27686_29_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1516_run0_eq : (box27686_29_gram1512_right.bind (run row27686Orientation.signs 4 0x97839830807375a1)) = box27686_29_gram1516_run0 := by decide +kernel

private theorem box27686_29_gram1516_run : box27686_29_gram1512_right.bind (run row27686Orientation.signs 4 0x97839830807375a1) = box27686_29_gram1516_run0 :=
  box27686_29_gram1516_run0_eq

private def box27686_29_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1516_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1516_left : Option (Grid 12) := box27686_29_gram1516_leftRows.map Grid.ofRows
private theorem box27686_29_gram1516_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1516_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1516_left := by decide +kernel

private def box27686_29_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1516_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1516_right : Option (Grid 12) := box27686_29_gram1516_rightRows.map Grid.ofRows
private theorem box27686_29_gram1516_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1516_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1516_right := by decide +kernel

private def box27686_29_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1516_left.bind (run row27686Orientation.signs 15 0x917497839183817387a19871873181939183817387a19871973191749173))).map Grid.toRows)
private def box27686_29_gram1517_run0 : Option (Grid 12) := box27686_29_gram1517_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1517_run0_eq : (box27686_29_gram1516_left.bind (run row27686Orientation.signs 15 0x917497839183817387a19871873181939183817387a19871973191749173)) = box27686_29_gram1517_run0 := by decide +kernel

private theorem box27686_29_gram1517_run : box27686_29_gram1516_left.bind (run row27686Orientation.signs 15 0x917497839183817387a19871873181939183817387a19871973191749173) = box27686_29_gram1517_run0 :=
  box27686_29_gram1517_run0_eq

def box27686_29_gram1517 : Tree 12 := .close 15 0x917497839183817387a19871873181939183817387a19871973191749173
private theorem box27686_29_gram1517_checked : box27686_29_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1516_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1517_run (by decide +kernel)

private def box27686_29_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1516_right.bind (run row27686Orientation.signs 32 0x8490608764a58073a653408184906370984060877653637287a184a15471537132708475637585738473817380737653607287a175a1a4715471a371537140717031))).map Grid.toRows)
private def box27686_29_gram1518_run0 : Option (Grid 12) := box27686_29_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1518_run0_eq : (box27686_29_gram1516_right.bind (run row27686Orientation.signs 32 0x8490608764a58073a653408184906370984060877653637287a184a15471537132708475637585738473817380737653607287a175a1a4715471a371537140717031)) = box27686_29_gram1518_run0 := by decide +kernel

private def box27686_29_gram1518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1518_run0.bind (run row27686Orientation.signs 1 0x8490))).map Grid.toRows)
private def box27686_29_gram1518_run32 : Option (Grid 12) := box27686_29_gram1518_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1518_run32_eq : (box27686_29_gram1518_run0.bind (run row27686Orientation.signs 1 0x8490)) = box27686_29_gram1518_run32 := by decide +kernel

private theorem box27686_29_gram1518_run : box27686_29_gram1516_right.bind (run row27686Orientation.signs 33 0x8490608764a58073a653408184906370984060877653637287a184a15471537132708475637585738473817380737653607287a175a1a4715471a371537140717031) = box27686_29_gram1518_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8490608764a58073a653408184906370984060877653637287a184a15471537132708475637585738473817380737653607287a175a1a4715471a371537140717031 box27686_29_gram1518_run0_eq (box27686_29_gram1518_run32_eq)

private def box27686_29_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1518_run32 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram1518_left : Option (Grid 12) := box27686_29_gram1518_leftRows.map Grid.ofRows
private theorem box27686_29_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1518_run32 0 0 3 7 (74241901894555) false = box27686_29_gram1518_left := by decide +kernel

private def box27686_29_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1518_run32 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram1518_right : Option (Grid 12) := box27686_29_gram1518_rightRows.map Grid.ofRows
private theorem box27686_29_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1518_run32 0 0 3 7 (74241901894555) true = box27686_29_gram1518_right := by decide +kernel

private def box27686_29_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1518_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1408184906387b58686738573827381738073763287a163709840638760878173763287a163703270b3a863875273817376536072a37153717031637032708640))).map Grid.toRows)
private def box27686_29_gram1519_run0 : Option (Grid 12) := box27686_29_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1519_run0_eq : (box27686_29_gram1518_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1408184906387b58686738573827381738073763287a163709840638760878173763287a163703270b3a863875273817376536072a37153717031637032708640)) = box27686_29_gram1519_run0 := by decide +kernel

private def box27686_29_gram1519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1519_run0.bind (run row27686Orientation.signs 23 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1))).map Grid.toRows)
private def box27686_29_gram1519_run32 : Option (Grid 12) := box27686_29_gram1519_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1519_run32_eq : (box27686_29_gram1519_run0.bind (run row27686Orientation.signs 23 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1)) = box27686_29_gram1519_run32 := by decide +kernel

private theorem box27686_29_gram1519_run : box27686_29_gram1518_left.bind (run row27686Orientation.signs 55 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1408184906387b58686738573827381738073763287a163709840638760878173763287a163703270b3a863875273817376536072a37153717031637032708640) = box27686_29_gram1519_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1408184906387b58686738573827381738073763287a163709840638760878173763287a163703270b3a863875273817376536072a37153717031637032708640 box27686_29_gram1519_run0_eq (box27686_29_gram1519_run32_eq)

def box27686_29_gram1519 : Tree 12 := .close 55 0xb490b48080b990b8b098b0838072b362b062408184909840608782b6b285867385738073b253763287a185a184a1408184906387b58686738573827381738073763287a163709840638760878173763287a163703270b3a863875273817376536072a37153717031637032708640
private theorem box27686_29_gram1519_checked : box27686_29_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1518_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1519_run (by decide +kernel)

private def box27686_29_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1518_right.bind (run row27686Orientation.signs 32 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b083867385738173763287a184a1408184906370b3a9638752738173763287a184a1408163703270b3a8638760876375a974a9838173807376536072a3715371703163708640))).map Grid.toRows)
private def box27686_29_gram1520_run0 : Option (Grid 12) := box27686_29_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1520_run0_eq : (box27686_29_gram1518_right.bind (run row27686Orientation.signs 32 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b083867385738173763287a184a1408184906370b3a9638752738173763287a184a1408163703270b3a8638760876375a974a9838173807376536072a3715371703163708640)) = box27686_29_gram1520_run0 := by decide +kernel

private def box27686_29_gram1520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1520_run0.bind (run row27686Orientation.signs 27 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b08386738573))).map Grid.toRows)
private def box27686_29_gram1520_run32 : Option (Grid 12) := box27686_29_gram1520_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1520_run32_eq : (box27686_29_gram1520_run0.bind (run row27686Orientation.signs 27 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b08386738573)) = box27686_29_gram1520_run32 := by decide +kernel

private theorem box27686_29_gram1520_run : box27686_29_gram1518_right.bind (run row27686Orientation.signs 59 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b083867385738173763287a184a1408184906370b3a9638752738173763287a184a1408163703270b3a8638760876375a974a9838173807376536072a3715371703163708640) = box27686_29_gram1520_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b083867385738173763287a184a1408184906370b3a9638752738173763287a184a1408163703270b3a8638760876375a974a9838173807376536072a3715371703163708640 box27686_29_gram1520_run0_eq (box27686_29_gram1520_run32_eq)

def box27686_29_gram1520 : Tree 12 := .close 59 0x84b0b49090b8b09880738072b06287a184a140819840608782b6b2858673827381738073b253763287a185a16387b586b083867385738173763287a184a1408184906370b3a9638752738173763287a184a1408163703270b3a8638760876375a974a9838173807376536072a3715371703163708640
private theorem box27686_29_gram1520_checked : box27686_29_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1518_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1520_run (by decide +kernel)

def box27686_29_gram1518 : Tree 12 := .split 33 0x8490608764a58073a653408184906370984060877653637287a184a15471537132708475637585738473817380737653607287a175a1a4715471a371537140717031 3 7 (74241901894555) box27686_29_gram1519 box27686_29_gram1520
private theorem box27686_29_gram1518_checked : box27686_29_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1516_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1518_run box27686_29_gram1518_left_eq box27686_29_gram1518_right_eq box27686_29_gram1519_checked box27686_29_gram1520_checked

def box27686_29_gram1516 : Tree 12 := .split 4 0x97839830807375a1 1 7 (-40357871039510) box27686_29_gram1517 box27686_29_gram1518
private theorem box27686_29_gram1516_checked : box27686_29_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1512_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1516_run box27686_29_gram1516_left_eq box27686_29_gram1516_right_eq box27686_29_gram1517_checked box27686_29_gram1518_checked

def box27686_29_gram1512 : Tree 12 := .split 3 0x637232707031 1 10 (40577268231256) box27686_29_gram1513 box27686_29_gram1516
private theorem box27686_29_gram1512_checked : box27686_29_gram1512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1511_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1512_run box27686_29_gram1512_left_eq box27686_29_gram1512_right_eq box27686_29_gram1513_checked box27686_29_gram1516_checked

private def box27686_29_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1511_right.bind (run row27686Orientation.signs 3 0x327091737031))).map Grid.toRows)
private def box27686_29_gram1521_run0 : Option (Grid 12) := box27686_29_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1521_run0_eq : (box27686_29_gram1511_right.bind (run row27686Orientation.signs 3 0x327091737031)) = box27686_29_gram1521_run0 := by decide +kernel

private theorem box27686_29_gram1521_run : box27686_29_gram1511_right.bind (run row27686Orientation.signs 3 0x327091737031) = box27686_29_gram1521_run0 :=
  box27686_29_gram1521_run0_eq

private def box27686_29_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1521_run0 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1521_left : Option (Grid 12) := box27686_29_gram1521_leftRows.map Grid.ofRows
private theorem box27686_29_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1521_run0 0 0 1 10 (40577268231256) false = box27686_29_gram1521_left := by decide +kernel

private def box27686_29_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1521_run0 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1521_right : Option (Grid 12) := box27686_29_gram1521_rightRows.map Grid.ofRows
private theorem box27686_29_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1521_run0 0 0 1 10 (40577268231256) true = box27686_29_gram1521_right := by decide +kernel

private def box27686_29_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1521_left.bind (run row27686Orientation.signs 21 0x8490978391839840b08381738490637287a1408184a18490b3a884a78173807387a175a1a471a371a451))).map Grid.toRows)
private def box27686_29_gram1522_run0 : Option (Grid 12) := box27686_29_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1522_run0_eq : (box27686_29_gram1521_left.bind (run row27686Orientation.signs 21 0x8490978391839840b08381738490637287a1408184a18490b3a884a78173807387a175a1a471a371a451)) = box27686_29_gram1522_run0 := by decide +kernel

private theorem box27686_29_gram1522_run : box27686_29_gram1521_left.bind (run row27686Orientation.signs 21 0x8490978391839840b08381738490637287a1408184a18490b3a884a78173807387a175a1a471a371a451) = box27686_29_gram1522_run0 :=
  box27686_29_gram1522_run0_eq

private def box27686_29_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1522_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1522_left : Option (Grid 12) := box27686_29_gram1522_leftRows.map Grid.ofRows
private theorem box27686_29_gram1522_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1522_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1522_left := by decide +kernel

private def box27686_29_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1522_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1522_right : Option (Grid 12) := box27686_29_gram1522_rightRows.map Grid.ofRows
private theorem box27686_29_gram1522_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1522_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1522_right := by decide +kernel

private def box27686_29_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1522_left.bind (run row27686Orientation.signs 12 0x87a1879197417194917481749183817387a184a1a4719741))).map Grid.toRows)
private def box27686_29_gram1523_run0 : Option (Grid 12) := box27686_29_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1523_run0_eq : (box27686_29_gram1522_left.bind (run row27686Orientation.signs 12 0x87a1879197417194917481749183817387a184a1a4719741)) = box27686_29_gram1523_run0 := by decide +kernel

private theorem box27686_29_gram1523_run : box27686_29_gram1522_left.bind (run row27686Orientation.signs 12 0x87a1879197417194917481749183817387a184a1a4719741) = box27686_29_gram1523_run0 :=
  box27686_29_gram1523_run0_eq

def box27686_29_gram1523 : Tree 12 := .close 12 0x87a1879197417194917481749183817387a184a1a4719741
private theorem box27686_29_gram1523_checked : box27686_29_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1522_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1523_run (by decide +kernel)

private def box27686_29_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1522_right.bind (run row27686Orientation.signs 32 0xb398b58695748593978398408640527384a14081a451754184909840608764a5a653765384a1408154715371a4519541754163703270608795748573817380737653607287a175a154a1a471a371537175417031))).map Grid.toRows)
private def box27686_29_gram1524_run0 : Option (Grid 12) := box27686_29_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1524_run0_eq : (box27686_29_gram1522_right.bind (run row27686Orientation.signs 32 0xb398b58695748593978398408640527384a14081a451754184909840608764a5a653765384a1408154715371a4519541754163703270608795748573817380737653607287a175a154a1a471a371537175417031)) = box27686_29_gram1524_run0 := by decide +kernel

private def box27686_29_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1524_run0.bind (run row27686Orientation.signs 10 0xb398b58695748593978398408640527384a14081))).map Grid.toRows)
private def box27686_29_gram1524_run32 : Option (Grid 12) := box27686_29_gram1524_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1524_run32_eq : (box27686_29_gram1524_run0.bind (run row27686Orientation.signs 10 0xb398b58695748593978398408640527384a14081)) = box27686_29_gram1524_run32 := by decide +kernel

private theorem box27686_29_gram1524_run : box27686_29_gram1522_right.bind (run row27686Orientation.signs 42 0xb398b58695748593978398408640527384a14081a451754184909840608764a5a653765384a1408154715371a4519541754163703270608795748573817380737653607287a175a154a1a471a371537175417031) = box27686_29_gram1524_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb398b58695748593978398408640527384a14081a451754184909840608764a5a653765384a1408154715371a4519541754163703270608795748573817380737653607287a175a154a1a471a371537175417031 box27686_29_gram1524_run0_eq (box27686_29_gram1524_run32_eq)

private def box27686_29_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1524_run32 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1524_left : Option (Grid 12) := box27686_29_gram1524_leftRows.map Grid.ofRows
private theorem box27686_29_gram1524_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1524_run32 0 0 3 7 (85988642750899) false = box27686_29_gram1524_left := by decide +kernel

private def box27686_29_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1524_run32 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1524_right : Option (Grid 12) := box27686_29_gram1524_rightRows.map Grid.ofRows
private theorem box27686_29_gram1524_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1524_run32 0 0 3 7 (85988642750899) true = box27686_29_gram1524_right := by decide +kernel

private def box27686_29_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1524_left.bind (run row27686Orientation.signs 16 0xb490b480b062b0986087b28585938573827380737653b2536072537170313270))).map Grid.toRows)
private def box27686_29_gram1525_run0 : Option (Grid 12) := box27686_29_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1525_run0_eq : (box27686_29_gram1524_left.bind (run row27686Orientation.signs 16 0xb490b480b062b0986087b28585938573827380737653b2536072537170313270)) = box27686_29_gram1525_run0 := by decide +kernel

private theorem box27686_29_gram1525_run : box27686_29_gram1524_left.bind (run row27686Orientation.signs 16 0xb490b480b062b0986087b28585938573827380737653b2536072537170313270) = box27686_29_gram1525_run0 :=
  box27686_29_gram1525_run0_eq

def box27686_29_gram1525 : Tree 12 := .close 16 0xb490b480b062b0986087b28585938573827380737653b2536072537170313270
private theorem box27686_29_gram1525_checked : box27686_29_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1524_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1525_run (by decide +kernel)

private def box27686_29_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1524_right.bind (run row27686Orientation.signs 17 0xb490b48090b8b098b0626087b285859385738273527380737653b253537163703270))).map Grid.toRows)
private def box27686_29_gram1526_run0 : Option (Grid 12) := box27686_29_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1526_run0_eq : (box27686_29_gram1524_right.bind (run row27686Orientation.signs 17 0xb490b48090b8b098b0626087b285859385738273527380737653b253537163703270)) = box27686_29_gram1526_run0 := by decide +kernel

private theorem box27686_29_gram1526_run : box27686_29_gram1524_right.bind (run row27686Orientation.signs 17 0xb490b48090b8b098b0626087b285859385738273527380737653b253537163703270) = box27686_29_gram1526_run0 :=
  box27686_29_gram1526_run0_eq

def box27686_29_gram1526 : Tree 12 := .close 17 0xb490b48090b8b098b0626087b285859385738273527380737653b253537163703270
private theorem box27686_29_gram1526_checked : box27686_29_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1524_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1526_run (by decide +kernel)

def box27686_29_gram1524 : Tree 12 := .split 42 0xb398b58695748593978398408640527384a14081a451754184909840608764a5a653765384a1408154715371a4519541754163703270608795748573817380737653607287a175a154a1a471a371537175417031 3 7 (85988642750899) box27686_29_gram1525 box27686_29_gram1526
private theorem box27686_29_gram1524_checked : box27686_29_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1522_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1524_run box27686_29_gram1524_left_eq box27686_29_gram1524_right_eq box27686_29_gram1525_checked box27686_29_gram1526_checked

def box27686_29_gram1522 : Tree 12 := .split 21 0x8490978391839840b08381738490637287a1408184a18490b3a884a78173807387a175a1a471a371a451 1 7 (-40357871039510) box27686_29_gram1523 box27686_29_gram1524
private theorem box27686_29_gram1522_checked : box27686_29_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1521_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1522_run box27686_29_gram1522_left_eq box27686_29_gram1522_right_eq box27686_29_gram1523_checked box27686_29_gram1524_checked

private def box27686_29_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1521_right.bind (run row27686Orientation.signs 9 0x847363729783765363729830807387a175a1))).map Grid.toRows)
private def box27686_29_gram1527_run0 : Option (Grid 12) := box27686_29_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1527_run0_eq : (box27686_29_gram1521_right.bind (run row27686Orientation.signs 9 0x847363729783765363729830807387a175a1)) = box27686_29_gram1527_run0 := by decide +kernel

private theorem box27686_29_gram1527_run : box27686_29_gram1521_right.bind (run row27686Orientation.signs 9 0x847363729783765363729830807387a175a1) = box27686_29_gram1527_run0 :=
  box27686_29_gram1527_run0_eq

private def box27686_29_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1527_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1527_left : Option (Grid 12) := box27686_29_gram1527_leftRows.map Grid.ofRows
private theorem box27686_29_gram1527_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1527_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1527_left := by decide +kernel

private def box27686_29_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1527_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1527_right : Option (Grid 12) := box27686_29_gram1527_rightRows.map Grid.ofRows
private theorem box27686_29_gram1527_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1527_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1527_right := by decide +kernel

private def box27686_29_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1527_left.bind (run row27686Orientation.signs 18 0x8174817387a18490819340819031849098409174918391738173807387a184a1a4717031))).map Grid.toRows)
private def box27686_29_gram1528_run0 : Option (Grid 12) := box27686_29_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1528_run0_eq : (box27686_29_gram1527_left.bind (run row27686Orientation.signs 18 0x8174817387a18490819340819031849098409174918391738173807387a184a1a4717031)) = box27686_29_gram1528_run0 := by decide +kernel

private theorem box27686_29_gram1528_run : box27686_29_gram1527_left.bind (run row27686Orientation.signs 18 0x8174817387a18490819340819031849098409174918391738173807387a184a1a4717031) = box27686_29_gram1528_run0 :=
  box27686_29_gram1528_run0_eq

def box27686_29_gram1528 : Tree 12 := .close 18 0x8174817387a18490819340819031849098409174918391738173807387a184a1a4717031
private theorem box27686_29_gram1528_checked : box27686_29_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1527_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1528_run (by decide +kernel)

private def box27686_29_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1527_right.bind (run row27686Orientation.signs 14 0x765384a1847387a154715371439063758173607275a1a47140717031))).map Grid.toRows)
private def box27686_29_gram1529_run0 : Option (Grid 12) := box27686_29_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1529_run0_eq : (box27686_29_gram1527_right.bind (run row27686Orientation.signs 14 0x765384a1847387a154715371439063758173607275a1a47140717031)) = box27686_29_gram1529_run0 := by decide +kernel

private theorem box27686_29_gram1529_run : box27686_29_gram1527_right.bind (run row27686Orientation.signs 14 0x765384a1847387a154715371439063758173607275a1a47140717031) = box27686_29_gram1529_run0 :=
  box27686_29_gram1529_run0_eq

private def box27686_29_gram1529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1529_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1529_left : Option (Grid 12) := box27686_29_gram1529_leftRows.map Grid.ofRows
private theorem box27686_29_gram1529_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1529_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1529_left := by decide +kernel

private def box27686_29_gram1529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1529_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1529_right : Option (Grid 12) := box27686_29_gram1529_rightRows.map Grid.ofRows
private theorem box27686_29_gram1529_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1529_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1529_right := by decide +kernel

private def box27686_29_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1529_left.bind (run row27686Orientation.signs 32 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a14081a671849063709840638760875273817361738073763287a184a1408185718490637032708640b3a8608764a581738073a65376536072a371537170316370))).map Grid.toRows)
private def box27686_29_gram1530_run0 : Option (Grid 12) := box27686_29_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1530_run0_eq : (box27686_29_gram1529_left.bind (run row27686Orientation.signs 32 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a14081a671849063709840638760875273817361738073763287a184a1408185718490637032708640b3a8608764a581738073a65376536072a371537170316370)) = box27686_29_gram1530_run0 := by decide +kernel

private def box27686_29_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1530_run0.bind (run row27686Orientation.signs 32 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a1))).map Grid.toRows)
private def box27686_29_gram1530_run32 : Option (Grid 12) := box27686_29_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1530_run32_eq : (box27686_29_gram1530_run0.bind (run row27686Orientation.signs 32 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a1)) = box27686_29_gram1530_run32 := by decide +kernel

private def box27686_29_gram1530_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1530_run32.bind (run row27686Orientation.signs 2 0x908398b0))).map Grid.toRows)
private def box27686_29_gram1530_run64 : Option (Grid 12) := box27686_29_gram1530_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1530_run64_eq : (box27686_29_gram1530_run32.bind (run row27686Orientation.signs 2 0x908398b0)) = box27686_29_gram1530_run64 := by decide +kernel

private theorem box27686_29_gram1530_run : box27686_29_gram1529_left.bind (run row27686Orientation.signs 66 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a14081a671849063709840638760875273817361738073763287a184a1408185718490637032708640b3a8608764a581738073a65376536072a371537170316370) = box27686_29_gram1530_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a14081a671849063709840638760875273817361738073763287a184a1408185718490637032708640b3a8608764a581738073a65376536072a371537170316370 box27686_29_gram1530_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a1 box27686_29_gram1530_run32_eq (box27686_29_gram1530_run64_eq))

def box27686_29_gram1530 : Tree 12 := .close 66 0x908398b0b0988073b06298406087b2858573b253763287a185a16387b586857382738173763287a185a184a14081849086406387608764a5b08381738073a653763287a14081a671849063709840638760875273817361738073763287a184a1408185718490637032708640b3a8608764a581738073a65376536072a371537170316370
private theorem box27686_29_gram1530_checked : box27686_29_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1529_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1530_run (by decide +kernel)

private def box27686_29_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1529_right.bind (run row27686Orientation.signs 32 0x6387b586867385738173763285a184a140816387763287a163878173763287a163878173763263877632638776326387763287a163708640608764a5b083527381738073a653763287a1857163703270b3a8637581736072a37153717031))).map Grid.toRows)
private def box27686_29_gram1531_run0 : Option (Grid 12) := box27686_29_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1531_run0_eq : (box27686_29_gram1529_right.bind (run row27686Orientation.signs 32 0x6387b586867385738173763285a184a140816387763287a163878173763287a163878173763263877632638776326387763287a163708640608764a5b083527381738073a653763287a1857163703270b3a8637581736072a37153717031)) = box27686_29_gram1531_run0 := by decide +kernel

private def box27686_29_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1531_run0.bind (run row27686Orientation.signs 15 0x6387b586867385738173763285a184a140816387763287a1638781737632))).map Grid.toRows)
private def box27686_29_gram1531_run32 : Option (Grid 12) := box27686_29_gram1531_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1531_run32_eq : (box27686_29_gram1531_run0.bind (run row27686Orientation.signs 15 0x6387b586867385738173763285a184a140816387763287a1638781737632)) = box27686_29_gram1531_run32 := by decide +kernel

private theorem box27686_29_gram1531_run : box27686_29_gram1529_right.bind (run row27686Orientation.signs 47 0x6387b586867385738173763285a184a140816387763287a163878173763287a163878173763263877632638776326387763287a163708640608764a5b083527381738073a653763287a1857163703270b3a8637581736072a37153717031) = box27686_29_gram1531_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6387b586867385738173763285a184a140816387763287a163878173763287a163878173763263877632638776326387763287a163708640608764a5b083527381738073a653763287a1857163703270b3a8637581736072a37153717031 box27686_29_gram1531_run0_eq (box27686_29_gram1531_run32_eq)

private def box27686_29_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1531_run32 0 0 1 10 (46202340014964) false).map Grid.toRows)
private def box27686_29_gram1531_left : Option (Grid 12) := box27686_29_gram1531_leftRows.map Grid.ofRows
private theorem box27686_29_gram1531_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1531_run32 0 0 1 10 (46202340014964) false = box27686_29_gram1531_left := by decide +kernel

private def box27686_29_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1531_run32 0 0 1 10 (46202340014964) true).map Grid.toRows)
private def box27686_29_gram1531_right : Option (Grid 12) := box27686_29_gram1531_rightRows.map Grid.ofRows
private theorem box27686_29_gram1531_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1531_run32 0 0 1 10 (46202340014964) true = box27686_29_gram1531_right := by decide +kernel

private def box27686_29_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1531_left.bind (run row27686Orientation.signs 26 0xb490b48090b8b0988073b06287a184a14081a451849098406087b28585738273527381738073b25387a185a175a184a154a14081))).map Grid.toRows)
private def box27686_29_gram1532_run0 : Option (Grid 12) := box27686_29_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1532_run0_eq : (box27686_29_gram1531_left.bind (run row27686Orientation.signs 26 0xb490b48090b8b0988073b06287a184a14081a451849098406087b28585738273527381738073b25387a185a175a184a154a14081)) = box27686_29_gram1532_run0 := by decide +kernel

private theorem box27686_29_gram1532_run : box27686_29_gram1531_left.bind (run row27686Orientation.signs 26 0xb490b48090b8b0988073b06287a184a14081a451849098406087b28585738273527381738073b25387a185a175a184a154a14081) = box27686_29_gram1532_run0 :=
  box27686_29_gram1532_run0_eq

def box27686_29_gram1532 : Tree 12 := .close 26 0xb490b48090b8b0988073b06287a184a14081a451849098406087b28585738273527381738073b25387a185a175a184a154a14081
private theorem box27686_29_gram1532_checked : box27686_29_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1531_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1532_run (by decide +kernel)

private def box27686_29_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1531_right.bind (run row27686Orientation.signs 27 0x98b0984090b8b0988073b06287a184a14081849098406087b28585738273527381738073b253763287a185a175a184a14081a4718490))).map Grid.toRows)
private def box27686_29_gram1533_run0 : Option (Grid 12) := box27686_29_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1533_run0_eq : (box27686_29_gram1531_right.bind (run row27686Orientation.signs 27 0x98b0984090b8b0988073b06287a184a14081849098406087b28585738273527381738073b253763287a185a175a184a14081a4718490)) = box27686_29_gram1533_run0 := by decide +kernel

private theorem box27686_29_gram1533_run : box27686_29_gram1531_right.bind (run row27686Orientation.signs 27 0x98b0984090b8b0988073b06287a184a14081849098406087b28585738273527381738073b253763287a185a175a184a14081a4718490) = box27686_29_gram1533_run0 :=
  box27686_29_gram1533_run0_eq

def box27686_29_gram1533 : Tree 12 := .close 27 0x98b0984090b8b0988073b06287a184a14081849098406087b28585738273527381738073b253763287a185a175a184a14081a4718490
private theorem box27686_29_gram1533_checked : box27686_29_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1531_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1533_run (by decide +kernel)

def box27686_29_gram1531 : Tree 12 := .split 47 0x6387b586867385738173763285a184a140816387763287a163878173763287a163878173763263877632638776326387763287a163708640608764a5b083527381738073a653763287a1857163703270b3a8637581736072a37153717031 1 10 (46202340014964) box27686_29_gram1532 box27686_29_gram1533
private theorem box27686_29_gram1531_checked : box27686_29_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1529_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1531_run box27686_29_gram1531_left_eq box27686_29_gram1531_right_eq box27686_29_gram1532_checked box27686_29_gram1533_checked

def box27686_29_gram1529 : Tree 12 := .split 14 0x765384a1847387a154715371439063758173607275a1a47140717031 3 7 (85988642750899) box27686_29_gram1530 box27686_29_gram1531
private theorem box27686_29_gram1529_checked : box27686_29_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1527_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1529_run box27686_29_gram1529_left_eq box27686_29_gram1529_right_eq box27686_29_gram1530_checked box27686_29_gram1531_checked

def box27686_29_gram1527 : Tree 12 := .split 9 0x847363729783765363729830807387a175a1 1 7 (-40357871039510) box27686_29_gram1528 box27686_29_gram1529
private theorem box27686_29_gram1527_checked : box27686_29_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1521_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1527_run box27686_29_gram1527_left_eq box27686_29_gram1527_right_eq box27686_29_gram1528_checked box27686_29_gram1529_checked

def box27686_29_gram1521 : Tree 12 := .split 3 0x327091737031 1 10 (40577268231256) box27686_29_gram1522 box27686_29_gram1527
private theorem box27686_29_gram1521_checked : box27686_29_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1511_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1521_run box27686_29_gram1521_left_eq box27686_29_gram1521_right_eq box27686_29_gram1522_checked box27686_29_gram1527_checked

def box27686_29_gram1511 : Tree 12 := .split 0 0x0 3 7 (80115272322727) box27686_29_gram1512 box27686_29_gram1521
private theorem box27686_29_gram1511_checked : box27686_29_gram1511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1509_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1511_run box27686_29_gram1511_left_eq box27686_29_gram1511_right_eq box27686_29_gram1512_checked box27686_29_gram1521_checked

def box27686_29_gram1509 : Tree 12 := .split 5 0x849397839830807387a1 1 7 (-51388617415179) box27686_29_gram1510 box27686_29_gram1511
theorem box27686_29_gram1509_checked : box27686_29_gram1509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1508_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1509_run box27686_29_gram1509_left_eq box27686_29_gram1509_right_eq box27686_29_gram1510_checked box27686_29_gram1511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
