module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram486_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_12_gram514_run0 : Option (Grid 11) := box36647_12_gram514_run0Rows.map Grid.ofRows
private theorem box36647_12_gram514_run0_eq : (box36647_12_gram486_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_12_gram514_run0 := by decide +kernel

private theorem box36647_12_gram514_run : box36647_12_gram486_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_12_gram514_run0 :=
  box36647_12_gram514_run0_eq

private def box36647_12_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram514_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram514_left : Option (Grid 11) := box36647_12_gram514_leftRows.map Grid.ofRows
private theorem box36647_12_gram514_left_eq : splitChild? row36647Orientation.signs box36647_12_gram514_run0 0 0 4 5 (13398837472052) false = box36647_12_gram514_left := by decide +kernel

private def box36647_12_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram514_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram514_right : Option (Grid 11) := box36647_12_gram514_rightRows.map Grid.ofRows
private theorem box36647_12_gram514_right_eq : splitChild? row36647Orientation.signs box36647_12_gram514_run0 0 0 4 5 (13398837472052) true = box36647_12_gram514_right := by decide +kernel

private def box36647_12_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram514_left.bind (run row36647Orientation.signs 8 0x82a6215443a8a46542659154a06240515041))).map Grid.toRows)
private def box36647_12_gram515_run0 : Option (Grid 11) := box36647_12_gram515_run0Rows.map Grid.ofRows
private theorem box36647_12_gram515_run0_eq : (box36647_12_gram514_left.bind (run row36647Orientation.signs 8 0x82a6215443a8a46542659154a06240515041)) = box36647_12_gram515_run0 := by decide +kernel

private def box36647_12_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram515_run0.bind (run row36647Orientation.signs 1 0x82a6))).map Grid.toRows)
private def box36647_12_gram515_run8 : Option (Grid 11) := box36647_12_gram515_run8Rows.map Grid.ofRows
private theorem box36647_12_gram515_run8_eq : (box36647_12_gram515_run0.bind (run row36647Orientation.signs 1 0x82a6)) = box36647_12_gram515_run8 := by decide +kernel

private theorem box36647_12_gram515_run : box36647_12_gram514_left.bind (run row36647Orientation.signs 9 0x82a6215443a8a46542659154a06240515041) = box36647_12_gram515_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x82a6215443a8a46542659154a06240515041 box36647_12_gram515_run0_eq (box36647_12_gram515_run8_eq)

private def box36647_12_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram515_run8 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram515_left : Option (Grid 11) := box36647_12_gram515_leftRows.map Grid.ofRows
private theorem box36647_12_gram515_left_eq : splitChild? row36647Orientation.signs box36647_12_gram515_run8 0 0 4 6 (-162524551325044) false = box36647_12_gram515_left := by decide +kernel

private def box36647_12_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram515_run8 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram515_right : Option (Grid 11) := box36647_12_gram515_rightRows.map Grid.ofRows
private theorem box36647_12_gram515_right_eq : splitChild? row36647Orientation.signs box36647_12_gram515_run8 0 0 4 6 (-162524551325044) true = box36647_12_gram515_right := by decide +kernel

private def box36647_12_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram515_left.bind (run row36647Orientation.signs 3 0x86a486946194))).map Grid.toRows)
private def box36647_12_gram516_run0 : Option (Grid 11) := box36647_12_gram516_run0Rows.map Grid.ofRows
private theorem box36647_12_gram516_run0_eq : (box36647_12_gram515_left.bind (run row36647Orientation.signs 3 0x86a486946194)) = box36647_12_gram516_run0 := by decide +kernel

private theorem box36647_12_gram516_run : box36647_12_gram515_left.bind (run row36647Orientation.signs 3 0x86a486946194) = box36647_12_gram516_run0 :=
  box36647_12_gram516_run0_eq

private def box36647_12_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram516_run0 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram516_left : Option (Grid 11) := box36647_12_gram516_leftRows.map Grid.ofRows
private theorem box36647_12_gram516_left_eq : splitChild? row36647Orientation.signs box36647_12_gram516_run0 0 0 5 6 (162524551325042) false = box36647_12_gram516_left := by decide +kernel

private def box36647_12_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram516_run0 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram516_right : Option (Grid 11) := box36647_12_gram516_rightRows.map Grid.ofRows
private theorem box36647_12_gram516_right_eq : splitChild? row36647Orientation.signs box36647_12_gram516_run0 0 0 5 6 (162524551325042) true = box36647_12_gram516_right := by decide +kernel

private def box36647_12_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram516_left.bind (run row36647Orientation.signs 8 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6a465a265426521659564506261526052))).map Grid.toRows)
private def box36647_12_gram517_run0 : Option (Grid 11) := box36647_12_gram517_run0Rows.map Grid.ofRows
private theorem box36647_12_gram517_run0_eq : (box36647_12_gram516_left.bind (run row36647Orientation.signs 8 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6a465a265426521659564506261526052)) = box36647_12_gram517_run0 := by decide +kernel

private def box36647_12_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram517_run0.bind (run row36647Orientation.signs 8 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6))).map Grid.toRows)
private def box36647_12_gram517_run8 : Option (Grid 11) := box36647_12_gram517_run8Rows.map Grid.ofRows
private theorem box36647_12_gram517_run8_eq : (box36647_12_gram517_run0.bind (run row36647Orientation.signs 8 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6)) = box36647_12_gram517_run8 := by decide +kernel

private def box36647_12_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram517_run8.bind (run row36647Orientation.signs 8 0x82a9815485a698548654805485a68654904185a692a68065))).map Grid.toRows)
private def box36647_12_gram517_run16 : Option (Grid 11) := box36647_12_gram517_run16Rows.map Grid.ofRows
private theorem box36647_12_gram517_run16_eq : (box36647_12_gram517_run8.bind (run row36647Orientation.signs 8 0x82a9815485a698548654805485a68654904185a692a68065)) = box36647_12_gram517_run16 := by decide +kernel

private def box36647_12_gram517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram517_run16.bind (run row36647Orientation.signs 4 0x82a9815485a69854))).map Grid.toRows)
private def box36647_12_gram517_run24 : Option (Grid 11) := box36647_12_gram517_run24Rows.map Grid.ofRows
private theorem box36647_12_gram517_run24_eq : (box36647_12_gram517_run16.bind (run row36647Orientation.signs 4 0x82a9815485a69854)) = box36647_12_gram517_run24 := by decide +kernel

private theorem box36647_12_gram517_run : box36647_12_gram516_left.bind (run row36647Orientation.signs 28 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6a465a265426521659564506261526052) = box36647_12_gram517_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6a465a265426521659564506261526052 box36647_12_gram517_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6 box36647_12_gram517_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x82a9815485a698548654805485a68654904185a692a68065 box36647_12_gram517_run16_eq (box36647_12_gram517_run24_eq)))

private def box36647_12_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram517_run24 0 0 4 5 (7185266061511) false).map Grid.toRows)
private def box36647_12_gram517_left : Option (Grid 11) := box36647_12_gram517_leftRows.map Grid.ofRows
private theorem box36647_12_gram517_left_eq : splitChild? row36647Orientation.signs box36647_12_gram517_run24 0 0 4 5 (7185266061511) false = box36647_12_gram517_left := by decide +kernel

private def box36647_12_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram517_run24 0 0 4 5 (7185266061511) true).map Grid.toRows)
private def box36647_12_gram517_right : Option (Grid 11) := box36647_12_gram517_rightRows.map Grid.ofRows
private theorem box36647_12_gram517_right_eq : splitChild? row36647Orientation.signs box36647_12_gram517_run24 0 0 4 5 (7185266061511) true = box36647_12_gram517_right := by decide +kernel

private def box36647_12_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram517_left.bind (run row36647Orientation.signs 8 0x823121a08160316063208210a09881946384a0848654915481546154315490548054a062605240525041))).map Grid.toRows)
private def box36647_12_gram518_run0 : Option (Grid 11) := box36647_12_gram518_run0Rows.map Grid.ofRows
private theorem box36647_12_gram518_run0_eq : (box36647_12_gram517_left.bind (run row36647Orientation.signs 8 0x823121a08160316063208210a09881946384a0848654915481546154315490548054a062605240525041)) = box36647_12_gram518_run0 := by decide +kernel

private def box36647_12_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram518_run0.bind (run row36647Orientation.signs 8 0x823121a08160316063208210a09881946384a084865491548154))).map Grid.toRows)
private def box36647_12_gram518_run8 : Option (Grid 11) := box36647_12_gram518_run8Rows.map Grid.ofRows
private theorem box36647_12_gram518_run8_eq : (box36647_12_gram518_run0.bind (run row36647Orientation.signs 8 0x823121a08160316063208210a09881946384a084865491548154)) = box36647_12_gram518_run8 := by decide +kernel

private def box36647_12_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram518_run8.bind (run row36647Orientation.signs 5 0x823121a0816031606320))).map Grid.toRows)
private def box36647_12_gram518_run16 : Option (Grid 11) := box36647_12_gram518_run16Rows.map Grid.ofRows
private theorem box36647_12_gram518_run16_eq : (box36647_12_gram518_run8.bind (run row36647Orientation.signs 5 0x823121a0816031606320)) = box36647_12_gram518_run16 := by decide +kernel

private theorem box36647_12_gram518_run : box36647_12_gram517_left.bind (run row36647Orientation.signs 21 0x823121a08160316063208210a09881946384a0848654915481546154315490548054a062605240525041) = box36647_12_gram518_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x823121a08160316063208210a09881946384a0848654915481546154315490548054a062605240525041 box36647_12_gram518_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x823121a08160316063208210a09881946384a084865491548154 box36647_12_gram518_run8_eq (box36647_12_gram518_run16_eq))

def box36647_12_gram518 : Tree 11 := .close 21 0x823121a08160316063208210a09881946384a0848654915481546154315490548054a062605240525041
private theorem box36647_12_gram518_checked : box36647_12_gram518.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram517_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram518_run (by decide +kernel)

private def box36647_12_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram517_right.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a465426521656194638495648654915481543154805470834382605240528542425150418210))).map Grid.toRows)
private def box36647_12_gram519_run0 : Option (Grid 11) := box36647_12_gram519_run0Rows.map Grid.ofRows
private theorem box36647_12_gram519_run0_eq : (box36647_12_gram517_right.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a465426521656194638495648654915481543154805470834382605240528542425150418210)) = box36647_12_gram519_run0 := by decide +kernel

private def box36647_12_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram519_run0.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a4654265216561946384956486549154815431548054))).map Grid.toRows)
private def box36647_12_gram519_run8 : Option (Grid 11) := box36647_12_gram519_run8Rows.map Grid.ofRows
private theorem box36647_12_gram519_run8_eq : (box36647_12_gram519_run0.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a4654265216561946384956486549154815431548054)) = box36647_12_gram519_run8 := by decide +kernel

private def box36647_12_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram519_run8.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a46542652165))).map Grid.toRows)
private def box36647_12_gram519_run16 : Option (Grid 11) := box36647_12_gram519_run16Rows.map Grid.ofRows
private theorem box36647_12_gram519_run16_eq : (box36647_12_gram519_run8.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a46542652165)) = box36647_12_gram519_run16 := by decide +kernel

private def box36647_12_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram519_run16.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041))).map Grid.toRows)
private def box36647_12_gram519_run24 : Option (Grid 11) := box36647_12_gram519_run24Rows.map Grid.ofRows
private theorem box36647_12_gram519_run24_eq : (box36647_12_gram519_run16.bind (run row36647Orientation.signs 8 0xa210a098a96498548054a08340528542a342504232a1a0619041)) = box36647_12_gram519_run24 := by decide +kernel

private def box36647_12_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram519_run24.bind (run row36647Orientation.signs 5 0xa210a098a96498548054))).map Grid.toRows)
private def box36647_12_gram519_run32 : Option (Grid 11) := box36647_12_gram519_run32Rows.map Grid.ofRows
private theorem box36647_12_gram519_run32_eq : (box36647_12_gram519_run24.bind (run row36647Orientation.signs 5 0xa210a098a96498548054)) = box36647_12_gram519_run32 := by decide +kernel

private theorem box36647_12_gram519_run : box36647_12_gram517_right.bind (run row36647Orientation.signs 37 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a465426521656194638495648654915481543154805470834382605240528542425150418210) = box36647_12_gram519_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a465426521656194638495648654915481543154805470834382605240528542425150418210 box36647_12_gram519_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a4654265216561946384956486549154815431548054 box36647_12_gram519_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a46542652165 box36647_12_gram519_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a098a96498548054a08340528542a342504232a1a0619041 box36647_12_gram519_run24_eq (box36647_12_gram519_run32_eq))))

def box36647_12_gram519 : Tree 11 := .close 37 0xa210a098a96498548054a08340528542a342504232a1a0619041327031606320821085a6a465426521656194638495648654915481543154805470834382605240528542425150418210
private theorem box36647_12_gram519_checked : box36647_12_gram519.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram517_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram519_run (by decide +kernel)

def box36647_12_gram517 : Tree 11 := .split 28 0x82a9815485a698548654805485a68654904185a692a6806586a48194a984a96492549154405285a6a465a265426521659564506261526052 4 5 (7185266061511) box36647_12_gram518 box36647_12_gram519
private theorem box36647_12_gram517_checked : box36647_12_gram517.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram516_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram517_run box36647_12_gram517_left_eq box36647_12_gram517_right_eq box36647_12_gram518_checked box36647_12_gram519_checked

private def box36647_12_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram516_right.bind (run row36647Orientation.signs 8 0x85a6806586a461949154605285a6a46595646372506276526052))).map Grid.toRows)
private def box36647_12_gram520_run0 : Option (Grid 11) := box36647_12_gram520_run0Rows.map Grid.ofRows
private theorem box36647_12_gram520_run0_eq : (box36647_12_gram516_right.bind (run row36647Orientation.signs 8 0x85a6806586a461949154605285a6a46595646372506276526052)) = box36647_12_gram520_run0 := by decide +kernel

private def box36647_12_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram520_run0.bind (run row36647Orientation.signs 5 0x85a6806586a461949154))).map Grid.toRows)
private def box36647_12_gram520_run8 : Option (Grid 11) := box36647_12_gram520_run8Rows.map Grid.ofRows
private theorem box36647_12_gram520_run8_eq : (box36647_12_gram520_run0.bind (run row36647Orientation.signs 5 0x85a6806586a461949154)) = box36647_12_gram520_run8 := by decide +kernel

private theorem box36647_12_gram520_run : box36647_12_gram516_right.bind (run row36647Orientation.signs 13 0x85a6806586a461949154605285a6a46595646372506276526052) = box36647_12_gram520_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a6806586a461949154605285a6a46595646372506276526052 box36647_12_gram520_run0_eq (box36647_12_gram520_run8_eq)

private def box36647_12_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram520_run8 0 0 5 6 (168738122735583) false).map Grid.toRows)
private def box36647_12_gram520_left : Option (Grid 11) := box36647_12_gram520_leftRows.map Grid.ofRows
private theorem box36647_12_gram520_left_eq : splitChild? row36647Orientation.signs box36647_12_gram520_run8 0 0 5 6 (168738122735583) false = box36647_12_gram520_left := by decide +kernel

private def box36647_12_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram520_run8 0 0 5 6 (168738122735583) true).map Grid.toRows)
private def box36647_12_gram520_right : Option (Grid 11) := box36647_12_gram520_rightRows.map Grid.ofRows
private theorem box36647_12_gram520_right_eq : splitChild? row36647Orientation.signs box36647_12_gram520_run8 0 0 5 6 (168738122735583) true = box36647_12_gram520_right := by decide +kernel

private def box36647_12_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram520_left.bind (run row36647Orientation.signs 8 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a7526152605285a6a465a265426595648654))).map Grid.toRows)
private def box36647_12_gram521_run0 : Option (Grid 11) := box36647_12_gram521_run0Rows.map Grid.ofRows
private theorem box36647_12_gram521_run0_eq : (box36647_12_gram520_left.bind (run row36647Orientation.signs 8 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a7526152605285a6a465a265426595648654)) = box36647_12_gram521_run0 := by decide +kernel

private def box36647_12_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram521_run0.bind (run row36647Orientation.signs 8 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a752))).map Grid.toRows)
private def box36647_12_gram521_run8 : Option (Grid 11) := box36647_12_gram521_run8Rows.map Grid.ofRows
private theorem box36647_12_gram521_run8_eq : (box36647_12_gram521_run0.bind (run row36647Orientation.signs 8 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a752)) = box36647_12_gram521_run8 := by decide +kernel

private def box36647_12_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram521_run8.bind (run row36647Orientation.signs 8 0xa482823082a98065985432a1316085a6))).map Grid.toRows)
private def box36647_12_gram521_run16 : Option (Grid 11) := box36647_12_gram521_run16Rows.map Grid.ofRows
private theorem box36647_12_gram521_run16_eq : (box36647_12_gram521_run8.bind (run row36647Orientation.signs 8 0xa482823082a98065985432a1316085a6)) = box36647_12_gram521_run16 := by decide +kernel

private theorem box36647_12_gram521_run : box36647_12_gram520_left.bind (run row36647Orientation.signs 24 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a7526152605285a6a465a265426595648654) = box36647_12_gram521_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a7526152605285a6a465a265426595648654 box36647_12_gram521_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a752 box36647_12_gram521_run8_eq (box36647_12_gram521_run16_eq))

def box36647_12_gram521 : Tree 11 := .close 24 0xa482823082a98065985432a1316085a6317676a571656384a96486549254a7526152605285a6a465a265426595648654
private theorem box36647_12_gram521_checked : box36647_12_gram521.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram520_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram521_run (by decide +kernel)

private def box36647_12_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram520_right.bind (run row36647Orientation.signs 8 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154215480545062405285a6a465a2654265))).map Grid.toRows)
private def box36647_12_gram522_run0 : Option (Grid 11) := box36647_12_gram522_run0Rows.map Grid.ofRows
private theorem box36647_12_gram522_run0_eq : (box36647_12_gram520_right.bind (run row36647Orientation.signs 8 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154215480545062405285a6a465a2654265)) = box36647_12_gram522_run0 := by decide +kernel

private def box36647_12_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram522_run0.bind (run row36647Orientation.signs 8 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154))).map Grid.toRows)
private def box36647_12_gram522_run8 : Option (Grid 11) := box36647_12_gram522_run8Rows.map Grid.ofRows
private theorem box36647_12_gram522_run8_eq : (box36647_12_gram522_run0.bind (run row36647Orientation.signs 8 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154)) = box36647_12_gram522_run8 := by decide +kernel

private def box36647_12_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram522_run8.bind (run row36647Orientation.signs 8 0x42a882a686a4a482821082a998548154))).map Grid.toRows)
private def box36647_12_gram522_run16 : Option (Grid 11) := box36647_12_gram522_run16Rows.map Grid.ofRows
private theorem box36647_12_gram522_run16_eq : (box36647_12_gram522_run8.bind (run row36647Orientation.signs 8 0x42a882a686a4a482821082a998548154)) = box36647_12_gram522_run16 := by decide +kernel

private theorem box36647_12_gram522_run : box36647_12_gram520_right.bind (run row36647Orientation.signs 24 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154215480545062405285a6a465a2654265) = box36647_12_gram522_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154215480545062405285a6a465a2654265 box36647_12_gram522_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154 box36647_12_gram522_run8_eq (box36647_12_gram522_run16_eq))

def box36647_12_gram522 : Tree 11 := .close 24 0x42a882a686a4a482821082a9985481548542821082a985a686a4a96498548154215480545062405285a6a465a2654265
private theorem box36647_12_gram522_checked : box36647_12_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram520_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram522_run (by decide +kernel)

def box36647_12_gram520 : Tree 11 := .split 13 0x85a6806586a461949154605285a6a46595646372506276526052 5 6 (168738122735583) box36647_12_gram521 box36647_12_gram522
private theorem box36647_12_gram520_checked : box36647_12_gram520.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram516_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram520_run box36647_12_gram520_left_eq box36647_12_gram520_right_eq box36647_12_gram521_checked box36647_12_gram522_checked

def box36647_12_gram516 : Tree 11 := .split 3 0x86a486946194 5 6 (162524551325042) box36647_12_gram517 box36647_12_gram520
private theorem box36647_12_gram516_checked : box36647_12_gram516.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram515_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram516_run box36647_12_gram516_left_eq box36647_12_gram516_right_eq box36647_12_gram517_checked box36647_12_gram520_checked

private def box36647_12_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram515_right.bind (run row36647Orientation.signs 6 0x86a4a9649864a46586a46194))).map Grid.toRows)
private def box36647_12_gram523_run0 : Option (Grid 11) := box36647_12_gram523_run0Rows.map Grid.ofRows
private theorem box36647_12_gram523_run0_eq : (box36647_12_gram515_right.bind (run row36647Orientation.signs 6 0x86a4a9649864a46586a46194)) = box36647_12_gram523_run0 := by decide +kernel

private theorem box36647_12_gram523_run : box36647_12_gram515_right.bind (run row36647Orientation.signs 6 0x86a4a9649864a46586a46194) = box36647_12_gram523_run0 :=
  box36647_12_gram523_run0_eq

private def box36647_12_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram523_run0 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram523_left : Option (Grid 11) := box36647_12_gram523_leftRows.map Grid.ofRows
private theorem box36647_12_gram523_left_eq : splitChild? row36647Orientation.signs box36647_12_gram523_run0 0 0 5 6 (162524551325042) false = box36647_12_gram523_left := by decide +kernel

private def box36647_12_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram523_run0 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram523_right : Option (Grid 11) := box36647_12_gram523_rightRows.map Grid.ofRows
private theorem box36647_12_gram523_right_eq : splitChild? row36647Orientation.signs box36647_12_gram523_run0 0 0 5 6 (162524551325042) true = box36647_12_gram523_right := by decide +kernel

private def box36647_12_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram523_left.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152605240527495a465a265426521659564))).map Grid.toRows)
private def box36647_12_gram524_run0 : Option (Grid 11) := box36647_12_gram524_run0Rows.map Grid.ofRows
private theorem box36647_12_gram524_run0_eq : (box36647_12_gram523_left.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152605240527495a465a265426521659564)) = box36647_12_gram524_run0 := by decide +kernel

private def box36647_12_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram524_run0.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152))).map Grid.toRows)
private def box36647_12_gram524_run8 : Option (Grid 11) := box36647_12_gram524_run8Rows.map Grid.ofRows
private theorem box36647_12_gram524_run8_eq : (box36647_12_gram524_run0.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152)) = box36647_12_gram524_run8 := by decide +kernel

private def box36647_12_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram524_run8.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a6))).map Grid.toRows)
private def box36647_12_gram524_run16 : Option (Grid 11) := box36647_12_gram524_run16Rows.map Grid.ofRows
private theorem box36647_12_gram524_run16_eq : (box36647_12_gram524_run8.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a6)) = box36647_12_gram524_run16 := by decide +kernel

private def box36647_12_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram524_run16.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a98096816498549254))).map Grid.toRows)
private def box36647_12_gram524_run24 : Option (Grid 11) := box36647_12_gram524_run24Rows.map Grid.ofRows
private theorem box36647_12_gram524_run24_eq : (box36647_12_gram524_run16.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a98096816498549254)) = box36647_12_gram524_run24 := by decide +kernel

private def box36647_12_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram524_run24.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a980969854708382733270876085609054708360528742))).map Grid.toRows)
private def box36647_12_gram524_run32 : Option (Grid 11) := box36647_12_gram524_run32Rows.map Grid.ofRows
private theorem box36647_12_gram524_run32_eq : (box36647_12_gram524_run24.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a980969854708382733270876085609054708360528742)) = box36647_12_gram524_run32 := by decide +kernel

private def box36647_12_gram524_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram524_run32.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a9809698547083))).map Grid.toRows)
private def box36647_12_gram524_run40 : Option (Grid 11) := box36647_12_gram524_run40Rows.map Grid.ofRows
private theorem box36647_12_gram524_run40_eq : (box36647_12_gram524_run32.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720708382733270872082a9809698547083)) = box36647_12_gram524_run40 := by decide +kernel

private def box36647_12_gram524_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram524_run40.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720))).map Grid.toRows)
private def box36647_12_gram524_run48 : Option (Grid 11) := box36647_12_gram524_run48Rows.map Grid.ofRows
private theorem box36647_12_gram524_run48_eq : (box36647_12_gram524_run40.bind (run row36647Orientation.signs 8 0xa982a94292a842a89854827385428720)) = box36647_12_gram524_run48 := by decide +kernel

private theorem box36647_12_gram524_run : box36647_12_gram523_left.bind (run row36647Orientation.signs 56 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152605240527495a465a265426521659564) = box36647_12_gram524_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152605240527495a465a265426521659564 box36647_12_gram524_run0_eq (run_from_eq row36647Orientation.signs 8 40 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152 box36647_12_gram524_run8_eq (run_from_eq row36647Orientation.signs 8 32 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a6 box36647_12_gram524_run16_eq (run_from_eq row36647Orientation.signs 8 24 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a98096816498549254 box36647_12_gram524_run24_eq (run_from_eq row36647Orientation.signs 8 16 0xa982a94292a842a89854827385428720708382733270872082a980969854708382733270876085609054708360528742 box36647_12_gram524_run32_eq (run_from_eq row36647Orientation.signs 8 8 0xa982a94292a842a89854827385428720708382733270872082a9809698547083 box36647_12_gram524_run40_eq (box36647_12_gram524_run48_eq))))))

def box36647_12_gram524 : Tree 11 := .close 56 0xa982a94292a842a89854827385428720708382733270872082a98096985470838273327087608560905470836052874250428210421082a9809681649854925490546052405250429041421085a692a676a586a48194a96491645062a7526152605240527495a465a265426521659564
private theorem box36647_12_gram524_checked : box36647_12_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram523_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram524_run (by decide +kernel)

private def box36647_12_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram523_right.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052405285a985a692a6a465a26542659564))).map Grid.toRows)
private def box36647_12_gram525_run0 : Option (Grid 11) := box36647_12_gram525_run0Rows.map Grid.ofRows
private theorem box36647_12_gram525_run0_eq : (box36647_12_gram523_right.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052405285a985a692a6a465a26542659564)) = box36647_12_gram525_run0 := by decide +kernel

private def box36647_12_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram525_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052))).map Grid.toRows)
private def box36647_12_gram525_run8 : Option (Grid 11) := box36647_12_gram525_run8Rows.map Grid.ofRows
private theorem box36647_12_gram525_run8_eq : (box36647_12_gram525_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052)) = box36647_12_gram525_run8 := by decide +kernel

private def box36647_12_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram525_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194))).map Grid.toRows)
private def box36647_12_gram525_run16 : Option (Grid 11) := box36647_12_gram525_run16Rows.map Grid.ofRows
private theorem box36647_12_gram525_run16_eq : (box36647_12_gram525_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194)) = box36647_12_gram525_run16 := by decide +kernel

private def box36647_12_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram525_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176))).map Grid.toRows)
private def box36647_12_gram525_run24 : Option (Grid 11) := box36647_12_gram525_run24Rows.map Grid.ofRows
private theorem box36647_12_gram525_run24_eq : (box36647_12_gram525_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421080544052504232a13160421082a93176)) = box36647_12_gram525_run24 := by decide +kernel

private def box36647_12_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram525_run24.bind (run row36647Orientation.signs 4 0x84a2a48282304210))).map Grid.toRows)
private def box36647_12_gram525_run32 : Option (Grid 11) := box36647_12_gram525_run32Rows.map Grid.ofRows
private theorem box36647_12_gram525_run32_eq : (box36647_12_gram525_run24.bind (run row36647Orientation.signs 4 0x84a2a48282304210)) = box36647_12_gram525_run32 := by decide +kernel

private theorem box36647_12_gram525_run : box36647_12_gram523_right.bind (run row36647Orientation.signs 36 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052405285a985a692a6a465a26542659564) = box36647_12_gram525_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052405285a985a692a6a465a26542659564 box36647_12_gram525_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052 box36647_12_gram525_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194 box36647_12_gram525_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x84a2a4828230421080544052504232a13160421082a93176 box36647_12_gram525_run24_eq (box36647_12_gram525_run32_eq))))

def box36647_12_gram525 : Tree 11 := .close 36 0x84a2a4828230421080544052504232a13160421082a93176638498546372605276a5806586a46194a96492549154715421545062a7526052405285a985a692a6a465a26542659564
private theorem box36647_12_gram525_checked : box36647_12_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram523_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram525_run (by decide +kernel)

def box36647_12_gram523 : Tree 11 := .split 6 0x86a4a9649864a46586a46194 5 6 (162524551325042) box36647_12_gram524 box36647_12_gram525
private theorem box36647_12_gram523_checked : box36647_12_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram515_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram523_run box36647_12_gram523_left_eq box36647_12_gram523_right_eq box36647_12_gram524_checked box36647_12_gram525_checked

def box36647_12_gram515 : Tree 11 := .split 9 0x82a6215443a8a46542659154a06240515041 4 6 (-162524551325044) box36647_12_gram516 box36647_12_gram523
private theorem box36647_12_gram515_checked : box36647_12_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram514_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram515_run box36647_12_gram515_left_eq box36647_12_gram515_right_eq box36647_12_gram516_checked box36647_12_gram523_checked

private def box36647_12_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram514_right.bind (run row36647Orientation.signs 2 0xa0525041))).map Grid.toRows)
private def box36647_12_gram526_run0 : Option (Grid 11) := box36647_12_gram526_run0Rows.map Grid.ofRows
private theorem box36647_12_gram526_run0_eq : (box36647_12_gram514_right.bind (run row36647Orientation.signs 2 0xa0525041)) = box36647_12_gram526_run0 := by decide +kernel

private theorem box36647_12_gram526_run : box36647_12_gram514_right.bind (run row36647Orientation.signs 2 0xa0525041) = box36647_12_gram526_run0 :=
  box36647_12_gram526_run0_eq

private def box36647_12_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram526_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram526_left : Option (Grid 11) := box36647_12_gram526_leftRows.map Grid.ofRows
private theorem box36647_12_gram526_left_eq : splitChild? row36647Orientation.signs box36647_12_gram526_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram526_left := by decide +kernel

private def box36647_12_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram526_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram526_right : Option (Grid 11) := box36647_12_gram526_rightRows.map Grid.ofRows
private theorem box36647_12_gram526_right_eq : splitChild? row36647Orientation.signs box36647_12_gram526_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram526_right := by decide +kernel

private def box36647_12_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram526_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869498649564))).map Grid.toRows)
private def box36647_12_gram527_run0 : Option (Grid 11) := box36647_12_gram527_run0Rows.map Grid.ofRows
private theorem box36647_12_gram527_run0_eq : (box36647_12_gram526_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869498649564)) = box36647_12_gram527_run0 := by decide +kernel

private theorem box36647_12_gram527_run : box36647_12_gram526_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869498649564) = box36647_12_gram527_run0 :=
  box36647_12_gram527_run0_eq

private def box36647_12_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram527_run0 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram527_left : Option (Grid 11) := box36647_12_gram527_leftRows.map Grid.ofRows
private theorem box36647_12_gram527_left_eq : splitChild? row36647Orientation.signs box36647_12_gram527_run0 0 0 5 6 (162524551325042) false = box36647_12_gram527_left := by decide +kernel

private def box36647_12_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram527_run0 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram527_right : Option (Grid 11) := box36647_12_gram527_rightRows.map Grid.ofRows
private theorem box36647_12_gram527_right_eq : splitChild? row36647Orientation.signs box36647_12_gram527_run0 0 0 5 6 (162524551325042) true = box36647_12_gram527_right := by decide +kernel

private def box36647_12_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram527_left.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154215461524251a465a265426521659564))).map Grid.toRows)
private def box36647_12_gram528_run0 : Option (Grid 11) := box36647_12_gram528_run0Rows.map Grid.ofRows
private theorem box36647_12_gram528_run0_eq : (box36647_12_gram527_left.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154215461524251a465a265426521659564)) = box36647_12_gram528_run0 := by decide +kernel

private def box36647_12_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram528_run0.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154))).map Grid.toRows)
private def box36647_12_gram528_run8 : Option (Grid 11) := box36647_12_gram528_run8Rows.map Grid.ofRows
private theorem box36647_12_gram528_run8_eq : (box36647_12_gram528_run0.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154)) = box36647_12_gram528_run8 := by decide +kernel

private def box36647_12_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram528_run8.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a16580659854615461526052))).map Grid.toRows)
private def box36647_12_gram528_run16 : Option (Grid 11) := box36647_12_gram528_run16Rows.map Grid.ofRows
private theorem box36647_12_gram528_run16_eq : (box36647_12_gram528_run8.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a16580659854615461526052)) = box36647_12_gram528_run16 := by decide +kernel

private def box36647_12_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram528_run16.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061))).map Grid.toRows)
private def box36647_12_gram528_run24 : Option (Grid 11) := box36647_12_gram528_run24Rows.map Grid.ofRows
private theorem box36647_12_gram528_run24_eq : (box36647_12_gram528_run16.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061)) = box36647_12_gram528_run24 := by decide +kernel

private def box36647_12_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram528_run24.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a061))).map Grid.toRows)
private def box36647_12_gram528_run32 : Option (Grid 11) := box36647_12_gram528_run32Rows.map Grid.ofRows
private theorem box36647_12_gram528_run32_eq : (box36647_12_gram528_run24.bind (run row36647Orientation.signs 8 0x986286a18290928092408140821090a840a8a08490548054a061)) = box36647_12_gram528_run32 := by decide +kernel

private def box36647_12_gram528_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram528_run32.bind (run row36647Orientation.signs 5 0x986286a1829092809240))).map Grid.toRows)
private def box36647_12_gram528_run40 : Option (Grid 11) := box36647_12_gram528_run40Rows.map Grid.ofRows
private theorem box36647_12_gram528_run40_eq : (box36647_12_gram528_run32.bind (run row36647Orientation.signs 5 0x986286a1829092809240)) = box36647_12_gram528_run40 := by decide +kernel

private theorem box36647_12_gram528_run : box36647_12_gram527_left.bind (run row36647Orientation.signs 45 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154215461524251a465a265426521659564) = box36647_12_gram528_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154215461524251a465a265426521659564 box36647_12_gram528_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154 box36647_12_gram528_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a16580659854615461526052 box36647_12_gram528_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061 box36647_12_gram528_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x986286a18290928092408140821090a840a8a08490548054a061 box36647_12_gram528_run32_eq (box36647_12_gram528_run40_eq)))))

def box36647_12_gram528 : Tree 11 := .close 45 0x986286a18290928092408140821090a840a8a08490548054a0615061904182a940a880546052a961a061506181a6a1658065985461546152605250614051502185a686a46194a9649154215461524251a465a265426521659564
private theorem box36647_12_gram528_checked : box36647_12_gram528.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram527_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram528_run (by decide +kernel)

private def box36647_12_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram527_right.bind (run row36647Orientation.signs 8 0x4051615285a6216586a461949154a465a265426595646154))).map Grid.toRows)
private def box36647_12_gram529_run0 : Option (Grid 11) := box36647_12_gram529_run0Rows.map Grid.ofRows
private theorem box36647_12_gram529_run0_eq : (box36647_12_gram527_right.bind (run row36647Orientation.signs 8 0x4051615285a6216586a461949154a465a265426595646154)) = box36647_12_gram529_run0 := by decide +kernel

private def box36647_12_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram529_run0.bind (run row36647Orientation.signs 4 0x4051615285a62165))).map Grid.toRows)
private def box36647_12_gram529_run8 : Option (Grid 11) := box36647_12_gram529_run8Rows.map Grid.ofRows
private theorem box36647_12_gram529_run8_eq : (box36647_12_gram529_run0.bind (run row36647Orientation.signs 4 0x4051615285a62165)) = box36647_12_gram529_run8 := by decide +kernel

private theorem box36647_12_gram529_run : box36647_12_gram527_right.bind (run row36647Orientation.signs 12 0x4051615285a6216586a461949154a465a265426595646154) = box36647_12_gram529_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x4051615285a6216586a461949154a465a265426595646154 box36647_12_gram529_run0_eq (box36647_12_gram529_run8_eq)

private def box36647_12_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram529_run8 0 0 4 5 (19612408882593) false).map Grid.toRows)
private def box36647_12_gram529_left : Option (Grid 11) := box36647_12_gram529_leftRows.map Grid.ofRows
private theorem box36647_12_gram529_left_eq : splitChild? row36647Orientation.signs box36647_12_gram529_run8 0 0 4 5 (19612408882593) false = box36647_12_gram529_left := by decide +kernel

private def box36647_12_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram529_run8 0 0 4 5 (19612408882593) true).map Grid.toRows)
private def box36647_12_gram529_right : Option (Grid 11) := box36647_12_gram529_rightRows.map Grid.ofRows
private theorem box36647_12_gram529_right_eq : splitChild? row36647Orientation.signs box36647_12_gram529_run8 0 0 4 5 (19612408882593) true = box36647_12_gram529_right := by decide +kernel

private def box36647_12_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram529_left.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021a4654265619495649154215442515041))).map Grid.toRows)
private def box36647_12_gram530_run0 : Option (Grid 11) := box36647_12_gram530_run0Rows.map Grid.ofRows
private theorem box36647_12_gram530_run0_eq : (box36647_12_gram529_left.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021a4654265619495649154215442515041)) = box36647_12_gram530_run0 := by decide +kernel

private def box36647_12_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram530_run0.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021))).map Grid.toRows)
private def box36647_12_gram530_run8 : Option (Grid 11) := box36647_12_gram530_run8Rows.map Grid.ofRows
private theorem box36647_12_gram530_run8_eq : (box36647_12_gram530_run0.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021)) = box36647_12_gram530_run8 := by decide +kernel

private def box36647_12_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram530_run8.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4))).map Grid.toRows)
private def box36647_12_gram530_run16 : Option (Grid 11) := box36647_12_gram530_run16Rows.map Grid.ofRows
private theorem box36647_12_gram530_run16_eq : (box36647_12_gram530_run8.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4)) = box36647_12_gram530_run16 := by decide +kernel

private def box36647_12_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram530_run16.bind (run row36647Orientation.signs 7 0x419090a840a8a08498548054a961))).map Grid.toRows)
private def box36647_12_gram530_run24 : Option (Grid 11) := box36647_12_gram530_run24Rows.map Grid.ofRows
private theorem box36647_12_gram530_run24_eq : (box36647_12_gram530_run16.bind (run row36647Orientation.signs 7 0x419090a840a8a08498548054a961)) = box36647_12_gram530_run24 := by decide +kernel

private theorem box36647_12_gram530_run : box36647_12_gram529_left.bind (run row36647Orientation.signs 31 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021a4654265619495649154215442515041) = box36647_12_gram530_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021a4654265619495649154215442515041 box36647_12_gram530_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021 box36647_12_gram530_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4 box36647_12_gram530_run16_eq (box36647_12_gram530_run24_eq)))

def box36647_12_gram530 : Tree 11 := .close 31 0x419090a840a8a08498548054a961a06140519041502185a9a165806586a4a9649854915461542154615260525021a4654265619495649154215442515041
private theorem box36647_12_gram530_checked : box36647_12_gram530.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram529_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram530_run (by decide +kernel)

private def box36647_12_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram529_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165a96495649854915461542154a4524251))).map Grid.toRows)
private def box36647_12_gram531_run0 : Option (Grid 11) := box36647_12_gram531_run0Rows.map Grid.ofRows
private theorem box36647_12_gram531_run0_eq : (box36647_12_gram529_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165a96495649854915461542154a4524251)) = box36647_12_gram531_run0 := by decide +kernel

private def box36647_12_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram531_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165))).map Grid.toRows)
private def box36647_12_gram531_run8 : Option (Grid 11) := box36647_12_gram531_run8Rows.map Grid.ofRows
private theorem box36647_12_gram531_run8_eq : (box36647_12_gram531_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165)) = box36647_12_gram531_run8 := by decide +kernel

private def box36647_12_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram531_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961405190418041a321))).map Grid.toRows)
private def box36647_12_gram531_run16 : Option (Grid 11) := box36647_12_gram531_run16Rows.map Grid.ofRows
private theorem box36647_12_gram531_run16_eq : (box36647_12_gram531_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a961405190418041a321)) = box36647_12_gram531_run16 := by decide +kernel

private def box36647_12_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram531_run16.bind (run row36647Orientation.signs 4 0xa210a09898549054))).map Grid.toRows)
private def box36647_12_gram531_run24 : Option (Grid 11) := box36647_12_gram531_run24Rows.map Grid.ofRows
private theorem box36647_12_gram531_run24_eq : (box36647_12_gram531_run16.bind (run row36647Orientation.signs 4 0xa210a09898549054)) = box36647_12_gram531_run24 := by decide +kernel

private theorem box36647_12_gram531_run : box36647_12_gram529_right.bind (run row36647Orientation.signs 28 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165a96495649854915461542154a4524251) = box36647_12_gram531_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165a96495649854915461542154a4524251 box36647_12_gram531_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165 box36647_12_gram531_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa210a098985490548054a083a342a961405190418041a321 box36647_12_gram531_run16_eq (box36647_12_gram531_run24_eq)))

def box36647_12_gram531 : Tree 11 := .close 28 0xa210a098985490548054a083a342a961405190418041a321a0215021312085a981a943a84265a165a96495649854915461542154a4524251
private theorem box36647_12_gram531_checked : box36647_12_gram531.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram529_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram531_run (by decide +kernel)

def box36647_12_gram529 : Tree 11 := .split 12 0x4051615285a6216586a461949154a465a265426595646154 4 5 (19612408882593) box36647_12_gram530 box36647_12_gram531
private theorem box36647_12_gram529_checked : box36647_12_gram529.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram527_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram529_run box36647_12_gram529_left_eq box36647_12_gram529_right_eq box36647_12_gram530_checked box36647_12_gram531_checked

def box36647_12_gram527 : Tree 11 := .split 7 0x21a66194915482a6869498649564 5 6 (162524551325042) box36647_12_gram528 box36647_12_gram529
private theorem box36647_12_gram527_checked : box36647_12_gram527.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram526_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram527_run box36647_12_gram527_left_eq box36647_12_gram527_right_eq box36647_12_gram528_checked box36647_12_gram529_checked

private def box36647_12_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram526_right.bind (run row36647Orientation.signs 8 0x21659864425121a686a46194915482a6a46542659564))).map Grid.toRows)
private def box36647_12_gram532_run0 : Option (Grid 11) := box36647_12_gram532_run0Rows.map Grid.ofRows
private theorem box36647_12_gram532_run0_eq : (box36647_12_gram526_right.bind (run row36647Orientation.signs 8 0x21659864425121a686a46194915482a6a46542659564)) = box36647_12_gram532_run0 := by decide +kernel

private def box36647_12_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram532_run0.bind (run row36647Orientation.signs 3 0x216598644251))).map Grid.toRows)
private def box36647_12_gram532_run8 : Option (Grid 11) := box36647_12_gram532_run8Rows.map Grid.ofRows
private theorem box36647_12_gram532_run8_eq : (box36647_12_gram532_run0.bind (run row36647Orientation.signs 3 0x216598644251)) = box36647_12_gram532_run8 := by decide +kernel

private theorem box36647_12_gram532_run : box36647_12_gram526_right.bind (run row36647Orientation.signs 11 0x21659864425121a686a46194915482a6a46542659564) = box36647_12_gram532_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x21659864425121a686a46194915482a6a46542659564 box36647_12_gram532_run0_eq (box36647_12_gram532_run8_eq)

private def box36647_12_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram532_run8 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram532_left : Option (Grid 11) := box36647_12_gram532_leftRows.map Grid.ofRows
private theorem box36647_12_gram532_left_eq : splitChild? row36647Orientation.signs box36647_12_gram532_run8 0 0 5 6 (162524551325042) false = box36647_12_gram532_left := by decide +kernel

private def box36647_12_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram532_run8 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram532_right : Option (Grid 11) := box36647_12_gram532_rightRows.map Grid.ofRows
private theorem box36647_12_gram532_right_eq : splitChild? row36647Orientation.signs box36647_12_gram532_run8 0 0 5 6 (162524551325042) true = box36647_12_gram532_right := by decide +kernel

private def box36647_12_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram532_left.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694a9649864956491646154645261526052))).map Grid.toRows)
private def box36647_12_gram533_run0 : Option (Grid 11) := box36647_12_gram533_run0Rows.map Grid.ofRows
private theorem box36647_12_gram533_run0_eq : (box36647_12_gram532_left.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694a9649864956491646154645261526052)) = box36647_12_gram533_run0 := by decide +kernel

private def box36647_12_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram533_run0.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694))).map Grid.toRows)
private def box36647_12_gram533_run8 : Option (Grid 11) := box36647_12_gram533_run8Rows.map Grid.ofRows
private theorem box36647_12_gram533_run8_eq : (box36647_12_gram533_run0.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694)) = box36647_12_gram533_run8 := by decide +kernel

private def box36647_12_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram533_run8.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a061906150619051405160215021))).map Grid.toRows)
private def box36647_12_gram533_run16 : Option (Grid 11) := box36647_12_gram533_run16Rows.map Grid.ofRows
private theorem box36647_12_gram533_run16_eq : (box36647_12_gram533_run8.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a061906150619051405160215021)) = box36647_12_gram533_run16 := by decide +kernel

private def box36647_12_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram533_run16.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a964916498549254905464526152))).map Grid.toRows)
private def box36647_12_gram533_run24 : Option (Grid 11) := box36647_12_gram533_run24Rows.map Grid.ofRows
private theorem box36647_12_gram533_run24_eq : (box36647_12_gram533_run16.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a486948194a964916498549254905464526152)) = box36647_12_gram533_run24 := by decide +kernel

private def box36647_12_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram533_run24.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a48694))).map Grid.toRows)
private def box36647_12_gram533_run32 : Option (Grid 11) := box36647_12_gram533_run32Rows.map Grid.ofRows
private theorem box36647_12_gram533_run32_eq : (box36647_12_gram533_run24.bind (run row36647Orientation.signs 8 0x986098208610821082a980a990a881a6806586a48694)) = box36647_12_gram533_run32 := by decide +kernel

private def box36647_12_gram533_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram533_run32.bind (run row36647Orientation.signs 3 0x986098208610))).map Grid.toRows)
private def box36647_12_gram533_run40 : Option (Grid 11) := box36647_12_gram533_run40Rows.map Grid.ofRows
private theorem box36647_12_gram533_run40_eq : (box36647_12_gram533_run32.bind (run row36647Orientation.signs 3 0x986098208610)) = box36647_12_gram533_run40 := by decide +kernel

private theorem box36647_12_gram533_run : box36647_12_gram532_left.bind (run row36647Orientation.signs 43 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694a9649864956491646154645261526052) = box36647_12_gram533_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694a9649864956491646154645261526052 box36647_12_gram533_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694 box36647_12_gram533_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a061906150619051405160215021 box36647_12_gram533_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x986098208610821082a980a990a881a6806586a486948194a964916498549254905464526152 box36647_12_gram533_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x986098208610821082a980a990a881a6806586a48694 box36647_12_gram533_run32_eq (box36647_12_gram533_run40_eq)))))

def box36647_12_gram533 : Tree 11 := .close 43 0x986098208610821082a980a990a881a6806586a486948194a9649164985492549054645261526052a06190615061905140516021502185a985a6a465a2654265a16521658694a9649864956491646154645261526052
private theorem box36647_12_gram533_checked : box36647_12_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram532_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram533_run (by decide +kernel)

private def box36647_12_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram532_right.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154215464526152a465a265426521659564))).map Grid.toRows)
private def box36647_12_gram534_run0 : Option (Grid 11) := box36647_12_gram534_run0Rows.map Grid.ofRows
private theorem box36647_12_gram534_run0_eq : (box36647_12_gram532_right.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154215464526152a465a265426521659564)) = box36647_12_gram534_run0 := by decide +kernel

private def box36647_12_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram534_run0.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154))).map Grid.toRows)
private def box36647_12_gram534_run8 : Option (Grid 11) := box36647_12_gram534_run8Rows.map Grid.ofRows
private theorem box36647_12_gram534_run8_eq : (box36647_12_gram534_run0.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154)) = box36647_12_gram534_run8 := by decide +kernel

private def box36647_12_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram534_run8.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021))).map Grid.toRows)
private def box36647_12_gram534_run16 : Option (Grid 11) := box36647_12_gram534_run16Rows.map Grid.ofRows
private theorem box36647_12_gram534_run16_eq : (box36647_12_gram534_run8.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021)) = box36647_12_gram534_run16 := by decide +kernel

private def box36647_12_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram534_run16.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154))).map Grid.toRows)
private def box36647_12_gram534_run24 : Option (Grid 11) := box36647_12_gram534_run24Rows.map Grid.ofRows
private theorem box36647_12_gram534_run24_eq : (box36647_12_gram534_run16.bind (run row36647Orientation.signs 8 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154)) = box36647_12_gram534_run24 := by decide +kernel

private def box36647_12_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram534_run24.bind (run row36647Orientation.signs 8 0x908686a4a482605250619041402186108210))).map Grid.toRows)
private def box36647_12_gram534_run32 : Option (Grid 11) := box36647_12_gram534_run32Rows.map Grid.ofRows
private theorem box36647_12_gram534_run32_eq : (box36647_12_gram534_run24.bind (run row36647Orientation.signs 8 0x908686a4a482605250619041402186108210)) = box36647_12_gram534_run32 := by decide +kernel

private def box36647_12_gram534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram534_run32.bind (run row36647Orientation.signs 1 0x9086))).map Grid.toRows)
private def box36647_12_gram534_run40 : Option (Grid 11) := box36647_12_gram534_run40Rows.map Grid.ofRows
private theorem box36647_12_gram534_run40_eq : (box36647_12_gram534_run32.bind (run row36647Orientation.signs 1 0x9086)) = box36647_12_gram534_run40 := by decide +kernel

private theorem box36647_12_gram534_run : box36647_12_gram532_right.bind (run row36647Orientation.signs 41 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154215464526152a465a265426521659564) = box36647_12_gram534_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154215464526152a465a265426521659564 box36647_12_gram534_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154 box36647_12_gram534_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021 box36647_12_gram534_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154 box36647_12_gram534_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x908686a4a482605250619041402186108210 box36647_12_gram534_run32_eq (box36647_12_gram534_run40_eq)))))

def box36647_12_gram534 : Tree 11 := .close 41 0x908686a4a48260525061904140218610821082a981a990a880958194916498546154905461526052a961a06190514051a021502185a985a686a46194a96495649154215464526152a465a265426521659564
private theorem box36647_12_gram534_checked : box36647_12_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram532_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram534_run (by decide +kernel)

def box36647_12_gram532 : Tree 11 := .split 11 0x21659864425121a686a46194915482a6a46542659564 5 6 (162524551325042) box36647_12_gram533 box36647_12_gram534
private theorem box36647_12_gram532_checked : box36647_12_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram526_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram532_run box36647_12_gram532_left_eq box36647_12_gram532_right_eq box36647_12_gram533_checked box36647_12_gram534_checked

def box36647_12_gram526 : Tree 11 := .split 2 0xa0525041 4 6 (-162524551325044) box36647_12_gram527 box36647_12_gram532
private theorem box36647_12_gram526_checked : box36647_12_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram514_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram526_run box36647_12_gram526_left_eq box36647_12_gram526_right_eq box36647_12_gram527_checked box36647_12_gram532_checked

def box36647_12_gram514 : Tree 11 := .split 1 0x42a6 4 5 (13398837472052) box36647_12_gram515 box36647_12_gram526
theorem box36647_12_gram514_checked : box36647_12_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram486_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram514_run box36647_12_gram514_left_eq box36647_12_gram514_right_eq box36647_12_gram515_checked box36647_12_gram526_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
