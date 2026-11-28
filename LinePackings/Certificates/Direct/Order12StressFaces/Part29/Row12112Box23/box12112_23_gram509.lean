module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram465_right.bind (run row12112Orientation.signs 2 0x50636532))).map Grid.toRows)
private def box12112_23_gram509_run0 : Option (Grid 12) := box12112_23_gram509_run0Rows.map Grid.ofRows
private theorem box12112_23_gram509_run0_eq : (box12112_23_gram465_right.bind (run row12112Orientation.signs 2 0x50636532)) = box12112_23_gram509_run0 := by decide +kernel

private theorem box12112_23_gram509_run : box12112_23_gram465_right.bind (run row12112Orientation.signs 2 0x50636532) = box12112_23_gram509_run0 :=
  box12112_23_gram509_run0_eq

private def box12112_23_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram509_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram509_left : Option (Grid 12) := box12112_23_gram509_leftRows.map Grid.ofRows
private theorem box12112_23_gram509_left_eq : splitChild? row12112Orientation.signs box12112_23_gram509_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram509_left := by decide +kernel

private def box12112_23_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram509_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram509_right : Option (Grid 12) := box12112_23_gram509_rightRows.map Grid.ofRows
private theorem box12112_23_gram509_right_eq : splitChild? row12112Orientation.signs box12112_23_gram509_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram509_right := by decide +kernel

private def box12112_23_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram509_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_23_gram510_run0 : Option (Grid 12) := box12112_23_gram510_run0Rows.map Grid.ofRows
private theorem box12112_23_gram510_run0_eq : (box12112_23_gram509_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_23_gram510_run0 := by decide +kernel

private theorem box12112_23_gram510_run : box12112_23_gram509_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_23_gram510_run0 :=
  box12112_23_gram510_run0_eq

private def box12112_23_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram510_run0 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram510_left : Option (Grid 12) := box12112_23_gram510_leftRows.map Grid.ofRows
private theorem box12112_23_gram510_left_eq : splitChild? row12112Orientation.signs box12112_23_gram510_run0 0 0 2 3 (73986708795910) false = box12112_23_gram510_left := by decide +kernel

private def box12112_23_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram510_run0 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram510_right : Option (Grid 12) := box12112_23_gram510_rightRows.map Grid.ofRows
private theorem box12112_23_gram510_right_eq : splitChild? row12112Orientation.signs box12112_23_gram510_run0 0 0 2 3 (73986708795910) true = box12112_23_gram510_right := by decide +kernel

private def box12112_23_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram510_left.bind (run row12112Orientation.signs 5 0x8652a052653251322130))).map Grid.toRows)
private def box12112_23_gram511_run0 : Option (Grid 12) := box12112_23_gram511_run0Rows.map Grid.ofRows
private theorem box12112_23_gram511_run0_eq : (box12112_23_gram510_left.bind (run row12112Orientation.signs 5 0x8652a052653251322130)) = box12112_23_gram511_run0 := by decide +kernel

private theorem box12112_23_gram511_run : box12112_23_gram510_left.bind (run row12112Orientation.signs 5 0x8652a052653251322130) = box12112_23_gram511_run0 :=
  box12112_23_gram511_run0_eq

private def box12112_23_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram511_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram511_left : Option (Grid 12) := box12112_23_gram511_leftRows.map Grid.ofRows
private theorem box12112_23_gram511_left_eq : splitChild? row12112Orientation.signs box12112_23_gram511_run0 0 0 3 6 (7006116209494) false = box12112_23_gram511_left := by decide +kernel

private def box12112_23_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram511_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram511_right : Option (Grid 12) := box12112_23_gram511_rightRows.map Grid.ofRows
private theorem box12112_23_gram511_right_eq : splitChild? row12112Orientation.signs box12112_23_gram511_run0 0 0 3 6 (7006116209494) true = box12112_23_gram511_right := by decide +kernel

private def box12112_23_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram511_left.bind (run row12112Orientation.signs 24 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16265326032))).map Grid.toRows)
private def box12112_23_gram512_run0 : Option (Grid 12) := box12112_23_gram512_run0Rows.map Grid.ofRows
private theorem box12112_23_gram512_run0_eq : (box12112_23_gram511_left.bind (run row12112Orientation.signs 24 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16265326032)) = box12112_23_gram512_run0 := by decide +kernel

private theorem box12112_23_gram512_run : box12112_23_gram511_left.bind (run row12112Orientation.signs 24 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16265326032) = box12112_23_gram512_run0 :=
  box12112_23_gram512_run0_eq

private def box12112_23_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram512_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram512_left : Option (Grid 12) := box12112_23_gram512_leftRows.map Grid.ofRows
private theorem box12112_23_gram512_left_eq : splitChild? row12112Orientation.signs box12112_23_gram512_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram512_left := by decide +kernel

private def box12112_23_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram512_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram512_right : Option (Grid 12) := box12112_23_gram512_rightRows.map Grid.ofRows
private theorem box12112_23_gram512_right_eq : splitChild? row12112Orientation.signs box12112_23_gram512_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram512_right := by decide +kernel

private def box12112_23_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram512_left.bind (run row12112Orientation.signs 7 0xb372b263b372b263b37272835382))).map Grid.toRows)
private def box12112_23_gram513_run0 : Option (Grid 12) := box12112_23_gram513_run0Rows.map Grid.ofRows
private theorem box12112_23_gram513_run0_eq : (box12112_23_gram512_left.bind (run row12112Orientation.signs 7 0xb372b263b372b263b37272835382)) = box12112_23_gram513_run0 := by decide +kernel

private theorem box12112_23_gram513_run : box12112_23_gram512_left.bind (run row12112Orientation.signs 7 0xb372b263b372b263b37272835382) = box12112_23_gram513_run0 :=
  box12112_23_gram513_run0_eq

private def box12112_23_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram513_run0 0 0 2 3 (65995894580335) false).map Grid.toRows)
private def box12112_23_gram513_left : Option (Grid 12) := box12112_23_gram513_leftRows.map Grid.ofRows
private theorem box12112_23_gram513_left_eq : splitChild? row12112Orientation.signs box12112_23_gram513_run0 0 0 2 3 (65995894580335) false = box12112_23_gram513_left := by decide +kernel

private def box12112_23_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram513_run0 0 0 2 3 (65995894580335) true).map Grid.toRows)
private def box12112_23_gram513_right : Option (Grid 12) := box12112_23_gram513_rightRows.map Grid.ofRows
private theorem box12112_23_gram513_right_eq : splitChild? row12112Orientation.signs box12112_23_gram513_run0 0 0 2 3 (65995894580335) true = box12112_23_gram513_right := by decide +kernel

private def box12112_23_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram513_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130))).map Grid.toRows)
private def box12112_23_gram514_run0 : Option (Grid 12) := box12112_23_gram514_run0Rows.map Grid.ofRows
private theorem box12112_23_gram514_run0_eq : (box12112_23_gram513_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130)) = box12112_23_gram514_run0 := by decide +kernel

private theorem box12112_23_gram514_run : box12112_23_gram513_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130) = box12112_23_gram514_run0 :=
  box12112_23_gram514_run0_eq

def box12112_23_gram514 : Tree 12 := .close 10 0xb1a5a194b5635382918251826532b13281322130
private theorem box12112_23_gram514_checked : box12112_23_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram513_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram514_run (by decide +kernel)

private def box12112_23_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram513_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram515_run0 : Option (Grid 12) := box12112_23_gram515_run0Rows.map Grid.ofRows
private theorem box12112_23_gram515_run0_eq : (box12112_23_gram513_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_23_gram515_run0 := by decide +kernel

private theorem box12112_23_gram515_run : box12112_23_gram513_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_23_gram515_run0 :=
  box12112_23_gram515_run0_eq

def box12112_23_gram515 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_23_gram515_checked : box12112_23_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram513_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram515_run (by decide +kernel)

def box12112_23_gram513 : Tree 12 := .split 7 0xb372b263b372b263b37272835382 2 3 (65995894580335) box12112_23_gram514 box12112_23_gram515
private theorem box12112_23_gram513_checked : box12112_23_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram513_run box12112_23_gram513_left_eq box12112_23_gram513_right_eq box12112_23_gram514_checked box12112_23_gram515_checked

private def box12112_23_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram512_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8b3875386a8b5b873b863b563b263b0636532b3875386b873b8635082b37265325386a086a8b57283b873b863b563b2638063a653658253825182b37286328132))).map Grid.toRows)
private def box12112_23_gram516_run0 : Option (Grid 12) := box12112_23_gram516_run0Rows.map Grid.ofRows
private theorem box12112_23_gram516_run0_eq : (box12112_23_gram512_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8b3875386a8b5b873b863b563b263b0636532b3875386b873b8635082b37265325386a086a8b57283b873b863b563b2638063a653658253825182b37286328132)) = box12112_23_gram516_run0 := by decide +kernel

private def box12112_23_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram516_run0.bind (run row12112Orientation.signs 22 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8))).map Grid.toRows)
private def box12112_23_gram516_run32 : Option (Grid 12) := box12112_23_gram516_run32Rows.map Grid.ofRows
private theorem box12112_23_gram516_run32_eq : (box12112_23_gram516_run0.bind (run row12112Orientation.signs 22 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8)) = box12112_23_gram516_run32 := by decide +kernel

private theorem box12112_23_gram516_run : box12112_23_gram512_right.bind (run row12112Orientation.signs 54 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8b3875386a8b5b873b863b563b263b0636532b3875386b873b8635082b37265325386a086a8b57283b873b863b563b2638063a653658253825182b37286328132) = box12112_23_gram516_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8b3875386a8b5b873b863b563b263b0636532b3875386b873b8635082b37265325386a086a8b57283b873b863b563b2638063a653658253825182b37286328132 box12112_23_gram516_run0_eq (box12112_23_gram516_run32_eq)

def box12112_23_gram516 : Tree 12 := .close 54 0x51bab1a5a194b563918281526532b13251bab3875386b1a5b873b863b563b263a1526532b132a250a2b8a0b8b3875386a8b5b873b863b563b263b0636532b3875386b873b8635082b37265325386a086a8b57283b873b863b563b2638063a653658253825182b37286328132
private theorem box12112_23_gram516_checked : box12112_23_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram516_run (by decide +kernel)

def box12112_23_gram512 : Tree 12 := .split 24 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b3728173b263b3727132728372637683b263b16265326032 2 8 (-105745263104633) box12112_23_gram513 box12112_23_gram516
private theorem box12112_23_gram512_checked : box12112_23_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram512_run box12112_23_gram512_left_eq box12112_23_gram512_right_eq box12112_23_gram513_checked box12112_23_gram516_checked

private def box12112_23_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram511_right.bind (run row12112Orientation.signs 9 0x81737132728372637683b162865265326132))).map Grid.toRows)
private def box12112_23_gram517_run0 : Option (Grid 12) := box12112_23_gram517_run0Rows.map Grid.ofRows
private theorem box12112_23_gram517_run0_eq : (box12112_23_gram511_right.bind (run row12112Orientation.signs 9 0x81737132728372637683b162865265326132)) = box12112_23_gram517_run0 := by decide +kernel

private theorem box12112_23_gram517_run : box12112_23_gram511_right.bind (run row12112Orientation.signs 9 0x81737132728372637683b162865265326132) = box12112_23_gram517_run0 :=
  box12112_23_gram517_run0_eq

private def box12112_23_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram517_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram517_left : Option (Grid 12) := box12112_23_gram517_leftRows.map Grid.ofRows
private theorem box12112_23_gram517_left_eq : splitChild? row12112Orientation.signs box12112_23_gram517_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram517_left := by decide +kernel

private def box12112_23_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram517_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram517_right : Option (Grid 12) := box12112_23_gram517_rightRows.map Grid.ofRows
private theorem box12112_23_gram517_right_eq : splitChild? row12112Orientation.signs box12112_23_gram517_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram517_right := by decide +kernel

private def box12112_23_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram517_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b3727283b2635382))).map Grid.toRows)
private def box12112_23_gram518_run0 : Option (Grid 12) := box12112_23_gram518_run0Rows.map Grid.ofRows
private theorem box12112_23_gram518_run0_eq : (box12112_23_gram517_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b3727283b2635382)) = box12112_23_gram518_run0 := by decide +kernel

private theorem box12112_23_gram518_run : box12112_23_gram517_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b3727283b2635382) = box12112_23_gram518_run0 :=
  box12112_23_gram518_run0_eq

private def box12112_23_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram518_run0 0 0 2 3 (65995894580335) false).map Grid.toRows)
private def box12112_23_gram518_left : Option (Grid 12) := box12112_23_gram518_leftRows.map Grid.ofRows
private theorem box12112_23_gram518_left_eq : splitChild? row12112Orientation.signs box12112_23_gram518_run0 0 0 2 3 (65995894580335) false = box12112_23_gram518_left := by decide +kernel

private def box12112_23_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram518_run0 0 0 2 3 (65995894580335) true).map Grid.toRows)
private def box12112_23_gram518_right : Option (Grid 12) := box12112_23_gram518_rightRows.map Grid.ofRows
private theorem box12112_23_gram518_right_eq : splitChild? row12112Orientation.signs box12112_23_gram518_run0 0 0 2 3 (65995894580335) true = box12112_23_gram518_right := by decide +kernel

private def box12112_23_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram518_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563918251826532b13281322130))).map Grid.toRows)
private def box12112_23_gram519_run0 : Option (Grid 12) := box12112_23_gram519_run0Rows.map Grid.ofRows
private theorem box12112_23_gram519_run0_eq : (box12112_23_gram518_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563918251826532b13281322130)) = box12112_23_gram519_run0 := by decide +kernel

private theorem box12112_23_gram519_run : box12112_23_gram518_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563918251826532b13281322130) = box12112_23_gram519_run0 :=
  box12112_23_gram519_run0_eq

def box12112_23_gram519 : Tree 12 := .close 9 0xb1a5a194b563918251826532b13281322130
private theorem box12112_23_gram519_checked : box12112_23_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram519_run (by decide +kernel)

private def box12112_23_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram518_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram520_run0 : Option (Grid 12) := box12112_23_gram520_run0Rows.map Grid.ofRows
private theorem box12112_23_gram520_run0_eq : (box12112_23_gram518_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563518293626532b1328132513292712130)) = box12112_23_gram520_run0 := by decide +kernel

private theorem box12112_23_gram520_run : box12112_23_gram518_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563518293626532b1328132513292712130) = box12112_23_gram520_run0 :=
  box12112_23_gram520_run0_eq

def box12112_23_gram520 : Tree 12 := .close 12 0xb1a5a1949183b563518293626532b1328132513292712130
private theorem box12112_23_gram520_checked : box12112_23_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram520_run (by decide +kernel)

def box12112_23_gram518 : Tree 12 := .split 8 0xb372b263b372b263b3727283b2635382 2 3 (65995894580335) box12112_23_gram519 box12112_23_gram520
private theorem box12112_23_gram518_checked : box12112_23_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram517_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram518_run box12112_23_gram518_left_eq box12112_23_gram518_right_eq box12112_23_gram519_checked box12112_23_gram520_checked

private def box12112_23_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram517_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_23_gram521_run0 : Option (Grid 12) := box12112_23_gram521_run0Rows.map Grid.ofRows
private theorem box12112_23_gram521_run0_eq : (box12112_23_gram517_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_23_gram521_run0 := by decide +kernel

private theorem box12112_23_gram521_run : box12112_23_gram517_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_23_gram521_run0 :=
  box12112_23_gram521_run0_eq

def box12112_23_gram521 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_23_gram521_checked : box12112_23_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram517_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram521_run (by decide +kernel)

def box12112_23_gram517 : Tree 12 := .split 9 0x81737132728372637683b162865265326132 2 8 (-105745263104633) box12112_23_gram518 box12112_23_gram521
private theorem box12112_23_gram517_checked : box12112_23_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram511_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram517_run box12112_23_gram517_left_eq box12112_23_gram517_right_eq box12112_23_gram518_checked box12112_23_gram521_checked

def box12112_23_gram511 : Tree 12 := .split 5 0x8652a052653251322130 3 6 (7006116209494) box12112_23_gram512 box12112_23_gram517
private theorem box12112_23_gram511_checked : box12112_23_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram511_run box12112_23_gram511_left_eq box12112_23_gram511_right_eq box12112_23_gram512_checked box12112_23_gram517_checked

private def box12112_23_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram510_right.bind (run row12112Orientation.signs 5 0x92717283513272302130))).map Grid.toRows)
private def box12112_23_gram522_run0 : Option (Grid 12) := box12112_23_gram522_run0Rows.map Grid.ofRows
private theorem box12112_23_gram522_run0_eq : (box12112_23_gram510_right.bind (run row12112Orientation.signs 5 0x92717283513272302130)) = box12112_23_gram522_run0 := by decide +kernel

private theorem box12112_23_gram522_run : box12112_23_gram510_right.bind (run row12112Orientation.signs 5 0x92717283513272302130) = box12112_23_gram522_run0 :=
  box12112_23_gram522_run0_eq

private def box12112_23_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram522_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram522_left : Option (Grid 12) := box12112_23_gram522_leftRows.map Grid.ofRows
private theorem box12112_23_gram522_left_eq : splitChild? row12112Orientation.signs box12112_23_gram522_run0 0 0 3 6 (7006116209494) false = box12112_23_gram522_left := by decide +kernel

private def box12112_23_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram522_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram522_right : Option (Grid 12) := box12112_23_gram522_rightRows.map Grid.ofRows
private theorem box12112_23_gram522_right_eq : splitChild? row12112Orientation.signs box12112_23_gram522_run0 0 0 3 6 (7006116209494) true = box12112_23_gram522_right := by decide +kernel

private def box12112_23_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram522_left.bind (run row12112Orientation.signs 5 0x86739362b16261326032))).map Grid.toRows)
private def box12112_23_gram523_run0 : Option (Grid 12) := box12112_23_gram523_run0Rows.map Grid.ofRows
private theorem box12112_23_gram523_run0_eq : (box12112_23_gram522_left.bind (run row12112Orientation.signs 5 0x86739362b16261326032)) = box12112_23_gram523_run0 := by decide +kernel

private theorem box12112_23_gram523_run : box12112_23_gram522_left.bind (run row12112Orientation.signs 5 0x86739362b16261326032) = box12112_23_gram523_run0 :=
  box12112_23_gram523_run0_eq

private def box12112_23_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram523_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram523_left : Option (Grid 12) := box12112_23_gram523_leftRows.map Grid.ofRows
private theorem box12112_23_gram523_left_eq : splitChild? row12112Orientation.signs box12112_23_gram523_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram523_left := by decide +kernel

private def box12112_23_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram523_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram523_right : Option (Grid 12) := box12112_23_gram523_rightRows.map Grid.ofRows
private theorem box12112_23_gram523_right_eq : splitChild? row12112Orientation.signs box12112_23_gram523_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram523_right := by decide +kernel

private def box12112_23_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram523_left.bind (run row12112Orientation.signs 10 0x9071728570639031752176837283918386328132))).map Grid.toRows)
private def box12112_23_gram524_run0 : Option (Grid 12) := box12112_23_gram524_run0Rows.map Grid.ofRows
private theorem box12112_23_gram524_run0_eq : (box12112_23_gram523_left.bind (run row12112Orientation.signs 10 0x9071728570639031752176837283918386328132)) = box12112_23_gram524_run0 := by decide +kernel

private theorem box12112_23_gram524_run : box12112_23_gram523_left.bind (run row12112Orientation.signs 10 0x9071728570639031752176837283918386328132) = box12112_23_gram524_run0 :=
  box12112_23_gram524_run0_eq

private def box12112_23_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram524_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram524_left : Option (Grid 12) := box12112_23_gram524_leftRows.map Grid.ofRows
private theorem box12112_23_gram524_left_eq : splitChild? row12112Orientation.signs box12112_23_gram524_run0 0 0 2 3 (81977523011485) false = box12112_23_gram524_left := by decide +kernel

private def box12112_23_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram524_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram524_right : Option (Grid 12) := box12112_23_gram524_rightRows.map Grid.ofRows
private theorem box12112_23_gram524_right_eq : splitChild? row12112Orientation.signs box12112_23_gram524_run0 0 0 2 3 (81977523011485) true = box12112_23_gram524_right := by decide +kernel

private def box12112_23_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram524_left.bind (run row12112Orientation.signs 25 0x9481846186906198819690869183806386929362906281329271928671838163869072839183936290628132613260322130))).map Grid.toRows)
private def box12112_23_gram525_run0 : Option (Grid 12) := box12112_23_gram525_run0Rows.map Grid.ofRows
private theorem box12112_23_gram525_run0_eq : (box12112_23_gram524_left.bind (run row12112Orientation.signs 25 0x9481846186906198819690869183806386929362906281329271928671838163869072839183936290628132613260322130)) = box12112_23_gram525_run0 := by decide +kernel

private theorem box12112_23_gram525_run : box12112_23_gram524_left.bind (run row12112Orientation.signs 25 0x9481846186906198819690869183806386929362906281329271928671838163869072839183936290628132613260322130) = box12112_23_gram525_run0 :=
  box12112_23_gram525_run0_eq

def box12112_23_gram525 : Tree 12 := .close 25 0x9481846186906198819690869183806386929362906281329271928671838163869072839183936290628132613260322130
private theorem box12112_23_gram525_checked : box12112_23_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram524_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram525_run (by decide +kernel)

private def box12112_23_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram524_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_23_gram526_run0 : Option (Grid 12) := box12112_23_gram526_run0Rows.map Grid.ofRows
private theorem box12112_23_gram526_run0_eq : (box12112_23_gram524_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_23_gram526_run0 := by decide +kernel

private theorem box12112_23_gram526_run : box12112_23_gram524_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_23_gram526_run0 :=
  box12112_23_gram526_run0_eq

def box12112_23_gram526 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_23_gram526_checked : box12112_23_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram524_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram526_run (by decide +kernel)

def box12112_23_gram524 : Tree 12 := .split 10 0x9071728570639031752176837283918386328132 2 3 (81977523011485) box12112_23_gram525 box12112_23_gram526
private theorem box12112_23_gram524_checked : box12112_23_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram523_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram524_run box12112_23_gram524_left_eq box12112_23_gram524_right_eq box12112_23_gram525_checked box12112_23_gram526_checked

private def box12112_23_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram523_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372837263768386528152653251325382))).map Grid.toRows)
private def box12112_23_gram527_run0 : Option (Grid 12) := box12112_23_gram527_run0Rows.map Grid.ofRows
private theorem box12112_23_gram527_run0_eq : (box12112_23_gram523_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372837263768386528152653251325382)) = box12112_23_gram527_run0 := by decide +kernel

private theorem box12112_23_gram527_run : box12112_23_gram523_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372837263768386528152653251325382) = box12112_23_gram527_run0 :=
  box12112_23_gram527_run0_eq

private def box12112_23_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram527_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram527_left : Option (Grid 12) := box12112_23_gram527_leftRows.map Grid.ofRows
private theorem box12112_23_gram527_left_eq : splitChild? row12112Orientation.signs box12112_23_gram527_run0 0 0 2 3 (81977523011485) false = box12112_23_gram527_left := by decide +kernel

private def box12112_23_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram527_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram527_right : Option (Grid 12) := box12112_23_gram527_rightRows.map Grid.ofRows
private theorem box12112_23_gram527_right_eq : splitChild? row12112Orientation.signs box12112_23_gram527_run0 0 0 2 3 (81977523011485) true = box12112_23_gram527_right := by decide +kernel

private def box12112_23_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram527_left.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b17286326532813251322130))).map Grid.toRows)
private def box12112_23_gram528_run0 : Option (Grid 12) := box12112_23_gram528_run0Rows.map Grid.ofRows
private theorem box12112_23_gram528_run0_eq : (box12112_23_gram527_left.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b17286326532813251322130)) = box12112_23_gram528_run0 := by decide +kernel

private theorem box12112_23_gram528_run : box12112_23_gram527_left.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b17286326532813251322130) = box12112_23_gram528_run0 :=
  box12112_23_gram528_run0_eq

def box12112_23_gram528 : Tree 12 := .close 21 0xb372b36272b1b271b1a5a19472837183b563b2636582538291825182b372b17286326532813251322130
private theorem box12112_23_gram528_checked : box12112_23_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram528_run (by decide +kernel)

private def box12112_23_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram527_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263a9829382b372653271329271a2519286a1947283918371835382518293628632813251322130))).map Grid.toRows)
private def box12112_23_gram529_run0 : Option (Grid 12) := box12112_23_gram529_run0Rows.map Grid.ofRows
private theorem box12112_23_gram529_run0_eq : (box12112_23_gram527_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263a9829382b372653271329271a2519286a1947283918371835382518293628632813251322130)) = box12112_23_gram529_run0 := by decide +kernel

private theorem box12112_23_gram529_run : box12112_23_gram527_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263a9829382b372653271329271a2519286a1947283918371835382518293628632813251322130) = box12112_23_gram529_run0 :=
  box12112_23_gram529_run0_eq

def box12112_23_gram529 : Tree 12 := .close 25 0x21b7b1a5a1949183b563b263a9829382b372653271329271a2519286a1947283918371835382518293628632813251322130
private theorem box12112_23_gram529_checked : box12112_23_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram529_run (by decide +kernel)

def box12112_23_gram527 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372837263768386528152653251325382 2 3 (81977523011485) box12112_23_gram528 box12112_23_gram529
private theorem box12112_23_gram527_checked : box12112_23_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram523_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram527_run box12112_23_gram527_left_eq box12112_23_gram527_right_eq box12112_23_gram528_checked box12112_23_gram529_checked

def box12112_23_gram523 : Tree 12 := .split 5 0x86739362b16261326032 2 8 (-105745263104633) box12112_23_gram524 box12112_23_gram527
private theorem box12112_23_gram523_checked : box12112_23_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram522_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram523_run box12112_23_gram523_left_eq box12112_23_gram523_right_eq box12112_23_gram524_checked box12112_23_gram527_checked

private def box12112_23_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram522_right.bind (run row12112Orientation.signs 4 0xb162906286526032))).map Grid.toRows)
private def box12112_23_gram530_run0 : Option (Grid 12) := box12112_23_gram530_run0Rows.map Grid.ofRows
private theorem box12112_23_gram530_run0_eq : (box12112_23_gram522_right.bind (run row12112Orientation.signs 4 0xb162906286526032)) = box12112_23_gram530_run0 := by decide +kernel

private theorem box12112_23_gram530_run : box12112_23_gram522_right.bind (run row12112Orientation.signs 4 0xb162906286526032) = box12112_23_gram530_run0 :=
  box12112_23_gram530_run0_eq

private def box12112_23_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram530_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram530_left : Option (Grid 12) := box12112_23_gram530_leftRows.map Grid.ofRows
private theorem box12112_23_gram530_left_eq : splitChild? row12112Orientation.signs box12112_23_gram530_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram530_left := by decide +kernel

private def box12112_23_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram530_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram530_right : Option (Grid 12) := box12112_23_gram530_rightRows.map Grid.ofRows
private theorem box12112_23_gram530_right_eq : splitChild? row12112Orientation.signs box12112_23_gram530_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram530_right := by decide +kernel

private def box12112_23_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram530_left.bind (run row12112Orientation.signs 7 0x9071918393627063768386328132))).map Grid.toRows)
private def box12112_23_gram531_run0 : Option (Grid 12) := box12112_23_gram531_run0Rows.map Grid.ofRows
private theorem box12112_23_gram531_run0_eq : (box12112_23_gram530_left.bind (run row12112Orientation.signs 7 0x9071918393627063768386328132)) = box12112_23_gram531_run0 := by decide +kernel

private theorem box12112_23_gram531_run : box12112_23_gram530_left.bind (run row12112Orientation.signs 7 0x9071918393627063768386328132) = box12112_23_gram531_run0 :=
  box12112_23_gram531_run0_eq

private def box12112_23_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram531_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram531_left : Option (Grid 12) := box12112_23_gram531_leftRows.map Grid.ofRows
private theorem box12112_23_gram531_left_eq : splitChild? row12112Orientation.signs box12112_23_gram531_run0 0 0 2 3 (81977523011485) false = box12112_23_gram531_left := by decide +kernel

private def box12112_23_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram531_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram531_right : Option (Grid 12) := box12112_23_gram531_rightRows.map Grid.ofRows
private theorem box12112_23_gram531_right_eq : splitChild? row12112Orientation.signs box12112_23_gram531_run0 0 0 2 3 (81977523011485) true = box12112_23_gram531_right := by decide +kernel

private def box12112_23_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram531_left.bind (run row12112Orientation.signs 32 0x916464b3b463b4535482b37264814381428184618641869064804210b2638063b372849172839183b263726393629062813292719286b37676837183816386328690906286526532613260322130))).map Grid.toRows)
private def box12112_23_gram532_run0 : Option (Grid 12) := box12112_23_gram532_run0Rows.map Grid.ofRows
private theorem box12112_23_gram532_run0_eq : (box12112_23_gram531_left.bind (run row12112Orientation.signs 32 0x916464b3b463b4535482b37264814381428184618641869064804210b2638063b372849172839183b263726393629062813292719286b37676837183816386328690906286526532613260322130)) = box12112_23_gram532_run0 := by decide +kernel

private def box12112_23_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram532_run0.bind (run row12112Orientation.signs 7 0x916464b3b463b4535482b3726481))).map Grid.toRows)
private def box12112_23_gram532_run32 : Option (Grid 12) := box12112_23_gram532_run32Rows.map Grid.ofRows
private theorem box12112_23_gram532_run32_eq : (box12112_23_gram532_run0.bind (run row12112Orientation.signs 7 0x916464b3b463b4535482b3726481)) = box12112_23_gram532_run32 := by decide +kernel

private theorem box12112_23_gram532_run : box12112_23_gram531_left.bind (run row12112Orientation.signs 39 0x916464b3b463b4535482b37264814381428184618641869064804210b2638063b372849172839183b263726393629062813292719286b37676837183816386328690906286526532613260322130) = box12112_23_gram532_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x916464b3b463b4535482b37264814381428184618641869064804210b2638063b372849172839183b263726393629062813292719286b37676837183816386328690906286526532613260322130 box12112_23_gram532_run0_eq (box12112_23_gram532_run32_eq)

def box12112_23_gram532 : Tree 12 := .close 39 0x916464b3b463b4535482b37264814381428184618641869064804210b2638063b372849172839183b263726393629062813292719286b37676837183816386328690906286526532613260322130
private theorem box12112_23_gram532_checked : box12112_23_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram532_run (by decide +kernel)

private def box12112_23_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram531_right.bind (run row12112Orientation.signs 23 0x80969062863290718296928691837183816370639271869072857683728391839062863281326132603275212130))).map Grid.toRows)
private def box12112_23_gram533_run0 : Option (Grid 12) := box12112_23_gram533_run0Rows.map Grid.ofRows
private theorem box12112_23_gram533_run0_eq : (box12112_23_gram531_right.bind (run row12112Orientation.signs 23 0x80969062863290718296928691837183816370639271869072857683728391839062863281326132603275212130)) = box12112_23_gram533_run0 := by decide +kernel

private theorem box12112_23_gram533_run : box12112_23_gram531_right.bind (run row12112Orientation.signs 23 0x80969062863290718296928691837183816370639271869072857683728391839062863281326132603275212130) = box12112_23_gram533_run0 :=
  box12112_23_gram533_run0_eq

def box12112_23_gram533 : Tree 12 := .close 23 0x80969062863290718296928691837183816370639271869072857683728391839062863281326132603275212130
private theorem box12112_23_gram533_checked : box12112_23_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram533_run (by decide +kernel)

def box12112_23_gram531 : Tree 12 := .split 7 0x9071918393627063768386328132 2 3 (81977523011485) box12112_23_gram532 box12112_23_gram533
private theorem box12112_23_gram531_checked : box12112_23_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram531_run box12112_23_gram531_left_eq box12112_23_gram531_right_eq box12112_23_gram532_checked box12112_23_gram533_checked

private def box12112_23_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram530_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_23_gram534_run0 : Option (Grid 12) := box12112_23_gram534_run0Rows.map Grid.ofRows
private theorem box12112_23_gram534_run0_eq : (box12112_23_gram530_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3767683728372638632768386528152653251325382)) = box12112_23_gram534_run0 := by decide +kernel

private theorem box12112_23_gram534_run : box12112_23_gram530_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3767683728372638632768386528152653251325382) = box12112_23_gram534_run0 :=
  box12112_23_gram534_run0_eq

private def box12112_23_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram534_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram534_left : Option (Grid 12) := box12112_23_gram534_leftRows.map Grid.ofRows
private theorem box12112_23_gram534_left_eq : splitChild? row12112Orientation.signs box12112_23_gram534_run0 0 0 2 3 (81977523011485) false = box12112_23_gram534_left := by decide +kernel

private def box12112_23_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram534_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram534_right : Option (Grid 12) := box12112_23_gram534_rightRows.map Grid.ofRows
private theorem box12112_23_gram534_right_eq : splitChild? row12112Orientation.signs box12112_23_gram534_run0 0 0 2 3 (81977523011485) true = box12112_23_gram534_right := by decide +kernel

private def box12112_23_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram534_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563538291825182b372653281322130))).map Grid.toRows)
private def box12112_23_gram535_run0 : Option (Grid 12) := box12112_23_gram535_run0Rows.map Grid.ofRows
private theorem box12112_23_gram535_run0_eq : (box12112_23_gram534_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563538291825182b372653281322130)) = box12112_23_gram535_run0 := by decide +kernel

private theorem box12112_23_gram535_run : box12112_23_gram534_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563538291825182b372653281322130) = box12112_23_gram535_run0 :=
  box12112_23_gram535_run0_eq

def box12112_23_gram535 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563538291825182b372653281322130
private theorem box12112_23_gram535_checked : box12112_23_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram534_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram535_run (by decide +kernel)

private def box12112_23_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram534_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183b563a982b372b1729362653271329271a251b3219286b1a5a19472839183b563b263658253825182b372936286326532b132813251322130))).map Grid.toRows)
private def box12112_23_gram536_run0 : Option (Grid 12) := box12112_23_gram536_run0Rows.map Grid.ofRows
private theorem box12112_23_gram536_run0_eq : (box12112_23_gram534_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183b563a982b372b1729362653271329271a251b3219286b1a5a19472839183b563b263658253825182b372936286326532b132813251322130)) = box12112_23_gram536_run0 := by decide +kernel

private theorem box12112_23_gram536_run : box12112_23_gram534_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183b563a982b372b1729362653271329271a251b3219286b1a5a19472839183b563b263658253825182b372936286326532b132813251322130) = box12112_23_gram536_run0 :=
  box12112_23_gram536_run0_eq

def box12112_23_gram536 : Tree 12 := .close 31 0xb1a5a1949183b563a982b372b1729362653271329271a251b3219286b1a5a19472839183b563b263658253825182b372936286326532b132813251322130
private theorem box12112_23_gram536_checked : box12112_23_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram536_run (by decide +kernel)

def box12112_23_gram534 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3767683728372638632768386528152653251325382 2 3 (81977523011485) box12112_23_gram535 box12112_23_gram536
private theorem box12112_23_gram534_checked : box12112_23_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram534_run box12112_23_gram534_left_eq box12112_23_gram534_right_eq box12112_23_gram535_checked box12112_23_gram536_checked

def box12112_23_gram530 : Tree 12 := .split 4 0xb162906286526032 2 8 (-105745263104633) box12112_23_gram531 box12112_23_gram534
private theorem box12112_23_gram530_checked : box12112_23_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram522_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram530_run box12112_23_gram530_left_eq box12112_23_gram530_right_eq box12112_23_gram531_checked box12112_23_gram534_checked

def box12112_23_gram522 : Tree 12 := .split 5 0x92717283513272302130 3 6 (7006116209494) box12112_23_gram523 box12112_23_gram530
private theorem box12112_23_gram522_checked : box12112_23_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram522_run box12112_23_gram522_left_eq box12112_23_gram522_right_eq box12112_23_gram523_checked box12112_23_gram530_checked

def box12112_23_gram510 : Tree 12 := .split 1 0x5120 2 3 (73986708795910) box12112_23_gram511 box12112_23_gram522
private theorem box12112_23_gram510_checked : box12112_23_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram510_run box12112_23_gram510_left_eq box12112_23_gram510_right_eq box12112_23_gram511_checked box12112_23_gram522_checked

private def box12112_23_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram509_right.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_23_gram537_run0 : Option (Grid 12) := box12112_23_gram537_run0Rows.map Grid.ofRows
private theorem box12112_23_gram537_run0_eq : (box12112_23_gram509_right.bind (run row12112Orientation.signs 1 0x5120)) = box12112_23_gram537_run0 := by decide +kernel

private theorem box12112_23_gram537_run : box12112_23_gram509_right.bind (run row12112Orientation.signs 1 0x5120) = box12112_23_gram537_run0 :=
  box12112_23_gram537_run0_eq

private def box12112_23_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram537_run0 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram537_left : Option (Grid 12) := box12112_23_gram537_leftRows.map Grid.ofRows
private theorem box12112_23_gram537_left_eq : splitChild? row12112Orientation.signs box12112_23_gram537_run0 0 0 2 3 (73986708795910) false = box12112_23_gram537_left := by decide +kernel

private def box12112_23_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram537_run0 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram537_right : Option (Grid 12) := box12112_23_gram537_rightRows.map Grid.ofRows
private theorem box12112_23_gram537_right_eq : splitChild? row12112Orientation.signs box12112_23_gram537_run0 0 0 2 3 (73986708795910) true = box12112_23_gram537_right := by decide +kernel

private def box12112_23_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram537_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130))).map Grid.toRows)
private def box12112_23_gram538_run0 : Option (Grid 12) := box12112_23_gram538_run0Rows.map Grid.ofRows
private theorem box12112_23_gram538_run0_eq : (box12112_23_gram537_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130)) = box12112_23_gram538_run0 := by decide +kernel

private theorem box12112_23_gram538_run : box12112_23_gram537_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130) = box12112_23_gram538_run0 :=
  box12112_23_gram538_run0_eq

def box12112_23_gram538 : Tree 12 := .close 15 0x432143984285936284618632927142107283726386526532813261322130
private theorem box12112_23_gram538_checked : box12112_23_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram538_run (by decide +kernel)

private def box12112_23_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram537_right.bind (run row12112Orientation.signs 12 0x86328673b263b372763242107283b2637263b16251322130))).map Grid.toRows)
private def box12112_23_gram539_run0 : Option (Grid 12) := box12112_23_gram539_run0Rows.map Grid.ofRows
private theorem box12112_23_gram539_run0_eq : (box12112_23_gram537_right.bind (run row12112Orientation.signs 12 0x86328673b263b372763242107283b2637263b16251322130)) = box12112_23_gram539_run0 := by decide +kernel

private theorem box12112_23_gram539_run : box12112_23_gram537_right.bind (run row12112Orientation.signs 12 0x86328673b263b372763242107283b2637263b16251322130) = box12112_23_gram539_run0 :=
  box12112_23_gram539_run0_eq

private def box12112_23_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram539_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram539_left : Option (Grid 12) := box12112_23_gram539_leftRows.map Grid.ofRows
private theorem box12112_23_gram539_left_eq : splitChild? row12112Orientation.signs box12112_23_gram539_run0 0 0 3 6 (7006116209494) false = box12112_23_gram539_left := by decide +kernel

private def box12112_23_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram539_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram539_right : Option (Grid 12) := box12112_23_gram539_rightRows.map Grid.ofRows
private theorem box12112_23_gram539_right_eq : splitChild? row12112Orientation.signs box12112_23_gram539_run0 0 0 3 6 (7006116209494) true = box12112_23_gram539_right := by decide +kernel

private def box12112_23_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram539_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_23_gram540_run0 : Option (Grid 12) := box12112_23_gram540_run0Rows.map Grid.ofRows
private theorem box12112_23_gram540_run0_eq : (box12112_23_gram539_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_23_gram540_run0 := by decide +kernel

private theorem box12112_23_gram540_run : box12112_23_gram539_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_23_gram540_run0 :=
  box12112_23_gram540_run0_eq

private def box12112_23_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram540_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram540_left : Option (Grid 12) := box12112_23_gram540_leftRows.map Grid.ofRows
private theorem box12112_23_gram540_left_eq : splitChild? row12112Orientation.signs box12112_23_gram540_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram540_left := by decide +kernel

private def box12112_23_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram540_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram540_right : Option (Grid 12) := box12112_23_gram540_rightRows.map Grid.ofRows
private theorem box12112_23_gram540_right_eq : splitChild? row12112Orientation.signs box12112_23_gram540_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram540_right := by decide +kernel

private def box12112_23_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram540_left.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b863b263b372b263b37272836582538251828132))).map Grid.toRows)
private def box12112_23_gram541_run0 : Option (Grid 12) := box12112_23_gram541_run0Rows.map Grid.ofRows
private theorem box12112_23_gram541_run0_eq : (box12112_23_gram540_left.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b863b263b372b263b37272836582538251828132)) = box12112_23_gram541_run0 := by decide +kernel

private theorem box12112_23_gram541_run : box12112_23_gram540_left.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b863b263b372b263b37272836582538251828132) = box12112_23_gram541_run0 :=
  box12112_23_gram541_run0_eq

private def box12112_23_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram541_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram541_left : Option (Grid 12) := box12112_23_gram541_leftRows.map Grid.ofRows
private theorem box12112_23_gram541_left_eq : splitChild? row12112Orientation.signs box12112_23_gram541_run0 0 0 2 3 (81977523011485) false = box12112_23_gram541_left := by decide +kernel

private def box12112_23_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram541_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram541_right : Option (Grid 12) := box12112_23_gram541_rightRows.map Grid.ofRows
private theorem box12112_23_gram541_right_eq : splitChild? row12112Orientation.signs box12112_23_gram541_run0 0 0 2 3 (81977523011485) true = box12112_23_gram541_right := by decide +kernel

private def box12112_23_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram541_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5635382918251826532b132813251322130))).map Grid.toRows)
private def box12112_23_gram542_run0 : Option (Grid 12) := box12112_23_gram542_run0Rows.map Grid.ofRows
private theorem box12112_23_gram542_run0_eq : (box12112_23_gram541_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5635382918251826532b132813251322130)) = box12112_23_gram542_run0 := by decide +kernel

private theorem box12112_23_gram542_run : box12112_23_gram541_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5635382918251826532b132813251322130) = box12112_23_gram542_run0 :=
  box12112_23_gram542_run0_eq

def box12112_23_gram542 : Tree 12 := .close 14 0x21b7b1a5a19472837183b5635382918251826532b132813251322130
private theorem box12112_23_gram542_checked : box12112_23_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram541_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram542_run (by decide +kernel)

private def box12112_23_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram541_right.bind (run row12112Orientation.signs 26 0x86546483845354b143818461546151bab1a5a194b5636582538291825182b372b172a15286326532b13281327132613251322130))).map Grid.toRows)
private def box12112_23_gram543_run0 : Option (Grid 12) := box12112_23_gram543_run0Rows.map Grid.ofRows
private theorem box12112_23_gram543_run0_eq : (box12112_23_gram541_right.bind (run row12112Orientation.signs 26 0x86546483845354b143818461546151bab1a5a194b5636582538291825182b372b172a15286326532b13281327132613251322130)) = box12112_23_gram543_run0 := by decide +kernel

private theorem box12112_23_gram543_run : box12112_23_gram541_right.bind (run row12112Orientation.signs 26 0x86546483845354b143818461546151bab1a5a194b5636582538291825182b372b172a15286326532b13281327132613251322130) = box12112_23_gram543_run0 :=
  box12112_23_gram543_run0_eq

def box12112_23_gram543 : Tree 12 := .close 26 0x86546483845354b143818461546151bab1a5a194b5636582538291825182b372b172a15286326532b13281327132613251322130
private theorem box12112_23_gram543_checked : box12112_23_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram541_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram543_run (by decide +kernel)

def box12112_23_gram541 : Tree 12 := .split 18 0xa285a8b5b873b563b263b372b263b372b863b263b372b263b37272836582538251828132 2 3 (81977523011485) box12112_23_gram542 box12112_23_gram543
private theorem box12112_23_gram541_checked : box12112_23_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram541_run box12112_23_gram541_left_eq box12112_23_gram541_right_eq box12112_23_gram542_checked box12112_23_gram543_checked

private def box12112_23_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram540_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_23_gram544_run0 : Option (Grid 12) := box12112_23_gram544_run0Rows.map Grid.ofRows
private theorem box12112_23_gram544_run0_eq : (box12112_23_gram540_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_23_gram544_run0 := by decide +kernel

private theorem box12112_23_gram544_run : box12112_23_gram540_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_23_gram544_run0 :=
  box12112_23_gram544_run0_eq

def box12112_23_gram544 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_23_gram544_checked : box12112_23_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram544_run (by decide +kernel)

def box12112_23_gram540 : Tree 12 := .split 2 0x65326132 2 8 (-82972851789727) box12112_23_gram541 box12112_23_gram544
private theorem box12112_23_gram540_checked : box12112_23_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram540_run box12112_23_gram540_left_eq box12112_23_gram540_right_eq box12112_23_gram541_checked box12112_23_gram544_checked

private def box12112_23_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram539_right.bind (run row12112Orientation.signs 2 0xb3728632))).map Grid.toRows)
private def box12112_23_gram545_run0 : Option (Grid 12) := box12112_23_gram545_run0Rows.map Grid.ofRows
private theorem box12112_23_gram545_run0_eq : (box12112_23_gram539_right.bind (run row12112Orientation.signs 2 0xb3728632)) = box12112_23_gram545_run0 := by decide +kernel

private theorem box12112_23_gram545_run : box12112_23_gram539_right.bind (run row12112Orientation.signs 2 0xb3728632) = box12112_23_gram545_run0 :=
  box12112_23_gram545_run0_eq

private def box12112_23_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram545_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram545_left : Option (Grid 12) := box12112_23_gram545_leftRows.map Grid.ofRows
private theorem box12112_23_gram545_left_eq : splitChild? row12112Orientation.signs box12112_23_gram545_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram545_left := by decide +kernel

private def box12112_23_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram545_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram545_right : Option (Grid 12) := box12112_23_gram545_rightRows.map Grid.ofRows
private theorem box12112_23_gram545_right_eq : splitChild? row12112Orientation.signs box12112_23_gram545_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram545_right := by decide +kernel

private def box12112_23_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram545_left.bind (run row12112Orientation.signs 17 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b8636582))).map Grid.toRows)
private def box12112_23_gram546_run0 : Option (Grid 12) := box12112_23_gram546_run0Rows.map Grid.ofRows
private theorem box12112_23_gram546_run0_eq : (box12112_23_gram545_left.bind (run row12112Orientation.signs 17 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b8636582)) = box12112_23_gram546_run0 := by decide +kernel

private theorem box12112_23_gram546_run : box12112_23_gram545_left.bind (run row12112Orientation.signs 17 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b8636582) = box12112_23_gram546_run0 :=
  box12112_23_gram546_run0_eq

private def box12112_23_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram546_run0 0 0 2 3 (81977523011485) false).map Grid.toRows)
private def box12112_23_gram546_left : Option (Grid 12) := box12112_23_gram546_leftRows.map Grid.ofRows
private theorem box12112_23_gram546_left_eq : splitChild? row12112Orientation.signs box12112_23_gram546_run0 0 0 2 3 (81977523011485) false = box12112_23_gram546_left := by decide +kernel

private def box12112_23_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram546_run0 0 0 2 3 (81977523011485) true).map Grid.toRows)
private def box12112_23_gram546_right : Option (Grid 12) := box12112_23_gram546_rightRows.map Grid.ofRows
private theorem box12112_23_gram546_right_eq : splitChild? row12112Orientation.signs box12112_23_gram546_run0 0 0 2 3 (81977523011485) true = box12112_23_gram546_right := by decide +kernel

private def box12112_23_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram546_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130))).map Grid.toRows)
private def box12112_23_gram547_run0 : Option (Grid 12) := box12112_23_gram547_run0Rows.map Grid.ofRows
private theorem box12112_23_gram547_run0_eq : (box12112_23_gram546_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130)) = box12112_23_gram547_run0 := by decide +kernel

private theorem box12112_23_gram547_run : box12112_23_gram546_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130) = box12112_23_gram547_run0 :=
  box12112_23_gram547_run0_eq

def box12112_23_gram547 : Tree 12 := .close 13 0x21b7b1a5a19472837183b5636582538291825182863281322130
private theorem box12112_23_gram547_checked : box12112_23_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram546_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram547_run (by decide +kernel)

private def box12112_23_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram546_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130))).map Grid.toRows)
private def box12112_23_gram548_run0 : Option (Grid 12) := box12112_23_gram548_run0Rows.map Grid.ofRows
private theorem box12112_23_gram548_run0_eq : (box12112_23_gram546_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130)) = box12112_23_gram548_run0 := by decide +kernel

private theorem box12112_23_gram548_run : box12112_23_gram546_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130) = box12112_23_gram548_run0 :=
  box12112_23_gram548_run0_eq

def box12112_23_gram548 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130
private theorem box12112_23_gram548_checked : box12112_23_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram546_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram548_run (by decide +kernel)

def box12112_23_gram546 : Tree 12 := .split 17 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b8636582 2 3 (81977523011485) box12112_23_gram547 box12112_23_gram548
private theorem box12112_23_gram546_checked : box12112_23_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram546_run box12112_23_gram546_left_eq box12112_23_gram546_right_eq box12112_23_gram547_checked box12112_23_gram548_checked

private def box12112_23_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram545_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132))).map Grid.toRows)
private def box12112_23_gram549_run0 : Option (Grid 12) := box12112_23_gram549_run0Rows.map Grid.ofRows
private theorem box12112_23_gram549_run0_eq : (box12112_23_gram545_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132)) = box12112_23_gram549_run0 := by decide +kernel

private theorem box12112_23_gram549_run : box12112_23_gram545_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132) = box12112_23_gram549_run0 :=
  box12112_23_gram549_run0_eq

def box12112_23_gram549 : Tree 12 := .close 12 0x814242814251842154969586428584656582518286328132
private theorem box12112_23_gram549_checked : box12112_23_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram549_run (by decide +kernel)

def box12112_23_gram545 : Tree 12 := .split 2 0xb3728632 2 8 (-82972851789727) box12112_23_gram546 box12112_23_gram549
private theorem box12112_23_gram545_checked : box12112_23_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram539_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram545_run box12112_23_gram545_left_eq box12112_23_gram545_right_eq box12112_23_gram546_checked box12112_23_gram549_checked

def box12112_23_gram539 : Tree 12 := .split 12 0x86328673b263b372763242107283b2637263b16251322130 3 6 (7006116209494) box12112_23_gram540 box12112_23_gram545
private theorem box12112_23_gram539_checked : box12112_23_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram539_run box12112_23_gram539_left_eq box12112_23_gram539_right_eq box12112_23_gram540_checked box12112_23_gram545_checked

def box12112_23_gram537 : Tree 12 := .split 1 0x5120 2 3 (73986708795910) box12112_23_gram538 box12112_23_gram539
private theorem box12112_23_gram537_checked : box12112_23_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram509_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram537_run box12112_23_gram537_left_eq box12112_23_gram537_right_eq box12112_23_gram538_checked box12112_23_gram539_checked

def box12112_23_gram509 : Tree 12 := .split 2 0x50636532 2 8 (-94359057447180) box12112_23_gram510 box12112_23_gram537
theorem box12112_23_gram509_checked : box12112_23_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram465_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram509_run box12112_23_gram509_left_eq box12112_23_gram509_right_eq box12112_23_gram510_checked box12112_23_gram537_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
