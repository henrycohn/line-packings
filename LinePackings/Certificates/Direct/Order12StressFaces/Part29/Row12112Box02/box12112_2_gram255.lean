module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram254_left.bind (run row12112Orientation.signs 2 0x86527280))).map Grid.toRows)
private def box12112_2_gram255_run0 : Option (Grid 12) := box12112_2_gram255_run0Rows.map Grid.ofRows
private theorem box12112_2_gram255_run0_eq : (box12112_2_gram254_left.bind (run row12112Orientation.signs 2 0x86527280)) = box12112_2_gram255_run0 := by decide +kernel

private theorem box12112_2_gram255_run : box12112_2_gram254_left.bind (run row12112Orientation.signs 2 0x86527280) = box12112_2_gram255_run0 :=
  box12112_2_gram255_run0_eq

private def box12112_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram255_run0 0 0 2 3 (46007444856263) false).map Grid.toRows)
private def box12112_2_gram255_left : Option (Grid 12) := box12112_2_gram255_leftRows.map Grid.ofRows
private theorem box12112_2_gram255_left_eq : splitChild? row12112Orientation.signs box12112_2_gram255_run0 0 0 2 3 (46007444856263) false = box12112_2_gram255_left := by decide +kernel

private def box12112_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram255_run0 0 0 2 3 (46007444856263) true).map Grid.toRows)
private def box12112_2_gram255_right : Option (Grid 12) := box12112_2_gram255_rightRows.map Grid.ofRows
private theorem box12112_2_gram255_right_eq : splitChild? row12112Orientation.signs box12112_2_gram255_run0 0 0 2 3 (46007444856263) true = box12112_2_gram255_right := by decide +kernel

private def box12112_2_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram255_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_2_gram256_run0 : Option (Grid 12) := box12112_2_gram256_run0Rows.map Grid.ofRows
private theorem box12112_2_gram256_run0_eq : (box12112_2_gram255_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_2_gram256_run0 := by decide +kernel

private theorem box12112_2_gram256_run : box12112_2_gram255_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_2_gram256_run0 :=
  box12112_2_gram256_run0_eq

private def box12112_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram256_run0 0 0 3 6 (34518578818362) false).map Grid.toRows)
private def box12112_2_gram256_left : Option (Grid 12) := box12112_2_gram256_leftRows.map Grid.ofRows
private theorem box12112_2_gram256_left_eq : splitChild? row12112Orientation.signs box12112_2_gram256_run0 0 0 3 6 (34518578818362) false = box12112_2_gram256_left := by decide +kernel

private def box12112_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram256_run0 0 0 3 6 (34518578818362) true).map Grid.toRows)
private def box12112_2_gram256_right : Option (Grid 12) := box12112_2_gram256_rightRows.map Grid.ofRows
private theorem box12112_2_gram256_right_eq : splitChild? row12112Orientation.signs box12112_2_gram256_run0 0 0 3 6 (34518578818362) true = box12112_2_gram256_right := by decide +kernel

private def box12112_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram256_left.bind (run row12112Orientation.signs 7 0xb263516386535162653261326032))).map Grid.toRows)
private def box12112_2_gram257_run0 : Option (Grid 12) := box12112_2_gram257_run0Rows.map Grid.ofRows
private theorem box12112_2_gram257_run0_eq : (box12112_2_gram256_left.bind (run row12112Orientation.signs 7 0xb263516386535162653261326032)) = box12112_2_gram257_run0 := by decide +kernel

private theorem box12112_2_gram257_run : box12112_2_gram256_left.bind (run row12112Orientation.signs 7 0xb263516386535162653261326032) = box12112_2_gram257_run0 :=
  box12112_2_gram257_run0_eq

private def box12112_2_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram257_run0 0 0 2 8 (-180634374152753) false).map Grid.toRows)
private def box12112_2_gram257_left : Option (Grid 12) := box12112_2_gram257_leftRows.map Grid.ofRows
private theorem box12112_2_gram257_left_eq : splitChild? row12112Orientation.signs box12112_2_gram257_run0 0 0 2 8 (-180634374152753) false = box12112_2_gram257_left := by decide +kernel

private def box12112_2_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram257_run0 0 0 2 8 (-180634374152753) true).map Grid.toRows)
private def box12112_2_gram257_right : Option (Grid 12) := box12112_2_gram257_rightRows.map Grid.ofRows
private theorem box12112_2_gram257_right_eq : splitChild? row12112Orientation.signs box12112_2_gram257_run0 0 0 2 8 (-180634374152753) true = box12112_2_gram257_right := by decide +kernel

private def box12112_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram257_left.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b37293628062753281327132613251327032213095865386728593659265b1657283b5637563b26351638653538286326532613260323280b38795867683b08250828062b8328632))).map Grid.toRows)
private def box12112_2_gram258_run0 : Option (Grid 12) := box12112_2_gram258_run0Rows.map Grid.ofRows
private theorem box12112_2_gram258_run0_eq : (box12112_2_gram257_left.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b37293628062753281327132613251327032213095865386728593659265b1657283b5637563b26351638653538286326532613260323280b38795867683b08250828062b8328632)) = box12112_2_gram258_run0 := by decide +kernel

private def box12112_2_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram258_run0.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b372936280627532))).map Grid.toRows)
private def box12112_2_gram258_run32 : Option (Grid 12) := box12112_2_gram258_run32Rows.map Grid.ofRows
private theorem box12112_2_gram258_run32_eq : (box12112_2_gram258_run0.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b372936280627532)) = box12112_2_gram258_run32 := by decide +kernel

private def box12112_2_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram258_run32.bind (run row12112Orientation.signs 15 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5))).map Grid.toRows)
private def box12112_2_gram258_run64 : Option (Grid 12) := box12112_2_gram258_run64Rows.map Grid.ofRows
private theorem box12112_2_gram258_run64_eq : (box12112_2_gram258_run32.bind (run row12112Orientation.signs 15 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5)) = box12112_2_gram258_run64 := by decide +kernel

private theorem box12112_2_gram258_run : box12112_2_gram257_left.bind (run row12112Orientation.signs 79 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b37293628062753281327132613251327032213095865386728593659265b1657283b5637563b26351638653538286326532613260323280b38795867683b08250828062b8328632) = box12112_2_gram258_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b37293628062753281327132613251327032213095865386728593659265b1657283b5637563b26351638653538286326532613260323280b38795867683b08250828062b8328632 box12112_2_gram258_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b372936280627532 box12112_2_gram258_run32_eq (box12112_2_gram258_run64_eq))

def box12112_2_gram258 : Tree 12 := .close 79 0xba63a653b372a352a632a2b1a321a150a31051baa0b8a3b7a0b7a7b5b1a5a2857085a875a1949183b873b563b263b063b372b172a17271327032a051a72175803280a2857285a8759365a1949183b26351635063a7b2b37293628062753281327132613251327032213095865386728593659265b1657283b5637563b26351638653538286326532613260323280b38795867683b08250828062b8328632
private theorem box12112_2_gram258_checked : box12112_2_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram258_run (by decide +kernel)

private def box12112_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram257_right.bind (run row12112Orientation.signs 5 0x72857563768350828632))).map Grid.toRows)
private def box12112_2_gram259_run0 : Option (Grid 12) := box12112_2_gram259_run0Rows.map Grid.ofRows
private theorem box12112_2_gram259_run0_eq : (box12112_2_gram257_right.bind (run row12112Orientation.signs 5 0x72857563768350828632)) = box12112_2_gram259_run0 := by decide +kernel

private theorem box12112_2_gram259_run : box12112_2_gram257_right.bind (run row12112Orientation.signs 5 0x72857563768350828632) = box12112_2_gram259_run0 :=
  box12112_2_gram259_run0_eq

private def box12112_2_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram259_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram259_left : Option (Grid 12) := box12112_2_gram259_leftRows.map Grid.ofRows
private theorem box12112_2_gram259_left_eq : splitChild? row12112Orientation.signs box12112_2_gram259_run0 0 0 2 3 (30344089542951) false = box12112_2_gram259_left := by decide +kernel

private def box12112_2_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram259_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram259_right : Option (Grid 12) := box12112_2_gram259_rightRows.map Grid.ofRows
private theorem box12112_2_gram259_right_eq : splitChild? row12112Orientation.signs box12112_2_gram259_run0 0 0 2 3 (30344089542951) true = box12112_2_gram259_right := by decide +kernel

private def box12112_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram259_left.bind (run row12112Orientation.signs 32 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b3724251403154bab563b26343b2b372425154bab563b263b3727285b263b37275327285b263b3727532728575324210728572837563b26351636532613251322130))).map Grid.toRows)
private def box12112_2_gram260_run0 : Option (Grid 12) := box12112_2_gram260_run0Rows.map Grid.ofRows
private theorem box12112_2_gram260_run0_eq : (box12112_2_gram259_left.bind (run row12112Orientation.signs 32 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b3724251403154bab563b26343b2b372425154bab563b263b3727285b263b37275327285b263b3727532728575324210728572837563b26351636532613251322130)) = box12112_2_gram260_run0 := by decide +kernel

private def box12112_2_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram260_run0.bind (run row12112Orientation.signs 21 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b372))).map Grid.toRows)
private def box12112_2_gram260_run32 : Option (Grid 12) := box12112_2_gram260_run32Rows.map Grid.ofRows
private theorem box12112_2_gram260_run32_eq : (box12112_2_gram260_run0.bind (run row12112Orientation.signs 21 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b372)) = box12112_2_gram260_run32 := by decide +kernel

private theorem box12112_2_gram260_run : box12112_2_gram259_left.bind (run row12112Orientation.signs 53 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b3724251403154bab563b26343b2b372425154bab563b263b3727285b263b37275327285b263b3727532728575324210728572837563b26351636532613251322130) = box12112_2_gram260_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b3724251403154bab563b26343b2b372425154bab563b263b3727285b263b37275327285b263b3727532728575324210728572837563b26351636532613251322130 box12112_2_gram260_run0_eq (box12112_2_gram260_run32_eq)

def box12112_2_gram260 : Tree 12 := .close 53 0xb231b1a4a154b45343b2431054bab43242514031431054ba43b2b372b43240314310b563b26343b2b3724251403154bab563b26343b2b372425154bab563b263b3727285b263b37275327285b263b3727532728575324210728572837563b26351636532613251322130
private theorem box12112_2_gram260_checked : box12112_2_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram260_run (by decide +kernel)

private def box12112_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram259_right.bind (run row12112Orientation.signs 32 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b16276326532813261325132603292712130))).map Grid.toRows)
private def box12112_2_gram261_run0 : Option (Grid 12) := box12112_2_gram261_run0Rows.map Grid.ofRows
private theorem box12112_2_gram261_run0_eq : (box12112_2_gram259_right.bind (run row12112Orientation.signs 32 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b16276326532813261325132603292712130)) = box12112_2_gram261_run0 := by decide +kernel

private def box12112_2_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram261_run0.bind (run row12112Orientation.signs 22 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321))).map Grid.toRows)
private def box12112_2_gram261_run32 : Option (Grid 12) := box12112_2_gram261_run32Rows.map Grid.ofRows
private theorem box12112_2_gram261_run32_eq : (box12112_2_gram261_run0.bind (run row12112Orientation.signs 22 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321)) = box12112_2_gram261_run32 := by decide +kernel

private theorem box12112_2_gram261_run : box12112_2_gram259_right.bind (run row12112Orientation.signs 54 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b16276326532813261325132603292712130) = box12112_2_gram261_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b16276326532813261325132603292712130 box12112_2_gram261_run0_eq (box12112_2_gram261_run32_eq)

def box12112_2_gram261 : Tree 12 := .close 54 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a1727132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b16276326532813261325132603292712130
private theorem box12112_2_gram261_checked : box12112_2_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram259_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram261_run (by decide +kernel)

def box12112_2_gram259 : Tree 12 := .split 5 0x72857563768350828632 2 3 (30344089542951) box12112_2_gram260 box12112_2_gram261
private theorem box12112_2_gram259_checked : box12112_2_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram257_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram259_run box12112_2_gram259_left_eq box12112_2_gram259_right_eq box12112_2_gram260_checked box12112_2_gram261_checked

def box12112_2_gram257 : Tree 12 := .split 7 0xb263516386535162653261326032 2 8 (-180634374152753) box12112_2_gram258 box12112_2_gram259
private theorem box12112_2_gram257_checked : box12112_2_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram257_run box12112_2_gram257_left_eq box12112_2_gram257_right_eq box12112_2_gram258_checked box12112_2_gram259_checked

private def box12112_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram256_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_2_gram262_run0 : Option (Grid 12) := box12112_2_gram262_run0Rows.map Grid.ofRows
private theorem box12112_2_gram262_run0_eq : (box12112_2_gram256_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_2_gram262_run0 := by decide +kernel

private theorem box12112_2_gram262_run : box12112_2_gram256_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_2_gram262_run0 :=
  box12112_2_gram262_run0_eq

private def box12112_2_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram262_run0 0 0 2 8 (-180634374152753) false).map Grid.toRows)
private def box12112_2_gram262_left : Option (Grid 12) := box12112_2_gram262_leftRows.map Grid.ofRows
private theorem box12112_2_gram262_left_eq : splitChild? row12112Orientation.signs box12112_2_gram262_run0 0 0 2 8 (-180634374152753) false = box12112_2_gram262_left := by decide +kernel

private def box12112_2_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram262_run0 0 0 2 8 (-180634374152753) true).map Grid.toRows)
private def box12112_2_gram262_right : Option (Grid 12) := box12112_2_gram262_rightRows.map Grid.ofRows
private theorem box12112_2_gram262_right_eq : splitChild? row12112Orientation.signs box12112_2_gram262_run0 0 0 2 8 (-180634374152753) true = box12112_2_gram262_right := by decide +kernel

private def box12112_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram262_left.bind (run row12112Orientation.signs 32 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372b263b3727285b1657283b563b2635163b372863275326532603232805386728572837563b263865380628632653260323280b387538676835082b83286328032))).map Grid.toRows)
private def box12112_2_gram263_run0 : Option (Grid 12) := box12112_2_gram263_run0Rows.map Grid.ofRows
private theorem box12112_2_gram263_run0_eq : (box12112_2_gram262_left.bind (run row12112Orientation.signs 32 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372b263b3727285b1657283b563b2635163b372863275326532603232805386728572837563b263865380628632653260323280b387538676835082b83286328032)) = box12112_2_gram263_run0 := by decide +kernel

private def box12112_2_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram263_run0.bind (run row12112Orientation.signs 32 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372))).map Grid.toRows)
private def box12112_2_gram263_run32 : Option (Grid 12) := box12112_2_gram263_run32Rows.map Grid.ofRows
private theorem box12112_2_gram263_run32_eq : (box12112_2_gram263_run0.bind (run row12112Orientation.signs 32 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372)) = box12112_2_gram263_run32 := by decide +kernel

private def box12112_2_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram263_run32.bind (run row12112Orientation.signs 26 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b8326532713232802130))).map Grid.toRows)
private def box12112_2_gram263_run64 : Option (Grid 12) := box12112_2_gram263_run64Rows.map Grid.ofRows
private theorem box12112_2_gram263_run64_eq : (box12112_2_gram263_run32.bind (run row12112Orientation.signs 26 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b8326532713232802130)) = box12112_2_gram263_run64 := by decide +kernel

private theorem box12112_2_gram263_run : box12112_2_gram262_left.bind (run row12112Orientation.signs 90 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372b263b3727285b1657283b563b2635163b372863275326532603232805386728572837563b263865380628632653260323280b387538676835082b83286328032) = box12112_2_gram263_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372b263b3727285b1657283b563b2635163b372863275326532603232805386728572837563b263865380628632653260323280b387538676835082b83286328032 box12112_2_gram263_run0_eq (run_from_eq row12112Orientation.signs 32 26 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372 box12112_2_gram263_run32_eq (box12112_2_gram263_run64_eq))

private def box12112_2_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram263_run64 0 0 3 6 (46648825831258) false).map Grid.toRows)
private def box12112_2_gram263_left : Option (Grid 12) := box12112_2_gram263_leftRows.map Grid.ofRows
private theorem box12112_2_gram263_left_eq : splitChild? row12112Orientation.signs box12112_2_gram263_run64 0 0 3 6 (46648825831258) false = box12112_2_gram263_left := by decide +kernel

private def box12112_2_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram263_run64 0 0 3 6 (46648825831258) true).map Grid.toRows)
private def box12112_2_gram263_right : Option (Grid 12) := box12112_2_gram263_rightRows.map Grid.ofRows
private theorem box12112_2_gram263_right_eq : splitChild? row12112Orientation.signs box12112_2_gram263_run64 0 0 3 6 (46648825831258) true = box12112_2_gram263_right := by decide +kernel

private def box12112_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram263_left.bind (run row12112Orientation.signs 28 0x51baa1b5b1a5a1949183b5635163b37293626532b13281326132328061302130329853869286728593657563b26386538062863265326032))).map Grid.toRows)
private def box12112_2_gram264_run0 : Option (Grid 12) := box12112_2_gram264_run0Rows.map Grid.ofRows
private theorem box12112_2_gram264_run0_eq : (box12112_2_gram263_left.bind (run row12112Orientation.signs 28 0x51baa1b5b1a5a1949183b5635163b37293626532b13281326132328061302130329853869286728593657563b26386538062863265326032)) = box12112_2_gram264_run0 := by decide +kernel

private theorem box12112_2_gram264_run : box12112_2_gram263_left.bind (run row12112Orientation.signs 28 0x51baa1b5b1a5a1949183b5635163b37293626532b13281326132328061302130329853869286728593657563b26386538062863265326032) = box12112_2_gram264_run0 :=
  box12112_2_gram264_run0_eq

def box12112_2_gram264 : Tree 12 := .close 28 0x51baa1b5b1a5a1949183b5635163b37293626532b13281326132328061302130329853869286728593657563b26386538062863265326032
private theorem box12112_2_gram264_checked : box12112_2_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram263_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram264_run (by decide +kernel)

private def box12112_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram263_right.bind (run row12112Orientation.signs 30 0x51bab1a5b5635163b372b132a132613232805130a3865386a2857285a8757563b26350638653a253a7b276b2a3b2b372b362806286326532a7212130))).map Grid.toRows)
private def box12112_2_gram265_run0 : Option (Grid 12) := box12112_2_gram265_run0Rows.map Grid.ofRows
private theorem box12112_2_gram265_run0_eq : (box12112_2_gram263_right.bind (run row12112Orientation.signs 30 0x51bab1a5b5635163b372b132a132613232805130a3865386a2857285a8757563b26350638653a253a7b276b2a3b2b372b362806286326532a7212130)) = box12112_2_gram265_run0 := by decide +kernel

private theorem box12112_2_gram265_run : box12112_2_gram263_right.bind (run row12112Orientation.signs 30 0x51bab1a5b5635163b372b132a132613232805130a3865386a2857285a8757563b26350638653a253a7b276b2a3b2b372b362806286326532a7212130) = box12112_2_gram265_run0 :=
  box12112_2_gram265_run0_eq

def box12112_2_gram265 : Tree 12 := .close 30 0x51bab1a5b5635163b372b132a132613232805130a3865386a2857285a8757563b26350638653a253a7b276b2a3b2b372b362806286326532a7212130
private theorem box12112_2_gram265_checked : box12112_2_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram265_run (by decide +kernel)

def box12112_2_gram263 : Tree 12 := .split 90 0xa172a3b79586a28572857563b263a7b276b26082b372a8b5a7b5a2857285b5637563b26376b2b3729362b832653271323280213053869286a8b572857283b5637563b263865376b2b3728062b8328632653260323280538672857563b263865376b2b3728062538672857563b263865376b2b372b263b3727285b1657283b563b2635163b372863275326532603232805386728572837563b263865380628632653260323280b387538676835082b83286328032 3 6 (46648825831258) box12112_2_gram264 box12112_2_gram265
private theorem box12112_2_gram263_checked : box12112_2_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram262_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram263_run box12112_2_gram263_left_eq box12112_2_gram263_right_eq box12112_2_gram264_checked box12112_2_gram265_checked

private def box12112_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram262_right.bind (run row12112Orientation.signs 31 0xb263b37291727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263b372b2637532a2857285))).map Grid.toRows)
private def box12112_2_gram266_run0 : Option (Grid 12) := box12112_2_gram266_run0Rows.map Grid.ofRows
private theorem box12112_2_gram266_run0_eq : (box12112_2_gram262_right.bind (run row12112Orientation.signs 31 0xb263b37291727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263b372b2637532a2857285)) = box12112_2_gram266_run0 := by decide +kernel

private theorem box12112_2_gram266_run : box12112_2_gram262_right.bind (run row12112Orientation.signs 31 0xb263b37291727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263b372b2637532a2857285) = box12112_2_gram266_run0 :=
  box12112_2_gram266_run0_eq

private def box12112_2_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram266_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram266_left : Option (Grid 12) := box12112_2_gram266_leftRows.map Grid.ofRows
private theorem box12112_2_gram266_left_eq : splitChild? row12112Orientation.signs box12112_2_gram266_run0 0 0 2 3 (30344089542951) false = box12112_2_gram266_left := by decide +kernel

private def box12112_2_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram266_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram266_right : Option (Grid 12) := box12112_2_gram266_rightRows.map Grid.ofRows
private theorem box12112_2_gram266_right_eq : splitChild? row12112Orientation.signs box12112_2_gram266_run0 0 0 2 3 (30344089542951) true = box12112_2_gram266_right := by decide +kernel

private def box12112_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram266_left.bind (run row12112Orientation.signs 25 0xa3b6a285b873a6b276b2b372a2b8a8b5b873b563b263b372b3627285b263b372753251324210728572835162753265322130))).map Grid.toRows)
private def box12112_2_gram267_run0 : Option (Grid 12) := box12112_2_gram267_run0Rows.map Grid.ofRows
private theorem box12112_2_gram267_run0_eq : (box12112_2_gram266_left.bind (run row12112Orientation.signs 25 0xa3b6a285b873a6b276b2b372a2b8a8b5b873b563b263b372b3627285b263b372753251324210728572835162753265322130)) = box12112_2_gram267_run0 := by decide +kernel

private theorem box12112_2_gram267_run : box12112_2_gram266_left.bind (run row12112Orientation.signs 25 0xa3b6a285b873a6b276b2b372a2b8a8b5b873b563b263b372b3627285b263b372753251324210728572835162753265322130) = box12112_2_gram267_run0 :=
  box12112_2_gram267_run0_eq

private def box12112_2_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram267_run0 0 0 3 6 (46648825831258) false).map Grid.toRows)
private def box12112_2_gram267_left : Option (Grid 12) := box12112_2_gram267_leftRows.map Grid.ofRows
private theorem box12112_2_gram267_left_eq : splitChild? row12112Orientation.signs box12112_2_gram267_run0 0 0 3 6 (46648825831258) false = box12112_2_gram267_left := by decide +kernel

private def box12112_2_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram267_run0 0 0 3 6 (46648825831258) true).map Grid.toRows)
private def box12112_2_gram267_right : Option (Grid 12) := box12112_2_gram267_rightRows.map Grid.ofRows
private theorem box12112_2_gram267_right_eq : splitChild? row12112Orientation.signs box12112_2_gram267_run0 0 0 3 6 (46648825831258) true = box12112_2_gram267_right := by decide +kernel

private def box12112_2_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram267_left.bind (run row12112Orientation.signs 22 0x51bab1a5b132a132a341a3b243b2b372b362a152425154baa2b8a8b5b8a57285b5637563b263516365326132))).map Grid.toRows)
private def box12112_2_gram268_run0 : Option (Grid 12) := box12112_2_gram268_run0Rows.map Grid.ofRows
private theorem box12112_2_gram268_run0_eq : (box12112_2_gram267_left.bind (run row12112Orientation.signs 22 0x51bab1a5b132a132a341a3b243b2b372b362a152425154baa2b8a8b5b8a57285b5637563b263516365326132)) = box12112_2_gram268_run0 := by decide +kernel

private theorem box12112_2_gram268_run : box12112_2_gram267_left.bind (run row12112Orientation.signs 22 0x51bab1a5b132a132a341a3b243b2b372b362a152425154baa2b8a8b5b8a57285b5637563b263516365326132) = box12112_2_gram268_run0 :=
  box12112_2_gram268_run0_eq

def box12112_2_gram268 : Tree 12 := .close 22 0x51bab1a5b132a132a341a3b243b2b372b362a152425154baa2b8a8b5b8a57285b5637563b263516365326132
private theorem box12112_2_gram268_checked : box12112_2_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram268_run (by decide +kernel)

private def box12112_2_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram267_right.bind (run row12112Orientation.signs 31 0x21a721a5a28572857563a8b2a7b276b2a1b2b132a1327132a721a3b853b8a2b8a8b5a2857285a8b382b372b3a1b3b873b5637563b263a3b2b3626532b132))).map Grid.toRows)
private def box12112_2_gram269_run0 : Option (Grid 12) := box12112_2_gram269_run0Rows.map Grid.ofRows
private theorem box12112_2_gram269_run0_eq : (box12112_2_gram267_right.bind (run row12112Orientation.signs 31 0x21a721a5a28572857563a8b2a7b276b2a1b2b132a1327132a721a3b853b8a2b8a8b5a2857285a8b382b372b3a1b3b873b5637563b263a3b2b3626532b132)) = box12112_2_gram269_run0 := by decide +kernel

private theorem box12112_2_gram269_run : box12112_2_gram267_right.bind (run row12112Orientation.signs 31 0x21a721a5a28572857563a8b2a7b276b2a1b2b132a1327132a721a3b853b8a2b8a8b5a2857285a8b382b372b3a1b3b873b5637563b263a3b2b3626532b132) = box12112_2_gram269_run0 :=
  box12112_2_gram269_run0_eq

def box12112_2_gram269 : Tree 12 := .close 31 0x21a721a5a28572857563a8b2a7b276b2a1b2b132a1327132a721a3b853b8a2b8a8b5a2857285a8b382b372b3a1b3b873b5637563b263a3b2b3626532b132
private theorem box12112_2_gram269_checked : box12112_2_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram269_run (by decide +kernel)

def box12112_2_gram267 : Tree 12 := .split 25 0xa3b6a285b873a6b276b2b372a2b8a8b5b873b563b263b372b3627285b263b372753251324210728572835162753265322130 3 6 (46648825831258) box12112_2_gram268 box12112_2_gram269
private theorem box12112_2_gram267_checked : box12112_2_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram267_run box12112_2_gram267_left_eq box12112_2_gram267_right_eq box12112_2_gram268_checked box12112_2_gram269_checked

private def box12112_2_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram266_right.bind (run row12112Orientation.signs 27 0x51bab1a5a194b563b3729172a152b1327132a2b1b321b1a57285a19472839183b563b263b372936275326532b1328132513292712130))).map Grid.toRows)
private def box12112_2_gram270_run0 : Option (Grid 12) := box12112_2_gram270_run0Rows.map Grid.ofRows
private theorem box12112_2_gram270_run0_eq : (box12112_2_gram266_right.bind (run row12112Orientation.signs 27 0x51bab1a5a194b563b3729172a152b1327132a2b1b321b1a57285a19472839183b563b263b372936275326532b1328132513292712130)) = box12112_2_gram270_run0 := by decide +kernel

private theorem box12112_2_gram270_run : box12112_2_gram266_right.bind (run row12112Orientation.signs 27 0x51bab1a5a194b563b3729172a152b1327132a2b1b321b1a57285a19472839183b563b263b372936275326532b1328132513292712130) = box12112_2_gram270_run0 :=
  box12112_2_gram270_run0_eq

def box12112_2_gram270 : Tree 12 := .close 27 0x51bab1a5a194b563b3729172a152b1327132a2b1b321b1a57285a19472839183b563b263b372936275326532b1328132513292712130
private theorem box12112_2_gram270_checked : box12112_2_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram270_run (by decide +kernel)

def box12112_2_gram266 : Tree 12 := .split 31 0xb263b37291727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263b372b2637532a2857285 2 3 (30344089542951) box12112_2_gram267 box12112_2_gram270
private theorem box12112_2_gram266_checked : box12112_2_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram262_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram266_run box12112_2_gram266_left_eq box12112_2_gram266_right_eq box12112_2_gram267_checked box12112_2_gram270_checked

def box12112_2_gram262 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-180634374152753) box12112_2_gram263 box12112_2_gram266
private theorem box12112_2_gram262_checked : box12112_2_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram262_run box12112_2_gram262_left_eq box12112_2_gram262_right_eq box12112_2_gram263_checked box12112_2_gram266_checked

def box12112_2_gram256 : Tree 12 := .split 2 0x72832130 3 6 (34518578818362) box12112_2_gram257 box12112_2_gram262
private theorem box12112_2_gram256_checked : box12112_2_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram256_run box12112_2_gram256_left_eq box12112_2_gram256_right_eq box12112_2_gram257_checked box12112_2_gram262_checked

private def box12112_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram255_right.bind (run row12112Orientation.signs 32 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285918371837582b372a17281528052b83281325132703250328231a72175215120b387a285a19472839183518350639362b8326532813260329271823172302130))).map Grid.toRows)
private def box12112_2_gram271_run0 : Option (Grid 12) := box12112_2_gram271_run0Rows.map Grid.ofRows
private theorem box12112_2_gram271_run0_eq : (box12112_2_gram255_right.bind (run row12112Orientation.signs 32 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285918371837582b372a17281528052b83281325132703250328231a72175215120b387a285a19472839183518350639362b8326532813260329271823172302130)) = box12112_2_gram271_run0 := by decide +kernel

private def box12112_2_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram271_run0.bind (run row12112Orientation.signs 32 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285))).map Grid.toRows)
private def box12112_2_gram271_run32 : Option (Grid 12) := box12112_2_gram271_run32Rows.map Grid.ofRows
private theorem box12112_2_gram271_run32_eq : (box12112_2_gram271_run0.bind (run row12112Orientation.signs 32 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285)) = box12112_2_gram271_run32 := by decide +kernel

private def box12112_2_gram271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram271_run32.bind (run row12112Orientation.signs 32 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098))).map Grid.toRows)
private def box12112_2_gram271_run64 : Option (Grid 12) := box12112_2_gram271_run64Rows.map Grid.ofRows
private theorem box12112_2_gram271_run64_eq : (box12112_2_gram271_run32.bind (run row12112Orientation.signs 32 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098)) = box12112_2_gram271_run64 := by decide +kernel

private def box12112_2_gram271_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram271_run64.bind (run row12112Orientation.signs 4 0x21a7a7b676837283))).map Grid.toRows)
private def box12112_2_gram271_run96 : Option (Grid 12) := box12112_2_gram271_run96Rows.map Grid.ofRows
private theorem box12112_2_gram271_run96_eq : (box12112_2_gram271_run64.bind (run row12112Orientation.signs 4 0x21a7a7b676837283)) = box12112_2_gram271_run96 := by decide +kernel

private theorem box12112_2_gram271_run : box12112_2_gram255_right.bind (run row12112Orientation.signs 100 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285918371837582b372a17281528052b83281325132703250328231a72175215120b387a285a19472839183518350639362b8326532813260329271823172302130) = box12112_2_gram271_run96 :=
  run_from_eq row12112Orientation.signs 32 68 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285918371837582b372a17281528052b83281325132703250328231a72175215120b387a285a19472839183518350639362b8326532813260329271823172302130 box12112_2_gram271_run0_eq (run_from_eq row12112Orientation.signs 32 36 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285 box12112_2_gram271_run32_eq (run_from_eq row12112Orientation.signs 32 4 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098 box12112_2_gram271_run64_eq (box12112_2_gram271_run96_eq)))

def box12112_2_gram271 : Tree 12 := .close 100 0x21a7a7b6768372837183a653a253658263825382a32186903280813021306098a3b7b3877285a394a194a17290628052863276326032503243919071a251a9417521328021306098728590657283918371835183b8738692958253825082a1729362805286326532813251327032603250329271907182319031a721752132808130b387a2857285918371837582b372a17281528052b83281325132703250328231a72175215120b387a285a19472839183518350639362b8326532813260329271823172302130
private theorem box12112_2_gram271_checked : box12112_2_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram271_run (by decide +kernel)

def box12112_2_gram255 : Tree 12 := .split 2 0x86527280 2 3 (46007444856263) box12112_2_gram256 box12112_2_gram271
theorem box12112_2_gram255_checked : box12112_2_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram255_run box12112_2_gram255_left_eq box12112_2_gram255_right_eq box12112_2_gram256_checked box12112_2_gram271_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
