module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram683_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_28_gram684_run0 : Option (Grid 12) := box12112_28_gram684_run0Rows.map Grid.ofRows
private theorem box12112_28_gram684_run0_eq : (box12112_28_gram683_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_28_gram684_run0 := by decide +kernel

private theorem box12112_28_gram684_run : box12112_28_gram683_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_28_gram684_run0 :=
  box12112_28_gram684_run0_eq

private def box12112_28_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram684_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram684_left : Option (Grid 12) := box12112_28_gram684_leftRows.map Grid.ofRows
private theorem box12112_28_gram684_left_eq : splitChild? row12112Orientation.signs box12112_28_gram684_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram684_left := by decide +kernel

private def box12112_28_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram684_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram684_right : Option (Grid 12) := box12112_28_gram684_rightRows.map Grid.ofRows
private theorem box12112_28_gram684_right_eq : splitChild? row12112Orientation.signs box12112_28_gram684_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram684_right := by decide +kernel

private theorem box12112_28_gram685_run : box12112_28_gram684_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram684_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram684_left

private def box12112_28_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram684_left 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram685_left : Option (Grid 12) := box12112_28_gram685_leftRows.map Grid.ofRows
private theorem box12112_28_gram685_left_eq : splitChild? row12112Orientation.signs box12112_28_gram684_left 0 0 2 3 (41018641933202) false = box12112_28_gram685_left := by decide +kernel

private def box12112_28_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram684_left 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram685_right : Option (Grid 12) := box12112_28_gram685_rightRows.map Grid.ofRows
private theorem box12112_28_gram685_right_eq : splitChild? row12112Orientation.signs box12112_28_gram684_left 0 0 2 3 (41018641933202) true = box12112_28_gram685_right := by decide +kernel

private def box12112_28_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram685_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_28_gram686_run0 : Option (Grid 12) := box12112_28_gram686_run0Rows.map Grid.ofRows
private theorem box12112_28_gram686_run0_eq : (box12112_28_gram685_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_28_gram686_run0 := by decide +kernel

private theorem box12112_28_gram686_run : box12112_28_gram685_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_28_gram686_run0 :=
  box12112_28_gram686_run0_eq

private def box12112_28_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram686_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram686_left : Option (Grid 12) := box12112_28_gram686_leftRows.map Grid.ofRows
private theorem box12112_28_gram686_left_eq : splitChild? row12112Orientation.signs box12112_28_gram686_run0 0 0 3 6 (32717475763326) false = box12112_28_gram686_left := by decide +kernel

private def box12112_28_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram686_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram686_right : Option (Grid 12) := box12112_28_gram686_rightRows.map Grid.ofRows
private theorem box12112_28_gram686_right_eq : splitChild? row12112Orientation.signs box12112_28_gram686_run0 0 0 3 6 (32717475763326) true = box12112_28_gram686_right := by decide +kernel

private def box12112_28_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram686_left.bind (run row12112Orientation.signs 13 0xb263b3727285b263b37275327285b1657563b263516376326532))).map Grid.toRows)
private def box12112_28_gram687_run0 : Option (Grid 12) := box12112_28_gram687_run0Rows.map Grid.ofRows
private theorem box12112_28_gram687_run0_eq : (box12112_28_gram686_left.bind (run row12112Orientation.signs 13 0xb263b3727285b263b37275327285b1657563b263516376326532)) = box12112_28_gram687_run0 := by decide +kernel

private theorem box12112_28_gram687_run : box12112_28_gram686_left.bind (run row12112Orientation.signs 13 0xb263b3727285b263b37275327285b1657563b263516376326532) = box12112_28_gram687_run0 :=
  box12112_28_gram687_run0_eq

private def box12112_28_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram687_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram687_left : Option (Grid 12) := box12112_28_gram687_leftRows.map Grid.ofRows
private theorem box12112_28_gram687_left_eq : splitChild? row12112Orientation.signs box12112_28_gram687_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram687_left := by decide +kernel

private def box12112_28_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram687_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram687_right : Option (Grid 12) := box12112_28_gram687_rightRows.map Grid.ofRows
private theorem box12112_28_gram687_right_eq : splitChild? row12112Orientation.signs box12112_28_gram687_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram687_right := by decide +kernel

private def box12112_28_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram687_left.bind (run row12112Orientation.signs 17 0xb372917271327285b263b3727532b263b3727285b263b37275327283b2635082b372))).map Grid.toRows)
private def box12112_28_gram688_run0 : Option (Grid 12) := box12112_28_gram688_run0Rows.map Grid.ofRows
private theorem box12112_28_gram688_run0_eq : (box12112_28_gram687_left.bind (run row12112Orientation.signs 17 0xb372917271327285b263b3727532b263b3727285b263b37275327283b2635082b372)) = box12112_28_gram688_run0 := by decide +kernel

private theorem box12112_28_gram688_run : box12112_28_gram687_left.bind (run row12112Orientation.signs 17 0xb372917271327285b263b3727532b263b3727285b263b37275327283b2635082b372) = box12112_28_gram688_run0 :=
  box12112_28_gram688_run0_eq

private def box12112_28_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram688_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram688_left : Option (Grid 12) := box12112_28_gram688_leftRows.map Grid.ofRows
private theorem box12112_28_gram688_left_eq : splitChild? row12112Orientation.signs box12112_28_gram688_run0 0 0 2 3 (34898502095956) false = box12112_28_gram688_left := by decide +kernel

private def box12112_28_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram688_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram688_right : Option (Grid 12) := box12112_28_gram688_rightRows.map Grid.ofRows
private theorem box12112_28_gram688_right_eq : splitChild? row12112Orientation.signs box12112_28_gram688_run0 0 0 2 3 (34898502095956) true = box12112_28_gram688_right := by decide +kernel

private def box12112_28_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram688_left.bind (run row12112Orientation.signs 32 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2b43242514051431054bab263b372b43242514051431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130))).map Grid.toRows)
private def box12112_28_gram689_run0 : Option (Grid 12) := box12112_28_gram689_run0Rows.map Grid.ofRows
private theorem box12112_28_gram689_run0_eq : (box12112_28_gram688_left.bind (run row12112Orientation.signs 32 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2b43242514051431054bab263b372b43242514051431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130)) = box12112_28_gram689_run0 := by decide +kernel

private def box12112_28_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram689_run0.bind (run row12112Orientation.signs 15 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2))).map Grid.toRows)
private def box12112_28_gram689_run32 : Option (Grid 12) := box12112_28_gram689_run32Rows.map Grid.ofRows
private theorem box12112_28_gram689_run32_eq : (box12112_28_gram689_run0.bind (run row12112Orientation.signs 15 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2)) = box12112_28_gram689_run32 := by decide +kernel

private theorem box12112_28_gram689_run : box12112_28_gram688_left.bind (run row12112Orientation.signs 47 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2b43242514051431054bab263b372b43242514051431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130) = box12112_28_gram689_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2b43242514051431054bab263b372b43242514051431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130 box12112_28_gram689_run0_eq (box12112_28_gram689_run32_eq)

def box12112_28_gram689 : Tree 12 := .close 47 0x50414031431054ba51bab1a4a154b432b13242314031431054bab56343b2b43242514051431054bab263b372b43242514051431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130
private theorem box12112_28_gram689_checked : box12112_28_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram688_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram689_run (by decide +kernel)

private def box12112_28_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram688_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b06353829362806250628652b832a6326532b13281325132603292712130))).map Grid.toRows)
private def box12112_28_gram690_run0 : Option (Grid 12) := box12112_28_gram690_run0Rows.map Grid.ofRows
private theorem box12112_28_gram690_run0_eq : (box12112_28_gram688_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b06353829362806250628652b832a6326532b13281325132603292712130)) = box12112_28_gram690_run0 := by decide +kernel

private theorem box12112_28_gram690_run : box12112_28_gram688_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b06353829362806250628652b832a6326532b13281325132603292712130) = box12112_28_gram690_run0 :=
  box12112_28_gram690_run0_eq

def box12112_28_gram690 : Tree 12 := .close 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b06353829362806250628652b832a6326532b13281325132603292712130
private theorem box12112_28_gram690_checked : box12112_28_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram690_run (by decide +kernel)

def box12112_28_gram688 : Tree 12 := .split 17 0xb372917271327285b263b3727532b263b3727285b263b37275327283b2635082b372 2 3 (34898502095956) box12112_28_gram689 box12112_28_gram690
private theorem box12112_28_gram688_checked : box12112_28_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram687_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram688_run box12112_28_gram688_left_eq box12112_28_gram688_right_eq box12112_28_gram689_checked box12112_28_gram690_checked

private def box12112_28_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram687_right.bind (run row12112Orientation.signs 17 0xa253a3b5b563b372b263b372a3b6b263b372a632a3b6b263b3727283b263b3728652))).map Grid.toRows)
private def box12112_28_gram691_run0 : Option (Grid 12) := box12112_28_gram691_run0Rows.map Grid.ofRows
private theorem box12112_28_gram691_run0_eq : (box12112_28_gram687_right.bind (run row12112Orientation.signs 17 0xa253a3b5b563b372b263b372a3b6b263b372a632a3b6b263b3727283b263b3728652)) = box12112_28_gram691_run0 := by decide +kernel

private theorem box12112_28_gram691_run : box12112_28_gram687_right.bind (run row12112Orientation.signs 17 0xa253a3b5b563b372b263b372a3b6b263b372a632a3b6b263b3727283b263b3728652) = box12112_28_gram691_run0 :=
  box12112_28_gram691_run0_eq

private def box12112_28_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram691_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram691_left : Option (Grid 12) := box12112_28_gram691_leftRows.map Grid.ofRows
private theorem box12112_28_gram691_left_eq : splitChild? row12112Orientation.signs box12112_28_gram691_run0 0 0 2 3 (34898502095956) false = box12112_28_gram691_left := by decide +kernel

private def box12112_28_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram691_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram691_right : Option (Grid 12) := box12112_28_gram691_rightRows.map Grid.ofRows
private theorem box12112_28_gram691_right_eq : splitChild? row12112Orientation.signs box12112_28_gram691_run0 0 0 2 3 (34898502095956) true = box12112_28_gram691_right := by decide +kernel

private def box12112_28_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram691_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b873b863b5635163b3726532b1328132728381635382a632863261322130))).map Grid.toRows)
private def box12112_28_gram692_run0 : Option (Grid 12) := box12112_28_gram692_run0Rows.map Grid.ofRows
private theorem box12112_28_gram692_run0_eq : (box12112_28_gram691_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b873b863b5635163b3726532b1328132728381635382a632863261322130)) = box12112_28_gram692_run0 := by decide +kernel

private theorem box12112_28_gram692_run : box12112_28_gram691_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b873b863b5635163b3726532b1328132728381635382a632863261322130) = box12112_28_gram692_run0 :=
  box12112_28_gram692_run0_eq

def box12112_28_gram692 : Tree 12 := .close 19 0x51baa1b8a186a8b5b873b863b5635163b3726532b1328132728381635382a632863261322130
private theorem box12112_28_gram692_checked : box12112_28_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram691_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram692_run (by decide +kernel)

private def box12112_28_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram691_right.bind (run row12112Orientation.signs 19 0x51bab1a5a1949183b563b3729362a1526532a2b19286b1a57283a1528632b132813251322130))).map Grid.toRows)
private def box12112_28_gram693_run0 : Option (Grid 12) := box12112_28_gram693_run0Rows.map Grid.ofRows
private theorem box12112_28_gram693_run0_eq : (box12112_28_gram691_right.bind (run row12112Orientation.signs 19 0x51bab1a5a1949183b563b3729362a1526532a2b19286b1a57283a1528632b132813251322130)) = box12112_28_gram693_run0 := by decide +kernel

private theorem box12112_28_gram693_run : box12112_28_gram691_right.bind (run row12112Orientation.signs 19 0x51bab1a5a1949183b563b3729362a1526532a2b19286b1a57283a1528632b132813251322130) = box12112_28_gram693_run0 :=
  box12112_28_gram693_run0_eq

def box12112_28_gram693 : Tree 12 := .close 19 0x51bab1a5a1949183b563b3729362a1526532a2b19286b1a57283a1528632b132813251322130
private theorem box12112_28_gram693_checked : box12112_28_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram691_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram693_run (by decide +kernel)

def box12112_28_gram691 : Tree 12 := .split 17 0xa253a3b5b563b372b263b372a3b6b263b372a632a3b6b263b3727283b263b3728652 2 3 (34898502095956) box12112_28_gram692 box12112_28_gram693
private theorem box12112_28_gram691_checked : box12112_28_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram687_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram691_run box12112_28_gram691_left_eq box12112_28_gram691_right_eq box12112_28_gram692_checked box12112_28_gram693_checked

def box12112_28_gram687 : Tree 12 := .split 13 0xb263b3727285b263b37275327285b1657563b263516376326532 2 8 (-152780222060812) box12112_28_gram688 box12112_28_gram691
private theorem box12112_28_gram687_checked : box12112_28_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram686_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram687_run box12112_28_gram687_left_eq box12112_28_gram687_right_eq box12112_28_gram688_checked box12112_28_gram691_checked

private def box12112_28_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram686_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b37275327285b1657563b26351636532))).map Grid.toRows)
private def box12112_28_gram694_run0 : Option (Grid 12) := box12112_28_gram694_run0Rows.map Grid.ofRows
private theorem box12112_28_gram694_run0_eq : (box12112_28_gram686_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b37275327285b1657563b26351636532)) = box12112_28_gram694_run0 := by decide +kernel

private theorem box12112_28_gram694_run : box12112_28_gram686_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b37275327285b1657563b26351636532) = box12112_28_gram694_run0 :=
  box12112_28_gram694_run0_eq

private def box12112_28_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram694_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram694_left : Option (Grid 12) := box12112_28_gram694_leftRows.map Grid.ofRows
private theorem box12112_28_gram694_left_eq : splitChild? row12112Orientation.signs box12112_28_gram694_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram694_left := by decide +kernel

private def box12112_28_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram694_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram694_right : Option (Grid 12) := box12112_28_gram694_rightRows.map Grid.ofRows
private theorem box12112_28_gram694_right_eq : splitChild? row12112Orientation.signs box12112_28_gram694_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram694_right := by decide +kernel

private def box12112_28_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram694_left.bind (run row12112Orientation.signs 10 0xb263b3727285b263b37275327283b2635082b372))).map Grid.toRows)
private def box12112_28_gram695_run0 : Option (Grid 12) := box12112_28_gram695_run0Rows.map Grid.ofRows
private theorem box12112_28_gram695_run0_eq : (box12112_28_gram694_left.bind (run row12112Orientation.signs 10 0xb263b3727285b263b37275327283b2635082b372)) = box12112_28_gram695_run0 := by decide +kernel

private theorem box12112_28_gram695_run : box12112_28_gram694_left.bind (run row12112Orientation.signs 10 0xb263b3727285b263b37275327283b2635082b372) = box12112_28_gram695_run0 :=
  box12112_28_gram695_run0_eq

private def box12112_28_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram695_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram695_left : Option (Grid 12) := box12112_28_gram695_leftRows.map Grid.ofRows
private theorem box12112_28_gram695_left_eq : splitChild? row12112Orientation.signs box12112_28_gram695_run0 0 0 2 3 (34898502095956) false = box12112_28_gram695_left := by decide +kernel

private def box12112_28_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram695_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram695_right : Option (Grid 12) := box12112_28_gram695_rightRows.map Grid.ofRows
private theorem box12112_28_gram695_right_eq : splitChild? row12112Orientation.signs box12112_28_gram695_run0 0 0 2 3 (34898502095956) true = box12112_28_gram695_right := by decide +kernel

private def box12112_28_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram695_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b563b263b3727532b4324251421054bab563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_28_gram696_run0 : Option (Grid 12) := box12112_28_gram696_run0Rows.map Grid.ofRows
private theorem box12112_28_gram696_run0_eq : (box12112_28_gram695_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b563b263b3727532b4324251421054bab563b2635163b3726532613251322130)) = box12112_28_gram696_run0 := by decide +kernel

private def box12112_28_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram696_run0.bind (run row12112Orientation.signs 2 0xb1a4a154))).map Grid.toRows)
private def box12112_28_gram696_run32 : Option (Grid 12) := box12112_28_gram696_run32Rows.map Grid.ofRows
private theorem box12112_28_gram696_run32_eq : (box12112_28_gram696_run0.bind (run row12112Orientation.signs 2 0xb1a4a154)) = box12112_28_gram696_run32 := by decide +kernel

private theorem box12112_28_gram696_run : box12112_28_gram695_left.bind (run row12112Orientation.signs 34 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b563b263b3727532b4324251421054bab563b2635163b3726532613251322130) = box12112_28_gram696_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b563b263b3727532b4324251421054bab563b2635163b3726532613251322130 box12112_28_gram696_run0_eq (box12112_28_gram696_run32_eq)

def box12112_28_gram696 : Tree 12 := .close 34 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b563b263b3727532b4324251421054bab563b2635163b3726532613251322130
private theorem box12112_28_gram696_checked : box12112_28_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram695_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram696_run (by decide +kernel)

private def box12112_28_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram695_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b06353825062b832a6326532b132813271325132803260322130))).map Grid.toRows)
private def box12112_28_gram697_run0 : Option (Grid 12) := box12112_28_gram697_run0Rows.map Grid.ofRows
private theorem box12112_28_gram697_run0_eq : (box12112_28_gram695_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b06353825062b832a6326532b132813271325132803260322130)) = box12112_28_gram697_run0 := by decide +kernel

private theorem box12112_28_gram697_run : box12112_28_gram695_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b06353825062b832a6326532b132813271325132803260322130) = box12112_28_gram697_run0 :=
  box12112_28_gram697_run0_eq

def box12112_28_gram697 : Tree 12 := .close 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b06353825062b832a6326532b132813271325132803260322130
private theorem box12112_28_gram697_checked : box12112_28_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram695_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram697_run (by decide +kernel)

def box12112_28_gram695 : Tree 12 := .split 10 0xb263b3727285b263b37275327283b2635082b372 2 3 (34898502095956) box12112_28_gram696 box12112_28_gram697
private theorem box12112_28_gram695_checked : box12112_28_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram694_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram695_run box12112_28_gram695_left_eq box12112_28_gram695_right_eq box12112_28_gram696_checked box12112_28_gram697_checked

private def box12112_28_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram694_right.bind (run row12112Orientation.signs 15 0xa253a3b5a285b563b372a3b68673b263b372a6327632a3b67283b263b372))).map Grid.toRows)
private def box12112_28_gram698_run0 : Option (Grid 12) := box12112_28_gram698_run0Rows.map Grid.ofRows
private theorem box12112_28_gram698_run0_eq : (box12112_28_gram694_right.bind (run row12112Orientation.signs 15 0xa253a3b5a285b563b372a3b68673b263b372a6327632a3b67283b263b372)) = box12112_28_gram698_run0 := by decide +kernel

private theorem box12112_28_gram698_run : box12112_28_gram694_right.bind (run row12112Orientation.signs 15 0xa253a3b5a285b563b372a3b68673b263b372a6327632a3b67283b263b372) = box12112_28_gram698_run0 :=
  box12112_28_gram698_run0_eq

private def box12112_28_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram698_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram698_left : Option (Grid 12) := box12112_28_gram698_leftRows.map Grid.ofRows
private theorem box12112_28_gram698_left_eq : splitChild? row12112Orientation.signs box12112_28_gram698_run0 0 0 2 3 (34898502095956) false = box12112_28_gram698_left := by decide +kernel

private def box12112_28_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram698_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram698_right : Option (Grid 12) := box12112_28_gram698_rightRows.map Grid.ofRows
private theorem box12112_28_gram698_right_eq : splitChild? row12112Orientation.signs box12112_28_gram698_run0 0 0 2 3 (34898502095956) true = box12112_28_gram698_right := by decide +kernel

private def box12112_28_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram698_left.bind (run row12112Orientation.signs 18 0x51bab1a5b132a1325132a186a8b5a3b5a365b56381635382b832a6328632653261322130))).map Grid.toRows)
private def box12112_28_gram699_run0 : Option (Grid 12) := box12112_28_gram699_run0Rows.map Grid.ofRows
private theorem box12112_28_gram699_run0_eq : (box12112_28_gram698_left.bind (run row12112Orientation.signs 18 0x51bab1a5b132a1325132a186a8b5a3b5a365b56381635382b832a6328632653261322130)) = box12112_28_gram699_run0 := by decide +kernel

private theorem box12112_28_gram699_run : box12112_28_gram698_left.bind (run row12112Orientation.signs 18 0x51bab1a5b132a1325132a186a8b5a3b5a365b56381635382b832a6328632653261322130) = box12112_28_gram699_run0 :=
  box12112_28_gram699_run0_eq

def box12112_28_gram699 : Tree 12 := .close 18 0x51bab1a5b132a1325132a186a8b5a3b5a365b56381635382b832a6328632653261322130
private theorem box12112_28_gram699_checked : box12112_28_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram698_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram699_run (by decide +kernel)

private def box12112_28_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram698_right.bind (run row12112Orientation.signs 12 0x51baa1b5b563b372a152a2b1b1a5b263a152b13251322130))).map Grid.toRows)
private def box12112_28_gram700_run0 : Option (Grid 12) := box12112_28_gram700_run0Rows.map Grid.ofRows
private theorem box12112_28_gram700_run0_eq : (box12112_28_gram698_right.bind (run row12112Orientation.signs 12 0x51baa1b5b563b372a152a2b1b1a5b263a152b13251322130)) = box12112_28_gram700_run0 := by decide +kernel

private theorem box12112_28_gram700_run : box12112_28_gram698_right.bind (run row12112Orientation.signs 12 0x51baa1b5b563b372a152a2b1b1a5b263a152b13251322130) = box12112_28_gram700_run0 :=
  box12112_28_gram700_run0_eq

def box12112_28_gram700 : Tree 12 := .close 12 0x51baa1b5b563b372a152a2b1b1a5b263a152b13251322130
private theorem box12112_28_gram700_checked : box12112_28_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram700_run (by decide +kernel)

def box12112_28_gram698 : Tree 12 := .split 15 0xa253a3b5a285b563b372a3b68673b263b372a6327632a3b67283b263b372 2 3 (34898502095956) box12112_28_gram699 box12112_28_gram700
private theorem box12112_28_gram698_checked : box12112_28_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram694_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram698_run box12112_28_gram698_left_eq box12112_28_gram698_right_eq box12112_28_gram699_checked box12112_28_gram700_checked

def box12112_28_gram694 : Tree 12 := .split 12 0xb263b3727285b263b37275327285b1657563b26351636532 2 8 (-152780222060812) box12112_28_gram695 box12112_28_gram698
private theorem box12112_28_gram694_checked : box12112_28_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram686_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram694_run box12112_28_gram694_left_eq box12112_28_gram694_right_eq box12112_28_gram695_checked box12112_28_gram698_checked

def box12112_28_gram686 : Tree 12 := .split 2 0x72832130 3 6 (32717475763326) box12112_28_gram687 box12112_28_gram694
private theorem box12112_28_gram686_checked : box12112_28_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram685_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram686_run box12112_28_gram686_left_eq box12112_28_gram686_right_eq box12112_28_gram687_checked box12112_28_gram694_checked

private def box12112_28_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram685_right.bind (run row12112Orientation.signs 12 0x72857532728575217285756376327283b162613251322130))).map Grid.toRows)
private def box12112_28_gram701_run0 : Option (Grid 12) := box12112_28_gram701_run0Rows.map Grid.ofRows
private theorem box12112_28_gram701_run0_eq : (box12112_28_gram685_right.bind (run row12112Orientation.signs 12 0x72857532728575217285756376327283b162613251322130)) = box12112_28_gram701_run0 := by decide +kernel

private theorem box12112_28_gram701_run : box12112_28_gram685_right.bind (run row12112Orientation.signs 12 0x72857532728575217285756376327283b162613251322130) = box12112_28_gram701_run0 :=
  box12112_28_gram701_run0_eq

private def box12112_28_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram701_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram701_left : Option (Grid 12) := box12112_28_gram701_leftRows.map Grid.ofRows
private theorem box12112_28_gram701_left_eq : splitChild? row12112Orientation.signs box12112_28_gram701_run0 0 0 3 6 (32717475763326) false = box12112_28_gram701_left := by decide +kernel

private def box12112_28_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram701_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram701_right : Option (Grid 12) := box12112_28_gram701_rightRows.map Grid.ofRows
private theorem box12112_28_gram701_right_eq : splitChild? row12112Orientation.signs box12112_28_gram701_run0 0 0 3 6 (32717475763326) true = box12112_28_gram701_right := by decide +kernel

private def box12112_28_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram701_left.bind (run row12112Orientation.signs 22 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271))).map Grid.toRows)
private def box12112_28_gram702_run0 : Option (Grid 12) := box12112_28_gram702_run0Rows.map Grid.ofRows
private theorem box12112_28_gram702_run0_eq : (box12112_28_gram701_left.bind (run row12112Orientation.signs 22 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271)) = box12112_28_gram702_run0 := by decide +kernel

private theorem box12112_28_gram702_run : box12112_28_gram701_left.bind (run row12112Orientation.signs 22 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271) = box12112_28_gram702_run0 :=
  box12112_28_gram702_run0_eq

private def box12112_28_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram702_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram702_left : Option (Grid 12) := box12112_28_gram702_leftRows.map Grid.ofRows
private theorem box12112_28_gram702_left_eq : splitChild? row12112Orientation.signs box12112_28_gram702_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram702_left := by decide +kernel

private def box12112_28_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram702_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram702_right : Option (Grid 12) := box12112_28_gram702_rightRows.map Grid.ofRows
private theorem box12112_28_gram702_right_eq : splitChild? row12112Orientation.signs box12112_28_gram702_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram702_right := by decide +kernel

private def box12112_28_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram702_left.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a1947583728391837183b26353825082b37281528132))).map Grid.toRows)
private def box12112_28_gram703_run0 : Option (Grid 12) := box12112_28_gram703_run0Rows.map Grid.ofRows
private theorem box12112_28_gram703_run0_eq : (box12112_28_gram702_left.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a1947583728391837183b26353825082b37281528132)) = box12112_28_gram703_run0 := by decide +kernel

private theorem box12112_28_gram703_run : box12112_28_gram702_left.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a1947583728391837183b26353825082b37281528132) = box12112_28_gram703_run0 :=
  box12112_28_gram703_run0_eq

def box12112_28_gram703 : Tree 12 := .close 23 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a1947583728391837183b26353825082b37281528132
private theorem box12112_28_gram703_checked : box12112_28_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram702_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram703_run (by decide +kernel)

private def box12112_28_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram702_right.bind (run row12112Orientation.signs 4 0xb263b37271327285))).map Grid.toRows)
private def box12112_28_gram704_run0 : Option (Grid 12) := box12112_28_gram704_run0Rows.map Grid.ofRows
private theorem box12112_28_gram704_run0_eq : (box12112_28_gram702_right.bind (run row12112Orientation.signs 4 0xb263b37271327285)) = box12112_28_gram704_run0 := by decide +kernel

private theorem box12112_28_gram704_run : box12112_28_gram702_right.bind (run row12112Orientation.signs 4 0xb263b37271327285) = box12112_28_gram704_run0 :=
  box12112_28_gram704_run0_eq

private def box12112_28_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram704_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram704_left : Option (Grid 12) := box12112_28_gram704_leftRows.map Grid.ofRows
private theorem box12112_28_gram704_left_eq : splitChild? row12112Orientation.signs box12112_28_gram704_run0 0 0 2 3 (47138781770448) false = box12112_28_gram704_left := by decide +kernel

private def box12112_28_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram704_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram704_right : Option (Grid 12) := box12112_28_gram704_rightRows.map Grid.ofRows
private theorem box12112_28_gram704_right_eq : splitChild? row12112Orientation.signs box12112_28_gram704_run0 0 0 2 3 (47138781770448) true = box12112_28_gram704_right := by decide +kernel

private def box12112_28_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram704_left.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram705_run0 : Option (Grid 12) := box12112_28_gram705_run0Rows.map Grid.ofRows
private theorem box12112_28_gram705_run0_eq : (box12112_28_gram704_left.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_28_gram705_run0 := by decide +kernel

private theorem box12112_28_gram705_run : box12112_28_gram704_left.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_28_gram705_run0 :=
  box12112_28_gram705_run0_eq

def box12112_28_gram705 : Tree 12 := .close 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_28_gram705_checked : box12112_28_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram704_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram705_run (by decide +kernel)

private def box12112_28_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram704_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_28_gram706_run0 : Option (Grid 12) := box12112_28_gram706_run0Rows.map Grid.ofRows
private theorem box12112_28_gram706_run0_eq : (box12112_28_gram704_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130)) = box12112_28_gram706_run0 := by decide +kernel

private theorem box12112_28_gram706_run : box12112_28_gram704_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130) = box12112_28_gram706_run0 :=
  box12112_28_gram706_run0_eq

def box12112_28_gram706 : Tree 12 := .close 10 0x51bab1a5a1949183b5636532b132813251322130
private theorem box12112_28_gram706_checked : box12112_28_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram704_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram706_run (by decide +kernel)

def box12112_28_gram704 : Tree 12 := .split 4 0xb263b37271327285 2 3 (47138781770448) box12112_28_gram705 box12112_28_gram706
private theorem box12112_28_gram704_checked : box12112_28_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram702_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram704_run box12112_28_gram704_left_eq box12112_28_gram704_right_eq box12112_28_gram705_checked box12112_28_gram706_checked

def box12112_28_gram702 : Tree 12 := .split 22 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629271 2 8 (-152780222060812) box12112_28_gram703 box12112_28_gram704
private theorem box12112_28_gram702_checked : box12112_28_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram701_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram702_run box12112_28_gram702_left_eq box12112_28_gram702_right_eq box12112_28_gram703_checked box12112_28_gram704_checked

private def box12112_28_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram701_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263b372b2636532))).map Grid.toRows)
private def box12112_28_gram707_run0 : Option (Grid 12) := box12112_28_gram707_run0Rows.map Grid.ofRows
private theorem box12112_28_gram707_run0_eq : (box12112_28_gram701_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263b372b2636532)) = box12112_28_gram707_run0 := by decide +kernel

private theorem box12112_28_gram707_run : box12112_28_gram701_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263b372b2636532) = box12112_28_gram707_run0 :=
  box12112_28_gram707_run0_eq

private def box12112_28_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram707_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram707_left : Option (Grid 12) := box12112_28_gram707_leftRows.map Grid.ofRows
private theorem box12112_28_gram707_left_eq : splitChild? row12112Orientation.signs box12112_28_gram707_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram707_left := by decide +kernel

private def box12112_28_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram707_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram707_right : Option (Grid 12) := box12112_28_gram707_rightRows.map Grid.ofRows
private theorem box12112_28_gram707_right_eq : splitChild? row12112Orientation.signs box12112_28_gram707_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram707_right := by decide +kernel

private def box12112_28_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram707_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b132a2b15120b1a5a1949183b56353825082b372b1328132))).map Grid.toRows)
private def box12112_28_gram708_run0 : Option (Grid 12) := box12112_28_gram708_run0Rows.map Grid.ofRows
private theorem box12112_28_gram708_run0_eq : (box12112_28_gram707_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b132a2b15120b1a5a1949183b56353825082b372b1328132)) = box12112_28_gram708_run0 := by decide +kernel

private theorem box12112_28_gram708_run : box12112_28_gram707_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b132a2b15120b1a5a1949183b56353825082b372b1328132) = box12112_28_gram708_run0 :=
  box12112_28_gram708_run0_eq

def box12112_28_gram708 : Tree 12 := .close 15 0x51bab1a5a152b132a2b15120b1a5a1949183b56353825082b372b1328132
private theorem box12112_28_gram708_checked : box12112_28_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram707_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram708_run (by decide +kernel)

private def box12112_28_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram707_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285))).map Grid.toRows)
private def box12112_28_gram709_run0 : Option (Grid 12) := box12112_28_gram709_run0Rows.map Grid.ofRows
private theorem box12112_28_gram709_run0_eq : (box12112_28_gram707_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285)) = box12112_28_gram709_run0 := by decide +kernel

private theorem box12112_28_gram709_run : box12112_28_gram707_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285) = box12112_28_gram709_run0 :=
  box12112_28_gram709_run0_eq

private def box12112_28_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram709_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram709_left : Option (Grid 12) := box12112_28_gram709_leftRows.map Grid.ofRows
private theorem box12112_28_gram709_left_eq : splitChild? row12112Orientation.signs box12112_28_gram709_run0 0 0 2 3 (47138781770448) false = box12112_28_gram709_left := by decide +kernel

private def box12112_28_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram709_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram709_right : Option (Grid 12) := box12112_28_gram709_rightRows.map Grid.ofRows
private theorem box12112_28_gram709_right_eq : splitChild? row12112Orientation.signs box12112_28_gram709_run0 0 0 2 3 (47138781770448) true = box12112_28_gram709_right := by decide +kernel

private def box12112_28_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram709_left.bind (run row12112Orientation.signs 23 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram710_run0 : Option (Grid 12) := box12112_28_gram710_run0Rows.map Grid.ofRows
private theorem box12112_28_gram710_run0_eq : (box12112_28_gram709_left.bind (run row12112Orientation.signs 23 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1328132513292712130)) = box12112_28_gram710_run0 := by decide +kernel

private theorem box12112_28_gram710_run : box12112_28_gram709_left.bind (run row12112Orientation.signs 23 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1328132513292712130) = box12112_28_gram710_run0 :=
  box12112_28_gram710_run0_eq

def box12112_28_gram710 : Tree 12 := .close 23 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1328132513292712130
private theorem box12112_28_gram710_checked : box12112_28_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram709_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram710_run (by decide +kernel)

private def box12112_28_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram709_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_28_gram711_run0 : Option (Grid 12) := box12112_28_gram711_run0Rows.map Grid.ofRows
private theorem box12112_28_gram711_run0_eq : (box12112_28_gram709_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130)) = box12112_28_gram711_run0 := by decide +kernel

private theorem box12112_28_gram711_run : box12112_28_gram709_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130) = box12112_28_gram711_run0 :=
  box12112_28_gram711_run0_eq

def box12112_28_gram711 : Tree 12 := .close 10 0xb1a5a1949183b56393626532b132813251322130
private theorem box12112_28_gram711_checked : box12112_28_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram709_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram711_run (by decide +kernel)

def box12112_28_gram709 : Tree 12 := .split 4 0xb372b263b3727285 2 3 (47138781770448) box12112_28_gram710 box12112_28_gram711
private theorem box12112_28_gram709_checked : box12112_28_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram707_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram709_run box12112_28_gram709_left_eq box12112_28_gram709_right_eq box12112_28_gram710_checked box12112_28_gram711_checked

def box12112_28_gram707 : Tree 12 := .split 12 0xb263b372b263b372b263b37293629271b263b372b2636532 2 8 (-152780222060812) box12112_28_gram708 box12112_28_gram709
private theorem box12112_28_gram707_checked : box12112_28_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram701_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram707_run box12112_28_gram707_left_eq box12112_28_gram707_right_eq box12112_28_gram708_checked box12112_28_gram709_checked

def box12112_28_gram701 : Tree 12 := .split 12 0x72857532728575217285756376327283b162613251322130 3 6 (32717475763326) box12112_28_gram702 box12112_28_gram707
private theorem box12112_28_gram701_checked : box12112_28_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram701_run box12112_28_gram701_left_eq box12112_28_gram701_right_eq box12112_28_gram702_checked box12112_28_gram707_checked

def box12112_28_gram685 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram686 box12112_28_gram701
private theorem box12112_28_gram685_checked : box12112_28_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram684_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram685_run box12112_28_gram685_left_eq box12112_28_gram685_right_eq box12112_28_gram686_checked box12112_28_gram701_checked

private def box12112_28_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram684_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_28_gram712_run0 : Option (Grid 12) := box12112_28_gram712_run0Rows.map Grid.ofRows
private theorem box12112_28_gram712_run0_eq : (box12112_28_gram684_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_28_gram712_run0 := by decide +kernel

private theorem box12112_28_gram712_run : box12112_28_gram684_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_28_gram712_run0 :=
  box12112_28_gram712_run0_eq

private def box12112_28_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram712_run0 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram712_left : Option (Grid 12) := box12112_28_gram712_leftRows.map Grid.ofRows
private theorem box12112_28_gram712_left_eq : splitChild? row12112Orientation.signs box12112_28_gram712_run0 0 0 2 3 (41018641933202) false = box12112_28_gram712_left := by decide +kernel

private def box12112_28_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram712_run0 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram712_right : Option (Grid 12) := box12112_28_gram712_rightRows.map Grid.ofRows
private theorem box12112_28_gram712_right_eq : splitChild? row12112Orientation.signs box12112_28_gram712_run0 0 0 2 3 (41018641933202) true = box12112_28_gram712_right := by decide +kernel

private def box12112_28_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram712_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b83242514051a3b6549695865386a8b5b873b863b563b263b3726532813251325386b2638163b372863265324210b1657283b2635163538286526532613250322130))).map Grid.toRows)
private def box12112_28_gram713_run0 : Option (Grid 12) := box12112_28_gram713_run0Rows.map Grid.ofRows
private theorem box12112_28_gram713_run0_eq : (box12112_28_gram712_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b83242514051a3b6549695865386a8b5b873b863b563b263b3726532813251325386b2638163b372863265324210b1657283b2635163538286526532613250322130)) = box12112_28_gram713_run0 := by decide +kernel

private def box12112_28_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram713_run0.bind (run row12112Orientation.signs 27 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b832))).map Grid.toRows)
private def box12112_28_gram713_run32 : Option (Grid 12) := box12112_28_gram713_run32Rows.map Grid.ofRows
private theorem box12112_28_gram713_run32_eq : (box12112_28_gram713_run0.bind (run row12112Orientation.signs 27 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b832)) = box12112_28_gram713_run32 := by decide +kernel

private theorem box12112_28_gram713_run : box12112_28_gram712_left.bind (run row12112Orientation.signs 59 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b83242514051a3b6549695865386a8b5b873b863b563b263b3726532813251325386b2638163b372863265324210b1657283b2635163538286526532613250322130) = box12112_28_gram713_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b83242514051a3b6549695865386a8b5b873b863b563b263b3726532813251325386b2638163b372863265324210b1657283b2635163538286526532613250322130 box12112_28_gram713_run0_eq (box12112_28_gram713_run32_eq)

def box12112_28_gram713 : Tree 12 := .close 59 0x51baa1b8b1a4b432b132a1324251431054baa186a8b5a3b5a365a265b873b832a632b5326532b43240314310a2b8b26343b2b372b83242514051a3b6549695865386a8b5b873b863b563b263b3726532813251325386b2638163b372863265324210b1657283b2635163538286526532613250322130
private theorem box12112_28_gram713_checked : box12112_28_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram712_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram713_run (by decide +kernel)

private def box12112_28_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram712_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_28_gram714_run0 : Option (Grid 12) := box12112_28_gram714_run0Rows.map Grid.ofRows
private theorem box12112_28_gram714_run0_eq : (box12112_28_gram712_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram714_run0 := by decide +kernel

private theorem box12112_28_gram714_run : box12112_28_gram712_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram714_run0 :=
  box12112_28_gram714_run0_eq

private def box12112_28_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram714_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram714_left : Option (Grid 12) := box12112_28_gram714_leftRows.map Grid.ofRows
private theorem box12112_28_gram714_left_eq : splitChild? row12112Orientation.signs box12112_28_gram714_run0 0 0 3 6 (32717475763326) false = box12112_28_gram714_left := by decide +kernel

private def box12112_28_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram714_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram714_right : Option (Grid 12) := box12112_28_gram714_rightRows.map Grid.ofRows
private theorem box12112_28_gram714_right_eq : splitChild? row12112Orientation.signs box12112_28_gram714_run0 0 0 3 6 (32717475763326) true = box12112_28_gram714_right := by decide +kernel

private def box12112_28_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram714_left.bind (run row12112Orientation.signs 17 0xb263b372b2638163b3728673b263b163b37276327283728575637683b26365326132))).map Grid.toRows)
private def box12112_28_gram715_run0 : Option (Grid 12) := box12112_28_gram715_run0Rows.map Grid.ofRows
private theorem box12112_28_gram715_run0_eq : (box12112_28_gram714_left.bind (run row12112Orientation.signs 17 0xb263b372b2638163b3728673b263b163b37276327283728575637683b26365326132)) = box12112_28_gram715_run0 := by decide +kernel

private theorem box12112_28_gram715_run : box12112_28_gram714_left.bind (run row12112Orientation.signs 17 0xb263b372b2638163b3728673b263b163b37276327283728575637683b26365326132) = box12112_28_gram715_run0 :=
  box12112_28_gram715_run0_eq

private def box12112_28_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram715_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram715_left : Option (Grid 12) := box12112_28_gram715_leftRows.map Grid.ofRows
private theorem box12112_28_gram715_left_eq : splitChild? row12112Orientation.signs box12112_28_gram715_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram715_left := by decide +kernel

private def box12112_28_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram715_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram715_right : Option (Grid 12) := box12112_28_gram715_rightRows.map Grid.ofRows
private theorem box12112_28_gram715_right_eq : splitChild? row12112Orientation.signs box12112_28_gram715_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram715_right := by decide +kernel

private def box12112_28_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram715_left.bind (run row12112Orientation.signs 9 0xa3b69183b263b37293627132927172835382))).map Grid.toRows)
private def box12112_28_gram716_run0 : Option (Grid 12) := box12112_28_gram716_run0Rows.map Grid.ofRows
private theorem box12112_28_gram716_run0_eq : (box12112_28_gram715_left.bind (run row12112Orientation.signs 9 0xa3b69183b263b37293627132927172835382)) = box12112_28_gram716_run0 := by decide +kernel

private theorem box12112_28_gram716_run : box12112_28_gram715_left.bind (run row12112Orientation.signs 9 0xa3b69183b263b37293627132927172835382) = box12112_28_gram716_run0 :=
  box12112_28_gram716_run0_eq

private def box12112_28_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram716_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram716_left : Option (Grid 12) := box12112_28_gram716_leftRows.map Grid.ofRows
private theorem box12112_28_gram716_left_eq : splitChild? row12112Orientation.signs box12112_28_gram716_run0 0 0 2 3 (47138781770448) false = box12112_28_gram716_left := by decide +kernel

private def box12112_28_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram716_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram716_right : Option (Grid 12) := box12112_28_gram716_rightRows.map Grid.ofRows
private theorem box12112_28_gram716_right_eq : splitChild? row12112Orientation.signs box12112_28_gram716_run0 0 0 2 3 (47138781770448) true = box12112_28_gram716_right := by decide +kernel

private def box12112_28_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram716_left.bind (run row12112Orientation.signs 22 0x51baa186a8b5b1a5a1949183b873b56353825182b3729362b832a63286326532b13281326132513292712130))).map Grid.toRows)
private def box12112_28_gram717_run0 : Option (Grid 12) := box12112_28_gram717_run0Rows.map Grid.ofRows
private theorem box12112_28_gram717_run0_eq : (box12112_28_gram716_left.bind (run row12112Orientation.signs 22 0x51baa186a8b5b1a5a1949183b873b56353825182b3729362b832a63286326532b13281326132513292712130)) = box12112_28_gram717_run0 := by decide +kernel

private theorem box12112_28_gram717_run : box12112_28_gram716_left.bind (run row12112Orientation.signs 22 0x51baa186a8b5b1a5a1949183b873b56353825182b3729362b832a63286326532b13281326132513292712130) = box12112_28_gram717_run0 :=
  box12112_28_gram717_run0_eq

def box12112_28_gram717 : Tree 12 := .close 22 0x51baa186a8b5b1a5a1949183b873b56353825182b3729362b832a63286326532b13281326132513292712130
private theorem box12112_28_gram717_checked : box12112_28_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram716_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram717_run (by decide +kernel)

private def box12112_28_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram716_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram718_run0 : Option (Grid 12) := box12112_28_gram718_run0Rows.map Grid.ofRows
private theorem box12112_28_gram718_run0_eq : (box12112_28_gram716_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_28_gram718_run0 := by decide +kernel

private theorem box12112_28_gram718_run : box12112_28_gram716_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_28_gram718_run0 :=
  box12112_28_gram718_run0_eq

def box12112_28_gram718 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_28_gram718_checked : box12112_28_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram716_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram718_run (by decide +kernel)

def box12112_28_gram716 : Tree 12 := .split 9 0xa3b69183b263b37293627132927172835382 2 3 (47138781770448) box12112_28_gram717 box12112_28_gram718
private theorem box12112_28_gram716_checked : box12112_28_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram716_run box12112_28_gram716_left_eq box12112_28_gram716_right_eq box12112_28_gram717_checked box12112_28_gram718_checked

private def box12112_28_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram715_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b5635382b372b83286328132))).map Grid.toRows)
private def box12112_28_gram719_run0 : Option (Grid 12) := box12112_28_gram719_run0Rows.map Grid.ofRows
private theorem box12112_28_gram719_run0_eq : (box12112_28_gram715_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b5635382b372b83286328132)) = box12112_28_gram719_run0 := by decide +kernel

private theorem box12112_28_gram719_run : box12112_28_gram715_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b5635382b372b83286328132) = box12112_28_gram719_run0 :=
  box12112_28_gram719_run0_eq

def box12112_28_gram719 : Tree 12 := .close 20 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b5635382b372b83286328132
private theorem box12112_28_gram719_checked : box12112_28_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram715_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram719_run (by decide +kernel)

def box12112_28_gram715 : Tree 12 := .split 17 0xb263b372b2638163b3728673b263b163b37276327283728575637683b26365326132 2 8 (-130234429369521) box12112_28_gram716 box12112_28_gram719
private theorem box12112_28_gram715_checked : box12112_28_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram715_run box12112_28_gram715_left_eq box12112_28_gram715_right_eq box12112_28_gram716_checked box12112_28_gram719_checked

private def box12112_28_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram714_right.bind (run row12112Orientation.signs 15 0xb8738163b3728673b263b163b37276327283a32172857563b26365326132))).map Grid.toRows)
private def box12112_28_gram720_run0 : Option (Grid 12) := box12112_28_gram720_run0Rows.map Grid.ofRows
private theorem box12112_28_gram720_run0_eq : (box12112_28_gram714_right.bind (run row12112Orientation.signs 15 0xb8738163b3728673b263b163b37276327283a32172857563b26365326132)) = box12112_28_gram720_run0 := by decide +kernel

private theorem box12112_28_gram720_run : box12112_28_gram714_right.bind (run row12112Orientation.signs 15 0xb8738163b3728673b263b163b37276327283a32172857563b26365326132) = box12112_28_gram720_run0 :=
  box12112_28_gram720_run0_eq

private def box12112_28_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram720_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram720_left : Option (Grid 12) := box12112_28_gram720_leftRows.map Grid.ofRows
private theorem box12112_28_gram720_left_eq : splitChild? row12112Orientation.signs box12112_28_gram720_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram720_left := by decide +kernel

private def box12112_28_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram720_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram720_right : Option (Grid 12) := box12112_28_gram720_rightRows.map Grid.ofRows
private theorem box12112_28_gram720_right_eq : splitChild? row12112Orientation.signs box12112_28_gram720_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram720_right := by decide +kernel

private def box12112_28_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram720_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372928672838632))).map Grid.toRows)
private def box12112_28_gram721_run0 : Option (Grid 12) := box12112_28_gram721_run0Rows.map Grid.ofRows
private theorem box12112_28_gram721_run0_eq : (box12112_28_gram720_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372928672838632)) = box12112_28_gram721_run0 := by decide +kernel

private theorem box12112_28_gram721_run : box12112_28_gram720_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372928672838632) = box12112_28_gram721_run0 :=
  box12112_28_gram721_run0_eq

private def box12112_28_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram721_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram721_left : Option (Grid 12) := box12112_28_gram721_leftRows.map Grid.ofRows
private theorem box12112_28_gram721_left_eq : splitChild? row12112Orientation.signs box12112_28_gram721_run0 0 0 2 3 (47138781770448) false = box12112_28_gram721_left := by decide +kernel

private def box12112_28_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram721_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram721_right : Option (Grid 12) := box12112_28_gram721_rightRows.map Grid.ofRows
private theorem box12112_28_gram721_right_eq : splitChild? row12112Orientation.signs box12112_28_gram721_run0 0 0 2 3 (47138781770448) true = box12112_28_gram721_right := by decide +kernel

private def box12112_28_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram721_left.bind (run row12112Orientation.signs 19 0x51baa186a8b5b1a5a194b56353825182b3729162b832a63286326532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram722_run0 : Option (Grid 12) := box12112_28_gram722_run0Rows.map Grid.ofRows
private theorem box12112_28_gram722_run0_eq : (box12112_28_gram721_left.bind (run row12112Orientation.signs 19 0x51baa186a8b5b1a5a194b56353825182b3729162b832a63286326532b1328132613251322130)) = box12112_28_gram722_run0 := by decide +kernel

private theorem box12112_28_gram722_run : box12112_28_gram721_left.bind (run row12112Orientation.signs 19 0x51baa186a8b5b1a5a194b56353825182b3729162b832a63286326532b1328132613251322130) = box12112_28_gram722_run0 :=
  box12112_28_gram722_run0_eq

def box12112_28_gram722 : Tree 12 := .close 19 0x51baa186a8b5b1a5a194b56353825182b3729162b832a63286326532b1328132613251322130
private theorem box12112_28_gram722_checked : box12112_28_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram722_run (by decide +kernel)

private def box12112_28_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram721_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b5635382518293626532b132813251322130))).map Grid.toRows)
private def box12112_28_gram723_run0 : Option (Grid 12) := box12112_28_gram723_run0Rows.map Grid.ofRows
private theorem box12112_28_gram723_run0_eq : (box12112_28_gram721_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b5635382518293626532b132813251322130)) = box12112_28_gram723_run0 := by decide +kernel

private theorem box12112_28_gram723_run : box12112_28_gram721_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b5635382518293626532b132813251322130) = box12112_28_gram723_run0 :=
  box12112_28_gram723_run0_eq

def box12112_28_gram723 : Tree 12 := .close 13 0x51bab1a5a1949183b5635382518293626532b132813251322130
private theorem box12112_28_gram723_checked : box12112_28_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram723_run (by decide +kernel)

def box12112_28_gram721 : Tree 12 := .split 7 0xb263b372b263b372928672838632 2 3 (47138781770448) box12112_28_gram722 box12112_28_gram723
private theorem box12112_28_gram721_checked : box12112_28_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram720_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram721_run box12112_28_gram721_left_eq box12112_28_gram721_right_eq box12112_28_gram722_checked box12112_28_gram723_checked

private def box12112_28_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram720_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b5635382b832a63286328132))).map Grid.toRows)
private def box12112_28_gram724_run0 : Option (Grid 12) := box12112_28_gram724_run0Rows.map Grid.ofRows
private theorem box12112_28_gram724_run0_eq : (box12112_28_gram720_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b5635382b832a63286328132)) = box12112_28_gram724_run0 := by decide +kernel

private theorem box12112_28_gram724_run : box12112_28_gram720_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b5635382b832a63286328132) = box12112_28_gram724_run0 :=
  box12112_28_gram724_run0_eq

def box12112_28_gram724 : Tree 12 := .close 18 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b5635382b832a63286328132
private theorem box12112_28_gram724_checked : box12112_28_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram720_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram724_run (by decide +kernel)

def box12112_28_gram720 : Tree 12 := .split 15 0xb8738163b3728673b263b163b37276327283a32172857563b26365326132 2 8 (-130234429369521) box12112_28_gram721 box12112_28_gram724
private theorem box12112_28_gram720_checked : box12112_28_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram714_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram720_run box12112_28_gram720_left_eq box12112_28_gram720_right_eq box12112_28_gram721_checked box12112_28_gram724_checked

def box12112_28_gram714 : Tree 12 := .split 1 0x2130 3 6 (32717475763326) box12112_28_gram715 box12112_28_gram720
private theorem box12112_28_gram714_checked : box12112_28_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram712_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram714_run box12112_28_gram714_left_eq box12112_28_gram714_right_eq box12112_28_gram715_checked box12112_28_gram720_checked

def box12112_28_gram712 : Tree 12 := .split 1 0x7285 2 3 (41018641933202) box12112_28_gram713 box12112_28_gram714
private theorem box12112_28_gram712_checked : box12112_28_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram712_run box12112_28_gram712_left_eq box12112_28_gram712_right_eq box12112_28_gram713_checked box12112_28_gram714_checked

def box12112_28_gram684 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-141507325715166) box12112_28_gram685 box12112_28_gram712
theorem box12112_28_gram684_checked : box12112_28_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram683_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram684_run box12112_28_gram684_left_eq box12112_28_gram684_right_eq box12112_28_gram685_checked box12112_28_gram712_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
