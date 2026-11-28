module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

/-! # Gram checks for row 11439 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_9_gram30_run : box11439_9_gram6_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram6_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram6_right

private def box11439_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram6_right 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box11439_9_gram30_left : Option (Grid 12) := box11439_9_gram30_leftRows.map Grid.ofRows
private theorem box11439_9_gram30_left_eq : splitChild? row11439Orientation.signs box11439_9_gram6_right 0 0 3 10 (-161441033371360) false = box11439_9_gram30_left := by decide +kernel

private def box11439_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram6_right 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box11439_9_gram30_right : Option (Grid 12) := box11439_9_gram30_rightRows.map Grid.ofRows
private theorem box11439_9_gram30_right_eq : splitChild? row11439Orientation.signs box11439_9_gram6_right 0 0 3 10 (-161441033371360) true = box11439_9_gram30_right := by decide +kernel

private def box11439_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram30_left.bind (run row11439Orientation.signs 1 0x8753))).map Grid.toRows)
private def box11439_9_gram31_run0 : Option (Grid 12) := box11439_9_gram31_run0Rows.map Grid.ofRows
private theorem box11439_9_gram31_run0_eq : (box11439_9_gram30_left.bind (run row11439Orientation.signs 1 0x8753)) = box11439_9_gram31_run0 := by decide +kernel

private theorem box11439_9_gram31_run : box11439_9_gram30_left.bind (run row11439Orientation.signs 1 0x8753) = box11439_9_gram31_run0 :=
  box11439_9_gram31_run0_eq

private def box11439_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram31_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram31_left : Option (Grid 12) := box11439_9_gram31_leftRows.map Grid.ofRows
private theorem box11439_9_gram31_left_eq : splitChild? row11439Orientation.signs box11439_9_gram31_run0 0 0 0 5 (68367291040059) false = box11439_9_gram31_left := by decide +kernel

private def box11439_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram31_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram31_right : Option (Grid 12) := box11439_9_gram31_rightRows.map Grid.ofRows
private theorem box11439_9_gram31_right_eq : splitChild? row11439Orientation.signs box11439_9_gram31_run0 0 0 0 5 (68367291040059) true = box11439_9_gram31_right := by decide +kernel

private def box11439_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram31_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_9_gram32_run0 : Option (Grid 12) := box11439_9_gram32_run0Rows.map Grid.ofRows
private theorem box11439_9_gram32_run0_eq : (box11439_9_gram31_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_9_gram32_run0 := by decide +kernel

private theorem box11439_9_gram32_run : box11439_9_gram31_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_9_gram32_run0 :=
  box11439_9_gram32_run0_eq

def box11439_9_gram32 : Tree 12 := .close 3 0x312021505130
private theorem box11439_9_gram32_checked : box11439_9_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram32_run (by decide +kernel)

private def box11439_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram31_right.bind (run row11439Orientation.signs 4 0x2130321021505130))).map Grid.toRows)
private def box11439_9_gram33_run0 : Option (Grid 12) := box11439_9_gram33_run0Rows.map Grid.ofRows
private theorem box11439_9_gram33_run0_eq : (box11439_9_gram31_right.bind (run row11439Orientation.signs 4 0x2130321021505130)) = box11439_9_gram33_run0 := by decide +kernel

private theorem box11439_9_gram33_run : box11439_9_gram31_right.bind (run row11439Orientation.signs 4 0x2130321021505130) = box11439_9_gram33_run0 :=
  box11439_9_gram33_run0_eq

private def box11439_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram33_run0 0 0 3 10 (-184461637789601) false).map Grid.toRows)
private def box11439_9_gram33_left : Option (Grid 12) := box11439_9_gram33_leftRows.map Grid.ofRows
private theorem box11439_9_gram33_left_eq : splitChild? row11439Orientation.signs box11439_9_gram33_run0 0 0 3 10 (-184461637789601) false = box11439_9_gram33_left := by decide +kernel

private def box11439_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram33_run0 0 0 3 10 (-184461637789601) true).map Grid.toRows)
private def box11439_9_gram33_right : Option (Grid 12) := box11439_9_gram33_rightRows.map Grid.ofRows
private theorem box11439_9_gram33_right_eq : splitChild? row11439Orientation.signs box11439_9_gram33_run0 0 0 3 10 (-184461637789601) true = box11439_9_gram33_right := by decide +kernel

private def box11439_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram33_left.bind (run row11439Orientation.signs 6 0xa076a75353a885a787a3a753))).map Grid.toRows)
private def box11439_9_gram34_run0 : Option (Grid 12) := box11439_9_gram34_run0Rows.map Grid.ofRows
private theorem box11439_9_gram34_run0_eq : (box11439_9_gram33_left.bind (run row11439Orientation.signs 6 0xa076a75353a885a787a3a753)) = box11439_9_gram34_run0 := by decide +kernel

private theorem box11439_9_gram34_run : box11439_9_gram33_left.bind (run row11439Orientation.signs 6 0xa076a75353a885a787a3a753) = box11439_9_gram34_run0 :=
  box11439_9_gram34_run0_eq

def box11439_9_gram34 : Tree 12 := .close 6 0xa076a75353a885a787a3a753
private theorem box11439_9_gram34_checked : box11439_9_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram34_run (by decide +kernel)

private def box11439_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram33_right.bind (run row11439Orientation.signs 12 0xa7536072a27676a582a585a3708393a853a887a385a3a753))).map Grid.toRows)
private def box11439_9_gram35_run0 : Option (Grid 12) := box11439_9_gram35_run0Rows.map Grid.ofRows
private theorem box11439_9_gram35_run0_eq : (box11439_9_gram33_right.bind (run row11439Orientation.signs 12 0xa7536072a27676a582a585a3708393a853a887a385a3a753)) = box11439_9_gram35_run0 := by decide +kernel

private theorem box11439_9_gram35_run : box11439_9_gram33_right.bind (run row11439Orientation.signs 12 0xa7536072a27676a582a585a3708393a853a887a385a3a753) = box11439_9_gram35_run0 :=
  box11439_9_gram35_run0_eq

private def box11439_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram35_run0 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11439_9_gram35_left : Option (Grid 12) := box11439_9_gram35_leftRows.map Grid.ofRows
private theorem box11439_9_gram35_left_eq : splitChild? row11439Orientation.signs box11439_9_gram35_run0 0 0 0 5 (90892233129131) false = box11439_9_gram35_left := by decide +kernel

private def box11439_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram35_run0 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11439_9_gram35_right : Option (Grid 12) := box11439_9_gram35_rightRows.map Grid.ofRows
private theorem box11439_9_gram35_right_eq : splitChild? row11439Orientation.signs box11439_9_gram35_run0 0 0 0 5 (90892233129131) true = box11439_9_gram35_right := by decide +kernel

private def box11439_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram35_left.bind (run row11439Orientation.signs 32 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653425391436532643276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120))).map Grid.toRows)
private def box11439_9_gram36_run0 : Option (Grid 12) := box11439_9_gram36_run0Rows.map Grid.ofRows
private theorem box11439_9_gram36_run0_eq : (box11439_9_gram35_left.bind (run row11439Orientation.signs 32 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653425391436532643276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120)) = box11439_9_gram36_run0 := by decide +kernel

private def box11439_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram36_run0.bind (run row11439Orientation.signs 26 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653))).map Grid.toRows)
private def box11439_9_gram36_run32 : Option (Grid 12) := box11439_9_gram36_run32Rows.map Grid.ofRows
private theorem box11439_9_gram36_run32_eq : (box11439_9_gram36_run0.bind (run row11439Orientation.signs 26 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653)) = box11439_9_gram36_run32 := by decide +kernel

private theorem box11439_9_gram36_run : box11439_9_gram35_left.bind (run row11439Orientation.signs 58 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653425391436532643276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120) = box11439_9_gram36_run32 :=
  run_from_eq row11439Orientation.signs 32 26 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653425391436532643276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120 box11439_9_gram36_run0_eq (box11439_9_gram36_run32_eq)

def box11439_9_gram36 : Tree 12 := .close 58 0x216461546493429351839263425396436582938264328132613292418231432121305320321092b682a6b276638563a485a38653425391436532643276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120
private theorem box11439_9_gram36_checked : box11439_9_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram36_run (by decide +kernel)

private def box11439_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram35_right.bind (run row11439Orientation.signs 32 0x617276a1617276a1617276a12130321061a3a1838172617276a12130321061a3a1838172617276a140a18250213061a3a183a073807381727032827132508230213061203210a05221505130))).map Grid.toRows)
private def box11439_9_gram37_run0 : Option (Grid 12) := box11439_9_gram37_run0Rows.map Grid.ofRows
private theorem box11439_9_gram37_run0_eq : (box11439_9_gram35_right.bind (run row11439Orientation.signs 32 0x617276a1617276a1617276a12130321061a3a1838172617276a12130321061a3a1838172617276a140a18250213061a3a183a073807381727032827132508230213061203210a05221505130)) = box11439_9_gram37_run0 := by decide +kernel

private def box11439_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram37_run0.bind (run row11439Orientation.signs 6 0x617276a1617276a1617276a1))).map Grid.toRows)
private def box11439_9_gram37_run32 : Option (Grid 12) := box11439_9_gram37_run32Rows.map Grid.ofRows
private theorem box11439_9_gram37_run32_eq : (box11439_9_gram37_run0.bind (run row11439Orientation.signs 6 0x617276a1617276a1617276a1)) = box11439_9_gram37_run32 := by decide +kernel

private theorem box11439_9_gram37_run : box11439_9_gram35_right.bind (run row11439Orientation.signs 38 0x617276a1617276a1617276a12130321061a3a1838172617276a12130321061a3a1838172617276a140a18250213061a3a183a073807381727032827132508230213061203210a05221505130) = box11439_9_gram37_run32 :=
  run_from_eq row11439Orientation.signs 32 6 0x617276a1617276a1617276a12130321061a3a1838172617276a12130321061a3a1838172617276a140a18250213061a3a183a073807381727032827132508230213061203210a05221505130 box11439_9_gram37_run0_eq (box11439_9_gram37_run32_eq)

private def box11439_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram37_run32 0 0 3 5 (-47844028349787) false).map Grid.toRows)
private def box11439_9_gram37_left : Option (Grid 12) := box11439_9_gram37_leftRows.map Grid.ofRows
private theorem box11439_9_gram37_left_eq : splitChild? row11439Orientation.signs box11439_9_gram37_run32 0 0 3 5 (-47844028349787) false = box11439_9_gram37_left := by decide +kernel

private def box11439_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram37_run32 0 0 3 5 (-47844028349787) true).map Grid.toRows)
private def box11439_9_gram37_right : Option (Grid 12) := box11439_9_gram37_rightRows.map Grid.ofRows
private theorem box11439_9_gram37_right_eq : splitChild? row11439Orientation.signs box11439_9_gram37_run32 0 0 3 5 (-47844028349787) true = box11439_9_gram37_right := by decide +kernel

private def box11439_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram37_left.bind (run row11439Orientation.signs 32 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a0838653805265326432603240a14250215063a882a663a451838653a142643240a1432142502150213063a585a3a183518342536452653263a140a165714250325081505130))).map Grid.toRows)
private def box11439_9_gram38_run0 : Option (Grid 12) := box11439_9_gram38_run0Rows.map Grid.ofRows
private theorem box11439_9_gram38_run0_eq : (box11439_9_gram37_left.bind (run row11439Orientation.signs 32 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a0838653805265326432603240a14250215063a882a663a451838653a142643240a1432142502150213063a585a3a183518342536452653263a140a165714250325081505130)) = box11439_9_gram38_run0 := by decide +kernel

private def box11439_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram38_run0.bind (run row11439Orientation.signs 32 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a08386538052))).map Grid.toRows)
private def box11439_9_gram38_run32 : Option (Grid 12) := box11439_9_gram38_run32Rows.map Grid.ofRows
private theorem box11439_9_gram38_run32_eq : (box11439_9_gram38_run0.bind (run row11439Orientation.signs 32 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a08386538052)) = box11439_9_gram38_run32 := by decide +kernel

private def box11439_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram38_run32.bind (run row11439Orientation.signs 32 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a0834253924350828052))).map Grid.toRows)
private def box11439_9_gram38_run64 : Option (Grid 12) := box11439_9_gram38_run64Rows.map Grid.ofRows
private theorem box11439_9_gram38_run64_eq : (box11439_9_gram38_run32.bind (run row11439Orientation.signs 32 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a0834253924350828052)) = box11439_9_gram38_run64 := by decide +kernel

private def box11439_9_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram38_run64.bind (run row11439Orientation.signs 4 0x3194936491649154))).map Grid.toRows)
private def box11439_9_gram38_run96 : Option (Grid 12) := box11439_9_gram38_run96Rows.map Grid.ofRows
private theorem box11439_9_gram38_run96_eq : (box11439_9_gram38_run64.bind (run row11439Orientation.signs 4 0x3194936491649154)) = box11439_9_gram38_run96 := by decide +kernel

private theorem box11439_9_gram38_run : box11439_9_gram37_left.bind (run row11439Orientation.signs 100 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a0838653805265326432603240a14250215063a882a663a451838653a142643240a1432142502150213063a585a3a183518342536452653263a140a165714250325081505130) = box11439_9_gram38_run96 :=
  run_from_eq row11439Orientation.signs 32 68 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a0838653805265326432603240a14250215063a882a663a451838653a142643240a1432142502150213063a585a3a183518342536452653263a140a165714250325081505130 box11439_9_gram38_run0_eq (run_from_eq row11439Orientation.signs 32 36 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a08386538052 box11439_9_gram38_run32_eq (run_from_eq row11439Orientation.signs 32 4 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a0834253924350828052 box11439_9_gram38_run64_eq (box11439_9_gram38_run96_eq)))

def box11439_9_gram38 : Tree 12 := .close 100 0x31949364916491546154649351839563965364539543958265829382813263a18231432165a0615021308620852063206120321060a892b682a6b2762183a083425392435082805260529241432186a065a0825021308520321060a882a651832183a08386539143805260526532432165a0425021308520321063a860a882a663a4a0838653805265326432603240a14250215063a882a663a451838653a142643240a1432142502150213063a585a3a183518342536452653263a140a165714250325081505130
private theorem box11439_9_gram38_checked : box11439_9_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram38_run (by decide +kernel)

private def box11439_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram37_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_9_gram39_run0 : Option (Grid 12) := box11439_9_gram39_run0Rows.map Grid.ofRows
private theorem box11439_9_gram39_run0_eq : (box11439_9_gram37_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_9_gram39_run0 := by decide +kernel

private theorem box11439_9_gram39_run : box11439_9_gram37_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_9_gram39_run0 :=
  box11439_9_gram39_run0_eq

def box11439_9_gram39 : Tree 12 := .close 2 0xa076a753
private theorem box11439_9_gram39_checked : box11439_9_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram39_run (by decide +kernel)

def box11439_9_gram37 : Tree 12 := .split 38 0x617276a1617276a1617276a12130321061a3a1838172617276a12130321061a3a1838172617276a140a18250213061a3a183a073807381727032827132508230213061203210a05221505130 3 5 (-47844028349787) box11439_9_gram38 box11439_9_gram39
private theorem box11439_9_gram37_checked : box11439_9_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram37_run box11439_9_gram37_left_eq box11439_9_gram37_right_eq box11439_9_gram38_checked box11439_9_gram39_checked

def box11439_9_gram35 : Tree 12 := .split 12 0xa7536072a27676a582a585a3708393a853a887a385a3a753 0 5 (90892233129131) box11439_9_gram36 box11439_9_gram37
private theorem box11439_9_gram35_checked : box11439_9_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram35_run box11439_9_gram35_left_eq box11439_9_gram35_right_eq box11439_9_gram36_checked box11439_9_gram37_checked

def box11439_9_gram33 : Tree 12 := .split 4 0x2130321021505130 3 10 (-184461637789601) box11439_9_gram34 box11439_9_gram35
private theorem box11439_9_gram33_checked : box11439_9_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram33_run box11439_9_gram33_left_eq box11439_9_gram33_right_eq box11439_9_gram34_checked box11439_9_gram35_checked

def box11439_9_gram31 : Tree 12 := .split 1 0x8753 0 5 (68367291040059) box11439_9_gram32 box11439_9_gram33
private theorem box11439_9_gram31_checked : box11439_9_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram31_run box11439_9_gram31_left_eq box11439_9_gram31_right_eq box11439_9_gram32_checked box11439_9_gram33_checked

private def box11439_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram30_right.bind (run row11439Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box11439_9_gram40_run0 : Option (Grid 12) := box11439_9_gram40_run0Rows.map Grid.ofRows
private theorem box11439_9_gram40_run0_eq : (box11439_9_gram30_right.bind (run row11439Orientation.signs 1 0x87a3)) = box11439_9_gram40_run0 := by decide +kernel

private theorem box11439_9_gram40_run : box11439_9_gram30_right.bind (run row11439Orientation.signs 1 0x87a3) = box11439_9_gram40_run0 :=
  box11439_9_gram40_run0_eq

private def box11439_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram40_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram40_left : Option (Grid 12) := box11439_9_gram40_leftRows.map Grid.ofRows
private theorem box11439_9_gram40_left_eq : splitChild? row11439Orientation.signs box11439_9_gram40_run0 0 0 0 5 (68367291040059) false = box11439_9_gram40_left := by decide +kernel

private def box11439_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram40_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram40_right : Option (Grid 12) := box11439_9_gram40_rightRows.map Grid.ofRows
private theorem box11439_9_gram40_right_eq : splitChild? row11439Orientation.signs box11439_9_gram40_run0 0 0 0 5 (68367291040059) true = box11439_9_gram40_right := by decide +kernel

private def box11439_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram40_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_9_gram41_run0 : Option (Grid 12) := box11439_9_gram41_run0Rows.map Grid.ofRows
private theorem box11439_9_gram41_run0_eq : (box11439_9_gram40_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_9_gram41_run0 := by decide +kernel

private theorem box11439_9_gram41_run : box11439_9_gram40_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_9_gram41_run0 :=
  box11439_9_gram41_run0_eq

def box11439_9_gram41 : Tree 12 := .close 3 0x312021505130
private theorem box11439_9_gram41_checked : box11439_9_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram41_run (by decide +kernel)

private def box11439_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram40_right.bind (run row11439Orientation.signs 9 0x823021303210213032102130321021505130))).map Grid.toRows)
private def box11439_9_gram42_run0 : Option (Grid 12) := box11439_9_gram42_run0Rows.map Grid.ofRows
private theorem box11439_9_gram42_run0_eq : (box11439_9_gram40_right.bind (run row11439Orientation.signs 9 0x823021303210213032102130321021505130)) = box11439_9_gram42_run0 := by decide +kernel

private theorem box11439_9_gram42_run : box11439_9_gram40_right.bind (run row11439Orientation.signs 9 0x823021303210213032102130321021505130) = box11439_9_gram42_run0 :=
  box11439_9_gram42_run0_eq

private def box11439_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram42_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram42_left : Option (Grid 12) := box11439_9_gram42_leftRows.map Grid.ofRows
private theorem box11439_9_gram42_left_eq : splitChild? row11439Orientation.signs box11439_9_gram42_run0 0 0 3 5 (-46338011280155) false = box11439_9_gram42_left := by decide +kernel

private def box11439_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram42_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram42_right : Option (Grid 12) := box11439_9_gram42_rightRows.map Grid.ofRows
private theorem box11439_9_gram42_right_eq : splitChild? row11439Orientation.signs box11439_9_gram42_run0 0 0 3 5 (-46338011280155) true = box11439_9_gram42_right := by decide +kernel

private def box11439_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram42_left.bind (run row11439Orientation.signs 1 0x8753))).map Grid.toRows)
private def box11439_9_gram43_run0 : Option (Grid 12) := box11439_9_gram43_run0Rows.map Grid.ofRows
private theorem box11439_9_gram43_run0_eq : (box11439_9_gram42_left.bind (run row11439Orientation.signs 1 0x8753)) = box11439_9_gram43_run0 := by decide +kernel

private theorem box11439_9_gram43_run : box11439_9_gram42_left.bind (run row11439Orientation.signs 1 0x8753) = box11439_9_gram43_run0 :=
  box11439_9_gram43_run0_eq

private def box11439_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram43_run0 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box11439_9_gram43_left : Option (Grid 12) := box11439_9_gram43_leftRows.map Grid.ofRows
private theorem box11439_9_gram43_left_eq : splitChild? row11439Orientation.signs box11439_9_gram43_run0 0 0 3 10 (-138420428953119) false = box11439_9_gram43_left := by decide +kernel

private def box11439_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram43_run0 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box11439_9_gram43_right : Option (Grid 12) := box11439_9_gram43_rightRows.map Grid.ofRows
private theorem box11439_9_gram43_right_eq : splitChild? row11439Orientation.signs box11439_9_gram43_run0 0 0 3 10 (-138420428953119) true = box11439_9_gram43_right := by decide +kernel

private def box11439_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram43_left.bind (run row11439Orientation.signs 32 0x645265324210321063a540a121303210a07365a221303210a253a0527032a27121503210a183518381722150823021303210518381722150518370838753817282a587a385a3a753))).map Grid.toRows)
private def box11439_9_gram44_run0 : Option (Grid 12) := box11439_9_gram44_run0Rows.map Grid.ofRows
private theorem box11439_9_gram44_run0_eq : (box11439_9_gram43_left.bind (run row11439Orientation.signs 32 0x645265324210321063a540a121303210a07365a221303210a253a0527032a27121503210a183518381722150823021303210518381722150518370838753817282a587a385a3a753)) = box11439_9_gram44_run0 := by decide +kernel

private def box11439_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram44_run0.bind (run row11439Orientation.signs 4 0x6452653242103210))).map Grid.toRows)
private def box11439_9_gram44_run32 : Option (Grid 12) := box11439_9_gram44_run32Rows.map Grid.ofRows
private theorem box11439_9_gram44_run32_eq : (box11439_9_gram44_run0.bind (run row11439Orientation.signs 4 0x6452653242103210)) = box11439_9_gram44_run32 := by decide +kernel

private theorem box11439_9_gram44_run : box11439_9_gram43_left.bind (run row11439Orientation.signs 36 0x645265324210321063a540a121303210a07365a221303210a253a0527032a27121503210a183518381722150823021303210518381722150518370838753817282a587a385a3a753) = box11439_9_gram44_run32 :=
  run_from_eq row11439Orientation.signs 32 4 0x645265324210321063a540a121303210a07365a221303210a253a0527032a27121503210a183518381722150823021303210518381722150518370838753817282a587a385a3a753 box11439_9_gram44_run0_eq (box11439_9_gram44_run32_eq)

private def box11439_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram44_run32 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11439_9_gram44_left : Option (Grid 12) := box11439_9_gram44_leftRows.map Grid.ofRows
private theorem box11439_9_gram44_left_eq : splitChild? row11439Orientation.signs box11439_9_gram44_run32 0 0 0 5 (90892233129131) false = box11439_9_gram44_left := by decide +kernel

private def box11439_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram44_run32 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11439_9_gram44_right : Option (Grid 12) := box11439_9_gram44_rightRows.map Grid.ofRows
private theorem box11439_9_gram44_right_eq : splitChild? row11439Orientation.signs box11439_9_gram44_run32 0 0 0 5 (90892233129131) true = box11439_9_gram44_right := by decide +kernel

private def box11439_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram44_left.bind (run row11439Orientation.signs 9 0x52a1a251a150512021303210a05321505130))).map Grid.toRows)
private def box11439_9_gram45_run0 : Option (Grid 12) := box11439_9_gram45_run0Rows.map Grid.ofRows
private theorem box11439_9_gram45_run0_eq : (box11439_9_gram44_left.bind (run row11439Orientation.signs 9 0x52a1a251a150512021303210a05321505130)) = box11439_9_gram45_run0 := by decide +kernel

private theorem box11439_9_gram45_run : box11439_9_gram44_left.bind (run row11439Orientation.signs 9 0x52a1a251a150512021303210a05321505130) = box11439_9_gram45_run0 :=
  box11439_9_gram45_run0_eq

def box11439_9_gram45 : Tree 12 := .close 9 0x52a1a251a150512021303210a05321505130
private theorem box11439_9_gram45_checked : box11439_9_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram45_run (by decide +kernel)

private def box11439_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram44_right.bind (run row11439Orientation.signs 23 0x805282a686a08652605265a0825060a882a6865380536532603285a063a4a0538053a043a0526432432142503250))).map Grid.toRows)
private def box11439_9_gram46_run0 : Option (Grid 12) := box11439_9_gram46_run0Rows.map Grid.ofRows
private theorem box11439_9_gram46_run0_eq : (box11439_9_gram44_right.bind (run row11439Orientation.signs 23 0x805282a686a08652605265a0825060a882a6865380536532603285a063a4a0538053a043a0526432432142503250)) = box11439_9_gram46_run0 := by decide +kernel

private theorem box11439_9_gram46_run : box11439_9_gram44_right.bind (run row11439Orientation.signs 23 0x805282a686a08652605265a0825060a882a6865380536532603285a063a4a0538053a043a0526432432142503250) = box11439_9_gram46_run0 :=
  box11439_9_gram46_run0_eq

def box11439_9_gram46 : Tree 12 := .close 23 0x805282a686a08652605265a0825060a882a6865380536532603285a063a4a0538053a043a0526432432142503250
private theorem box11439_9_gram46_checked : box11439_9_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram46_run (by decide +kernel)

def box11439_9_gram44 : Tree 12 := .split 36 0x645265324210321063a540a121303210a07365a221303210a253a0527032a27121503210a183518381722150823021303210518381722150518370838753817282a587a385a3a753 0 5 (90892233129131) box11439_9_gram45 box11439_9_gram46
private theorem box11439_9_gram44_checked : box11439_9_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram44_run box11439_9_gram44_left_eq box11439_9_gram44_right_eq box11439_9_gram45_checked box11439_9_gram46_checked

private def box11439_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram43_right.bind (run row11439Orientation.signs 23 0x312032a5a253a27121503210a18351838172215082302130321051838172215051838753817282a587a385a3a753))).map Grid.toRows)
private def box11439_9_gram47_run0 : Option (Grid 12) := box11439_9_gram47_run0Rows.map Grid.ofRows
private theorem box11439_9_gram47_run0_eq : (box11439_9_gram43_right.bind (run row11439Orientation.signs 23 0x312032a5a253a27121503210a18351838172215082302130321051838172215051838753817282a587a385a3a753)) = box11439_9_gram47_run0 := by decide +kernel

private theorem box11439_9_gram47_run : box11439_9_gram43_right.bind (run row11439Orientation.signs 23 0x312032a5a253a27121503210a18351838172215082302130321051838172215051838753817282a587a385a3a753) = box11439_9_gram47_run0 :=
  box11439_9_gram47_run0_eq

def box11439_9_gram47 : Tree 12 := .close 23 0x312032a5a253a27121503210a18351838172215082302130321051838172215051838753817282a587a385a3a753
private theorem box11439_9_gram47_checked : box11439_9_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram47_run (by decide +kernel)

def box11439_9_gram43 : Tree 12 := .split 1 0x8753 3 10 (-138420428953119) box11439_9_gram44 box11439_9_gram47
private theorem box11439_9_gram43_checked : box11439_9_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram43_run box11439_9_gram43_left_eq box11439_9_gram43_right_eq box11439_9_gram44_checked box11439_9_gram47_checked

private def box11439_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram42_right.bind (run row11439Orientation.signs 32 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a58653425365324031432163a56375425364526532432121304320321063a5637565a2a152a05242514051213051203210a25321303210a27676a585a3a753875321505130))).map Grid.toRows)
private def box11439_9_gram48_run0 : Option (Grid 12) := box11439_9_gram48_run0Rows.map Grid.ofRows
private theorem box11439_9_gram48_run0_eq : (box11439_9_gram42_right.bind (run row11439Orientation.signs 32 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a58653425365324031432163a56375425364526532432121304320321063a5637565a2a152a05242514051213051203210a25321303210a27676a585a3a753875321505130)) = box11439_9_gram48_run0 := by decide +kernel

private def box11439_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram48_run0.bind (run row11439Orientation.signs 32 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a586534253))).map Grid.toRows)
private def box11439_9_gram48_run32 : Option (Grid 12) := box11439_9_gram48_run32Rows.map Grid.ofRows
private theorem box11439_9_gram48_run32_eq : (box11439_9_gram48_run0.bind (run row11439Orientation.signs 32 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a586534253)) = box11439_9_gram48_run32 := by decide +kernel

private def box11439_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram48_run32.bind (run row11439Orientation.signs 9 0x63a863a58653a2538172a142653263a882a6))).map Grid.toRows)
private def box11439_9_gram48_run64 : Option (Grid 12) := box11439_9_gram48_run64Rows.map Grid.ofRows
private theorem box11439_9_gram48_run64_eq : (box11439_9_gram48_run32.bind (run row11439Orientation.signs 9 0x63a863a58653a2538172a142653263a882a6)) = box11439_9_gram48_run64 := by decide +kernel

private theorem box11439_9_gram48_run : box11439_9_gram42_right.bind (run row11439Orientation.signs 73 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a58653425365324031432163a56375425364526532432121304320321063a5637565a2a152a05242514051213051203210a25321303210a27676a585a3a753875321505130) = box11439_9_gram48_run64 :=
  run_from_eq row11439Orientation.signs 32 41 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a58653425365324031432163a56375425364526532432121304320321063a5637565a2a152a05242514051213051203210a25321303210a27676a585a3a753875321505130 box11439_9_gram48_run0_eq (run_from_eq row11439Orientation.signs 32 9 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a586534253 box11439_9_gram48_run32_eq (box11439_9_gram48_run64_eq))

private def box11439_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram48_run64 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box11439_9_gram48_left : Option (Grid 12) := box11439_9_gram48_leftRows.map Grid.ofRows
private theorem box11439_9_gram48_left_eq : splitChild? row11439Orientation.signs box11439_9_gram48_run64 0 0 3 10 (-138420428953119) false = box11439_9_gram48_left := by decide +kernel

private def box11439_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram48_run64 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box11439_9_gram48_right : Option (Grid 12) := box11439_9_gram48_rightRows.map Grid.ofRows
private theorem box11439_9_gram48_right_eq : splitChild? row11439Orientation.signs box11439_9_gram48_run64 0 0 3 10 (-138420428953119) true = box11439_9_gram48_right := by decide +kernel

private def box11439_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram48_left.bind (run row11439Orientation.signs 32 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321215096ba63a882a6ba76b27663a565a351838653825342536172653276a19241432193a863a863a587a385a361a3a183a7538653425391436172653276a161a0))).map Grid.toRows)
private def box11439_9_gram49_run0 : Option (Grid 12) := box11439_9_gram49_run0Rows.map Grid.ofRows
private theorem box11439_9_gram49_run0_eq : (box11439_9_gram48_left.bind (run row11439Orientation.signs 32 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321215096ba63a882a6ba76b27663a565a351838653825342536172653276a19241432193a863a863a587a385a361a3a183a7538653425391436172653276a161a0)) = box11439_9_gram49_run0 := by decide +kernel

private def box11439_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram49_run0.bind (run row11439Orientation.signs 32 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321))).map Grid.toRows)
private def box11439_9_gram49_run32 : Option (Grid 12) := box11439_9_gram49_run32Rows.map Grid.ofRows
private theorem box11439_9_gram49_run32_eq : (box11439_9_gram49_run0.bind (run row11439Orientation.signs 32 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321)) = box11439_9_gram49_run32 := by decide +kernel

private def box11439_9_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram49_run32.bind (run row11439Orientation.signs 8 0x21646154649342935183926396536453))).map Grid.toRows)
private def box11439_9_gram49_run64 : Option (Grid 12) := box11439_9_gram49_run64Rows.map Grid.ofRows
private theorem box11439_9_gram49_run64_eq : (box11439_9_gram49_run32.bind (run row11439Orientation.signs 8 0x21646154649342935183926396536453)) = box11439_9_gram49_run64 := by decide +kernel

private theorem box11439_9_gram49_run : box11439_9_gram48_left.bind (run row11439Orientation.signs 72 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321215096ba63a882a6ba76b27663a565a351838653825342536172653276a19241432193a863a863a587a385a361a3a183a7538653425391436172653276a161a0) = box11439_9_gram49_run64 :=
  run_from_eq row11439Orientation.signs 32 40 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321215096ba63a882a6ba76b27663a565a351838653825342536172653276a19241432193a863a863a587a385a361a3a183a7538653425391436172653276a161a0 box11439_9_gram49_run0_eq (run_from_eq row11439Orientation.signs 32 8 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321 box11439_9_gram49_run32_eq (box11439_9_gram49_run64_eq))

def box11439_9_gram49 : Tree 12 := .close 72 0x2164615464934293518392639653645342539543938261728532653276a182314321215051302130321063a892b682a663a5b2a465a361a371832183865342539243b4a2508261726532813276a14321215096ba63a882a6ba76b27663a565a351838653825342536172653276a19241432193a863a863a587a385a361a3a183a7538653425391436172653276a161a0
private theorem box11439_9_gram49_checked : box11439_9_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram49_run (by decide +kernel)

private def box11439_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram48_right.bind (run row11439Orientation.signs 6 0x10a3a043a14242a140a1a130))).map Grid.toRows)
private def box11439_9_gram50_run0 : Option (Grid 12) := box11439_9_gram50_run0Rows.map Grid.ofRows
private theorem box11439_9_gram50_run0_eq : (box11439_9_gram48_right.bind (run row11439Orientation.signs 6 0x10a3a043a14242a140a1a130)) = box11439_9_gram50_run0 := by decide +kernel

private theorem box11439_9_gram50_run : box11439_9_gram48_right.bind (run row11439Orientation.signs 6 0x10a3a043a14242a140a1a130) = box11439_9_gram50_run0 :=
  box11439_9_gram50_run0_eq

def box11439_9_gram50 : Tree 12 := .close 6 0x10a3a043a14242a140a1a130
private theorem box11439_9_gram50_checked : box11439_9_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram50_run (by decide +kernel)

def box11439_9_gram48 : Tree 12 := .split 73 0x63a863a58653a2538172a142653263a882a663a5a18386536532321063a863a48653817265326432432185a021306120321063a860a882a663a586534253a053a043653243212130321063a863a58653425365324031432163a56375425364526532432121304320321063a5637565a2a152a05242514051213051203210a25321303210a27676a585a3a753875321505130 3 10 (-138420428953119) box11439_9_gram49 box11439_9_gram50
private theorem box11439_9_gram48_checked : box11439_9_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram48_run box11439_9_gram48_left_eq box11439_9_gram48_right_eq box11439_9_gram49_checked box11439_9_gram50_checked

def box11439_9_gram42 : Tree 12 := .split 9 0x823021303210213032102130321021505130 3 5 (-46338011280155) box11439_9_gram43 box11439_9_gram48
private theorem box11439_9_gram42_checked : box11439_9_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram42_run box11439_9_gram42_left_eq box11439_9_gram42_right_eq box11439_9_gram43_checked box11439_9_gram48_checked

def box11439_9_gram40 : Tree 12 := .split 1 0x87a3 0 5 (68367291040059) box11439_9_gram41 box11439_9_gram42
private theorem box11439_9_gram40_checked : box11439_9_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram40_run box11439_9_gram40_left_eq box11439_9_gram40_right_eq box11439_9_gram41_checked box11439_9_gram42_checked

def box11439_9_gram30 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box11439_9_gram31 box11439_9_gram40
theorem box11439_9_gram30_checked : box11439_9_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram30_run box11439_9_gram30_left_eq box11439_9_gram30_right_eq box11439_9_gram31_checked box11439_9_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
