module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

/-! # Gram checks for row 11439 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_7_gram36_run : box11439_7_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram14_right

private def box11439_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram14_right 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box11439_7_gram36_left : Option (Grid 12) := box11439_7_gram36_leftRows.map Grid.ofRows
private theorem box11439_7_gram36_left_eq : splitChild? row11439Orientation.signs box11439_7_gram14_right 0 0 3 10 (-160344178163677) false = box11439_7_gram36_left := by decide +kernel

private def box11439_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram14_right 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box11439_7_gram36_right : Option (Grid 12) := box11439_7_gram36_rightRows.map Grid.ofRows
private theorem box11439_7_gram36_right_eq : splitChild? row11439Orientation.signs box11439_7_gram14_right 0 0 3 10 (-160344178163677) true = box11439_7_gram36_right := by decide +kernel

private def box11439_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram36_left.bind (run row11439Orientation.signs 1 0x8753))).map Grid.toRows)
private def box11439_7_gram37_run0 : Option (Grid 12) := box11439_7_gram37_run0Rows.map Grid.ofRows
private theorem box11439_7_gram37_run0_eq : (box11439_7_gram36_left.bind (run row11439Orientation.signs 1 0x8753)) = box11439_7_gram37_run0 := by decide +kernel

private theorem box11439_7_gram37_run : box11439_7_gram36_left.bind (run row11439Orientation.signs 1 0x8753) = box11439_7_gram37_run0 :=
  box11439_7_gram37_run0_eq

private def box11439_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram37_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram37_left : Option (Grid 12) := box11439_7_gram37_leftRows.map Grid.ofRows
private theorem box11439_7_gram37_left_eq : splitChild? row11439Orientation.signs box11439_7_gram37_run0 0 0 0 5 (67167443027604) false = box11439_7_gram37_left := by decide +kernel

private def box11439_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram37_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram37_right : Option (Grid 12) := box11439_7_gram37_rightRows.map Grid.ofRows
private theorem box11439_7_gram37_right_eq : splitChild? row11439Orientation.signs box11439_7_gram37_run0 0 0 0 5 (67167443027604) true = box11439_7_gram37_right := by decide +kernel

private def box11439_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram37_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_7_gram38_run0 : Option (Grid 12) := box11439_7_gram38_run0Rows.map Grid.ofRows
private theorem box11439_7_gram38_run0_eq : (box11439_7_gram37_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_7_gram38_run0 := by decide +kernel

private theorem box11439_7_gram38_run : box11439_7_gram37_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_7_gram38_run0 :=
  box11439_7_gram38_run0_eq

def box11439_7_gram38 : Tree 12 := .close 3 0x312021505130
private theorem box11439_7_gram38_checked : box11439_7_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram38_run (by decide +kernel)

private def box11439_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram37_right.bind (run row11439Orientation.signs 7 0x8230213032102130321021505130))).map Grid.toRows)
private def box11439_7_gram39_run0 : Option (Grid 12) := box11439_7_gram39_run0Rows.map Grid.ofRows
private theorem box11439_7_gram39_run0_eq : (box11439_7_gram37_right.bind (run row11439Orientation.signs 7 0x8230213032102130321021505130)) = box11439_7_gram39_run0 := by decide +kernel

private theorem box11439_7_gram39_run : box11439_7_gram37_right.bind (run row11439Orientation.signs 7 0x8230213032102130321021505130) = box11439_7_gram39_run0 :=
  box11439_7_gram39_run0_eq

private def box11439_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram39_run0 0 0 3 10 (-183543774278827) false).map Grid.toRows)
private def box11439_7_gram39_left : Option (Grid 12) := box11439_7_gram39_leftRows.map Grid.ofRows
private theorem box11439_7_gram39_left_eq : splitChild? row11439Orientation.signs box11439_7_gram39_run0 0 0 3 10 (-183543774278827) false = box11439_7_gram39_left := by decide +kernel

private def box11439_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram39_run0 0 0 3 10 (-183543774278827) true).map Grid.toRows)
private def box11439_7_gram39_right : Option (Grid 12) := box11439_7_gram39_rightRows.map Grid.ofRows
private theorem box11439_7_gram39_right_eq : splitChild? row11439Orientation.signs box11439_7_gram39_run0 0 0 3 10 (-183543774278827) true = box11439_7_gram39_right := by decide +kernel

private def box11439_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram39_left.bind (run row11439Orientation.signs 12 0xa076a75353a8a38585a353a8a38585a353a885a787a3a753))).map Grid.toRows)
private def box11439_7_gram40_run0 : Option (Grid 12) := box11439_7_gram40_run0Rows.map Grid.ofRows
private theorem box11439_7_gram40_run0_eq : (box11439_7_gram39_left.bind (run row11439Orientation.signs 12 0xa076a75353a8a38585a353a8a38585a353a885a787a3a753)) = box11439_7_gram40_run0 := by decide +kernel

private theorem box11439_7_gram40_run : box11439_7_gram39_left.bind (run row11439Orientation.signs 12 0xa076a75353a8a38585a353a8a38585a353a885a787a3a753) = box11439_7_gram40_run0 :=
  box11439_7_gram40_run0_eq

def box11439_7_gram40 : Tree 12 := .close 12 0xa076a75353a8a38585a353a8a38585a353a885a787a3a753
private theorem box11439_7_gram40_checked : box11439_7_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram40_run (by decide +kernel)

private def box11439_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram39_right.bind (run row11439Orientation.signs 26 0x8271215082302130321061a3a183518381722130321082a585a3215051838172607253a882a585a37083875353a887a385a3a753))).map Grid.toRows)
private def box11439_7_gram41_run0 : Option (Grid 12) := box11439_7_gram41_run0Rows.map Grid.ofRows
private theorem box11439_7_gram41_run0_eq : (box11439_7_gram39_right.bind (run row11439Orientation.signs 26 0x8271215082302130321061a3a183518381722130321082a585a3215051838172607253a882a585a37083875353a887a385a3a753)) = box11439_7_gram41_run0 := by decide +kernel

private theorem box11439_7_gram41_run : box11439_7_gram39_right.bind (run row11439Orientation.signs 26 0x8271215082302130321061a3a183518381722130321082a585a3215051838172607253a882a585a37083875353a887a385a3a753) = box11439_7_gram41_run0 :=
  box11439_7_gram41_run0_eq

private def box11439_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram41_run0 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11439_7_gram41_left : Option (Grid 12) := box11439_7_gram41_leftRows.map Grid.ofRows
private theorem box11439_7_gram41_left_eq : splitChild? row11439Orientation.signs box11439_7_gram41_run0 0 0 0 5 (90177863805016) false = box11439_7_gram41_left := by decide +kernel

private def box11439_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram41_run0 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11439_7_gram41_right : Option (Grid 12) := box11439_7_gram41_rightRows.map Grid.ofRows
private theorem box11439_7_gram41_right_eq : splitChild? row11439Orientation.signs box11439_7_gram41_run0 0 0 0 5 (90177863805016) true = box11439_7_gram41_right := by decide +kernel

private def box11439_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram41_left.bind (run row11439Orientation.signs 32 0x82a686a2867276a1a2518231a1507230713021305120321082a585a3a753a253a053705361727132703276a1213053203210a183a0736172a052703276a1a2718150215051302130612051203210))).map Grid.toRows)
private def box11439_7_gram42_run0 : Option (Grid 12) := box11439_7_gram42_run0Rows.map Grid.ofRows
private theorem box11439_7_gram42_run0_eq : (box11439_7_gram41_left.bind (run row11439Orientation.signs 32 0x82a686a2867276a1a2518231a1507230713021305120321082a585a3a753a253a053705361727132703276a1213053203210a183a0736172a052703276a1a2718150215051302130612051203210)) = box11439_7_gram42_run0 := by decide +kernel

private def box11439_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram42_run0.bind (run row11439Orientation.signs 7 0x82a686a2867276a1a2518231a150))).map Grid.toRows)
private def box11439_7_gram42_run32 : Option (Grid 12) := box11439_7_gram42_run32Rows.map Grid.ofRows
private theorem box11439_7_gram42_run32_eq : (box11439_7_gram42_run0.bind (run row11439Orientation.signs 7 0x82a686a2867276a1a2518231a150)) = box11439_7_gram42_run32 := by decide +kernel

private theorem box11439_7_gram42_run : box11439_7_gram41_left.bind (run row11439Orientation.signs 39 0x82a686a2867276a1a2518231a1507230713021305120321082a585a3a753a253a053705361727132703276a1213053203210a183a0736172a052703276a1a2718150215051302130612051203210) = box11439_7_gram42_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0x82a686a2867276a1a2518231a1507230713021305120321082a585a3a753a253a053705361727132703276a1213053203210a183a0736172a052703276a1a2718150215051302130612051203210 box11439_7_gram42_run0_eq (box11439_7_gram42_run32_eq)

def box11439_7_gram42 : Tree 12 := .close 39 0x82a686a2867276a1a2518231a1507230713021305120321082a585a3a753a253a053705361727132703276a1213053203210a183a0736172a052703276a1a2718150215051302130612051203210
private theorem box11439_7_gram42_checked : box11439_7_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram42_run (by decide +kernel)

private def box11439_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram41_right.bind (run row11439Orientation.signs 32 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a464326452653263a16571432182504250213051203210617276a140a121303210a0736172703276a161a3a1838172617276a121306120a052a271325021505130))).map Grid.toRows)
private def box11439_7_gram43_run0 : Option (Grid 12) := box11439_7_gram43_run0Rows.map Grid.ofRows
private theorem box11439_7_gram43_run0_eq : (box11439_7_gram41_right.bind (run row11439Orientation.signs 32 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a464326452653263a16571432182504250213051203210617276a140a121303210a0736172703276a161a3a1838172617276a121306120a052a271325021505130)) = box11439_7_gram43_run0 := by decide +kernel

private def box11439_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram43_run0.bind (run row11439Orientation.signs 32 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a4))).map Grid.toRows)
private def box11439_7_gram43_run32 : Option (Grid 12) := box11439_7_gram43_run32Rows.map Grid.ofRows
private theorem box11439_7_gram43_run32_eq : (box11439_7_gram43_run0.bind (run row11439Orientation.signs 32 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a4)) = box11439_7_gram43_run32 := by decide +kernel

private def box11439_7_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram43_run32.bind (run row11439Orientation.signs 4 0x80a6a0866085a083))).map Grid.toRows)
private def box11439_7_gram43_run64 : Option (Grid 12) := box11439_7_gram43_run64Rows.map Grid.ofRows
private theorem box11439_7_gram43_run64_eq : (box11439_7_gram43_run32.bind (run row11439Orientation.signs 4 0x80a6a0866085a083)) = box11439_7_gram43_run64 := by decide +kernel

private theorem box11439_7_gram43_run : box11439_7_gram41_right.bind (run row11439Orientation.signs 68 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a464326452653263a16571432182504250213051203210617276a140a121303210a0736172703276a161a3a1838172617276a121306120a052a271325021505130) = box11439_7_gram43_run64 :=
  run_from_eq row11439Orientation.signs 32 36 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a464326452653263a16571432182504250213051203210617276a140a121303210a0736172703276a161a3a1838172617276a121306120a052a271325021505130 box11439_7_gram43_run0_eq (run_from_eq row11439Orientation.signs 32 4 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a4 box11439_7_gram43_run32_eq (box11439_7_gram43_run64_eq))

def box11439_7_gram43 : Tree 12 := .close 68 0x80a6a0866085a08350828052605286a065a08520652060a882a6a08386528052605265a08250852060a882a6a0838653805265328520321063a882a663a4807386536432603263a464326452653263a16571432182504250213051203210617276a140a121303210a0736172703276a161a3a1838172617276a121306120a052a271325021505130
private theorem box11439_7_gram43_checked : box11439_7_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram43_run (by decide +kernel)

def box11439_7_gram41 : Tree 12 := .split 26 0x8271215082302130321061a3a183518381722130321082a585a3215051838172607253a882a585a37083875353a887a385a3a753 0 5 (90177863805016) box11439_7_gram42 box11439_7_gram43
private theorem box11439_7_gram41_checked : box11439_7_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram41_run box11439_7_gram41_left_eq box11439_7_gram41_right_eq box11439_7_gram42_checked box11439_7_gram43_checked

def box11439_7_gram39 : Tree 12 := .split 7 0x8230213032102130321021505130 3 10 (-183543774278827) box11439_7_gram40 box11439_7_gram41
private theorem box11439_7_gram39_checked : box11439_7_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram39_run box11439_7_gram39_left_eq box11439_7_gram39_right_eq box11439_7_gram40_checked box11439_7_gram41_checked

def box11439_7_gram37 : Tree 12 := .split 1 0x8753 0 5 (67167443027604) box11439_7_gram38 box11439_7_gram39
private theorem box11439_7_gram37_checked : box11439_7_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram37_run box11439_7_gram37_left_eq box11439_7_gram37_right_eq box11439_7_gram38_checked box11439_7_gram39_checked

private theorem box11439_7_gram44_run : box11439_7_gram36_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram36_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram36_right

private def box11439_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram36_right 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram44_left : Option (Grid 12) := box11439_7_gram44_leftRows.map Grid.ofRows
private theorem box11439_7_gram44_left_eq : splitChild? row11439Orientation.signs box11439_7_gram36_right 0 0 0 5 (67167443027604) false = box11439_7_gram44_left := by decide +kernel

private def box11439_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram36_right 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram44_right : Option (Grid 12) := box11439_7_gram44_rightRows.map Grid.ofRows
private theorem box11439_7_gram44_right_eq : splitChild? row11439Orientation.signs box11439_7_gram36_right 0 0 0 5 (67167443027604) true = box11439_7_gram44_right := by decide +kernel

private def box11439_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram44_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_7_gram45_run0 : Option (Grid 12) := box11439_7_gram45_run0Rows.map Grid.ofRows
private theorem box11439_7_gram45_run0_eq : (box11439_7_gram44_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_7_gram45_run0 := by decide +kernel

private theorem box11439_7_gram45_run : box11439_7_gram44_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_7_gram45_run0 :=
  box11439_7_gram45_run0_eq

def box11439_7_gram45 : Tree 12 := .close 3 0x312021505130
private theorem box11439_7_gram45_checked : box11439_7_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram45_run (by decide +kernel)

private def box11439_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram44_right.bind (run row11439Orientation.signs 7 0x2130823032102130321021505130))).map Grid.toRows)
private def box11439_7_gram46_run0 : Option (Grid 12) := box11439_7_gram46_run0Rows.map Grid.ofRows
private theorem box11439_7_gram46_run0_eq : (box11439_7_gram44_right.bind (run row11439Orientation.signs 7 0x2130823032102130321021505130)) = box11439_7_gram46_run0 := by decide +kernel

private theorem box11439_7_gram46_run : box11439_7_gram44_right.bind (run row11439Orientation.signs 7 0x2130823032102130321021505130) = box11439_7_gram46_run0 :=
  box11439_7_gram46_run0_eq

private def box11439_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram46_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram46_left : Option (Grid 12) := box11439_7_gram46_leftRows.map Grid.ofRows
private theorem box11439_7_gram46_left_eq : splitChild? row11439Orientation.signs box11439_7_gram46_run0 0 0 3 5 (-44346197587930) false = box11439_7_gram46_left := by decide +kernel

private def box11439_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram46_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram46_right : Option (Grid 12) := box11439_7_gram46_rightRows.map Grid.ofRows
private theorem box11439_7_gram46_right_eq : splitChild? row11439Orientation.signs box11439_7_gram46_run0 0 0 3 5 (-44346197587930) true = box11439_7_gram46_right := by decide +kernel

private theorem box11439_7_gram47_run : box11439_7_gram46_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram46_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram46_left

private def box11439_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram46_left 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box11439_7_gram47_left : Option (Grid 12) := box11439_7_gram47_leftRows.map Grid.ofRows
private theorem box11439_7_gram47_left_eq : splitChild? row11439Orientation.signs box11439_7_gram46_left 0 0 3 10 (-137144582048528) false = box11439_7_gram47_left := by decide +kernel

private def box11439_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram46_left 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box11439_7_gram47_right : Option (Grid 12) := box11439_7_gram47_rightRows.map Grid.ofRows
private theorem box11439_7_gram47_right_eq : splitChild? row11439Orientation.signs box11439_7_gram46_left 0 0 3 10 (-137144582048528) true = box11439_7_gram47_right := by decide +kernel

private def box11439_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram47_left.bind (run row11439Orientation.signs 32 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321645265324210321063a565a240a121303210a183a073a25342538172a0527032a271215021303210a183518381722150518370838753817282a587a385a3a753))).map Grid.toRows)
private def box11439_7_gram48_run0 : Option (Grid 12) := box11439_7_gram48_run0Rows.map Grid.ofRows
private theorem box11439_7_gram48_run0_eq : (box11439_7_gram47_left.bind (run row11439Orientation.signs 32 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321645265324210321063a565a240a121303210a183a073a25342538172a0527032a271215021303210a183518381722150518370838753817282a587a385a3a753)) = box11439_7_gram48_run0 := by decide +kernel

private def box11439_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram48_run0.bind (run row11439Orientation.signs 24 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321))).map Grid.toRows)
private def box11439_7_gram48_run32 : Option (Grid 12) := box11439_7_gram48_run32Rows.map Grid.ofRows
private theorem box11439_7_gram48_run32_eq : (box11439_7_gram48_run0.bind (run row11439Orientation.signs 24 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321)) = box11439_7_gram48_run32 := by decide +kernel

private theorem box11439_7_gram48_run : box11439_7_gram47_left.bind (run row11439Orientation.signs 56 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321645265324210321063a565a240a121303210a183a073a25342538172a0527032a271215021303210a183518381722150518370838753817282a587a385a3a753) = box11439_7_gram48_run32 :=
  run_from_eq row11439Orientation.signs 32 24 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321645265324210321063a565a240a121303210a183a073a25342538172a0527032a271215021303210a183518381722150518370838753817282a587a385a3a753 box11439_7_gram48_run0_eq (box11439_7_gram48_run32_eq)

private def box11439_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram48_run32 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11439_7_gram48_left : Option (Grid 12) := box11439_7_gram48_leftRows.map Grid.ofRows
private theorem box11439_7_gram48_left_eq : splitChild? row11439Orientation.signs box11439_7_gram48_run32 0 0 0 5 (90177863805016) false = box11439_7_gram48_left := by decide +kernel

private def box11439_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram48_run32 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11439_7_gram48_right : Option (Grid 12) := box11439_7_gram48_rightRows.map Grid.ofRows
private theorem box11439_7_gram48_right_eq : splitChild? row11439Orientation.signs box11439_7_gram48_run32 0 0 0 5 (90177863805016) true = box11439_7_gram48_right := by decide +kernel

private def box11439_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram48_left.bind (run row11439Orientation.signs 14 0x82a686a2a2418231a45021303210a05342a14251a150215051305120))).map Grid.toRows)
private def box11439_7_gram49_run0 : Option (Grid 12) := box11439_7_gram49_run0Rows.map Grid.ofRows
private theorem box11439_7_gram49_run0_eq : (box11439_7_gram48_left.bind (run row11439Orientation.signs 14 0x82a686a2a2418231a45021303210a05342a14251a150215051305120)) = box11439_7_gram49_run0 := by decide +kernel

private theorem box11439_7_gram49_run : box11439_7_gram48_left.bind (run row11439Orientation.signs 14 0x82a686a2a2418231a45021303210a05342a14251a150215051305120) = box11439_7_gram49_run0 :=
  box11439_7_gram49_run0_eq

def box11439_7_gram49 : Tree 12 := .close 14 0x82a686a2a2418231a45021303210a05342a14251a150215051305120
private theorem box11439_7_gram49_checked : box11439_7_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram49_run (by decide +kernel)

private def box11439_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram48_right.bind (run row11439Orientation.signs 10 0x605265a060a860a5a083a0528052653282503250))).map Grid.toRows)
private def box11439_7_gram50_run0 : Option (Grid 12) := box11439_7_gram50_run0Rows.map Grid.ofRows
private theorem box11439_7_gram50_run0_eq : (box11439_7_gram48_right.bind (run row11439Orientation.signs 10 0x605265a060a860a5a083a0528052653282503250)) = box11439_7_gram50_run0 := by decide +kernel

private theorem box11439_7_gram50_run : box11439_7_gram48_right.bind (run row11439Orientation.signs 10 0x605265a060a860a5a083a0528052653282503250) = box11439_7_gram50_run0 :=
  box11439_7_gram50_run0_eq

def box11439_7_gram50 : Tree 12 := .close 10 0x605265a060a860a5a083a0528052653282503250
private theorem box11439_7_gram50_checked : box11439_7_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram50_run (by decide +kernel)

def box11439_7_gram48 : Tree 12 := .split 56 0x82a68653a253653263a863a486536532643263a863a48653425365326432432163a863a48653643263a4425364324321645265324210321063a565a240a121303210a183a073a25342538172a0527032a271215021303210a183518381722150518370838753817282a587a385a3a753 0 5 (90177863805016) box11439_7_gram49 box11439_7_gram50
private theorem box11439_7_gram48_checked : box11439_7_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram48_run box11439_7_gram48_left_eq box11439_7_gram48_right_eq box11439_7_gram49_checked box11439_7_gram50_checked

private def box11439_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram47_right.bind (run row11439Orientation.signs 12 0x312032a5a2712150a1835183817282a587a385a3a273a753))).map Grid.toRows)
private def box11439_7_gram51_run0 : Option (Grid 12) := box11439_7_gram51_run0Rows.map Grid.ofRows
private theorem box11439_7_gram51_run0_eq : (box11439_7_gram47_right.bind (run row11439Orientation.signs 12 0x312032a5a2712150a1835183817282a587a385a3a273a753)) = box11439_7_gram51_run0 := by decide +kernel

private theorem box11439_7_gram51_run : box11439_7_gram47_right.bind (run row11439Orientation.signs 12 0x312032a5a2712150a1835183817282a587a385a3a273a753) = box11439_7_gram51_run0 :=
  box11439_7_gram51_run0_eq

def box11439_7_gram51 : Tree 12 := .close 12 0x312032a5a2712150a1835183817282a587a385a3a273a753
private theorem box11439_7_gram51_checked : box11439_7_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram51_run (by decide +kernel)

def box11439_7_gram47 : Tree 12 := .split 0 0x0 3 10 (-137144582048528) box11439_7_gram48 box11439_7_gram51
private theorem box11439_7_gram47_checked : box11439_7_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram47_run box11439_7_gram47_left_eq box11439_7_gram47_right_eq box11439_7_gram48_checked box11439_7_gram51_checked

private def box11439_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram46_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a352653243212130321063a5637587a385a34253a352a0526532432121304320321063a565a2637242514051213051203210a253725321303210a27676a5a75321505130))).map Grid.toRows)
private def box11439_7_gram52_run0 : Option (Grid 12) := box11439_7_gram52_run0Rows.map Grid.ofRows
private theorem box11439_7_gram52_run0_eq : (box11439_7_gram46_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a352653243212130321063a5637587a385a34253a352a0526532432121304320321063a565a2637242514051213051203210a253725321303210a27676a5a75321505130)) = box11439_7_gram52_run0 := by decide +kernel

private def box11439_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram52_run0.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a3526532))).map Grid.toRows)
private def box11439_7_gram52_run32 : Option (Grid 12) := box11439_7_gram52_run32Rows.map Grid.ofRows
private theorem box11439_7_gram52_run32_eq : (box11439_7_gram52_run0.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a3526532)) = box11439_7_gram52_run32 := by decide +kernel

private def box11439_7_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram52_run32.bind (run row11439Orientation.signs 11 0x3182813282312130321082a6218386a2823121303210))).map Grid.toRows)
private def box11439_7_gram52_run64 : Option (Grid 12) := box11439_7_gram52_run64Rows.map Grid.ofRows
private theorem box11439_7_gram52_run64_eq : (box11439_7_gram52_run32.bind (run row11439Orientation.signs 11 0x3182813282312130321082a6218386a2823121303210)) = box11439_7_gram52_run64 := by decide +kernel

private theorem box11439_7_gram52_run : box11439_7_gram46_right.bind (run row11439Orientation.signs 75 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a352653243212130321063a5637587a385a34253a352a0526532432121304320321063a565a2637242514051213051203210a253725321303210a27676a5a75321505130) = box11439_7_gram52_run64 :=
  run_from_eq row11439Orientation.signs 32 43 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a352653243212130321063a5637587a385a34253a352a0526532432121304320321063a565a2637242514051213051203210a253725321303210a27676a5a75321505130 box11439_7_gram52_run0_eq (run_from_eq row11439Orientation.signs 32 11 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a3526532 box11439_7_gram52_run32_eq (box11439_7_gram52_run64_eq))

def box11439_7_gram52 : Tree 12 := .close 75 0x3182813282312130321082a6218386a282312130321082a621838653a25382a663a586536532813285a063a882a663a586538253a0438172a3526532432185a0321063a882a663a586534253a0534053a043a352653243212130321063a5637587a385a34253a352a0526532432121304320321063a565a2637242514051213051203210a253725321303210a27676a5a75321505130
private theorem box11439_7_gram52_checked : box11439_7_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram52_run (by decide +kernel)

def box11439_7_gram46 : Tree 12 := .split 7 0x2130823032102130321021505130 3 5 (-44346197587930) box11439_7_gram47 box11439_7_gram52
private theorem box11439_7_gram46_checked : box11439_7_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram46_run box11439_7_gram46_left_eq box11439_7_gram46_right_eq box11439_7_gram47_checked box11439_7_gram52_checked

def box11439_7_gram44 : Tree 12 := .split 0 0x0 0 5 (67167443027604) box11439_7_gram45 box11439_7_gram46
private theorem box11439_7_gram44_checked : box11439_7_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram44_run box11439_7_gram44_left_eq box11439_7_gram44_right_eq box11439_7_gram45_checked box11439_7_gram46_checked

def box11439_7_gram36 : Tree 12 := .split 0 0x0 3 10 (-160344178163677) box11439_7_gram37 box11439_7_gram44
theorem box11439_7_gram36_checked : box11439_7_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram36_run box11439_7_gram36_left_eq box11439_7_gram36_right_eq box11439_7_gram37_checked box11439_7_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
