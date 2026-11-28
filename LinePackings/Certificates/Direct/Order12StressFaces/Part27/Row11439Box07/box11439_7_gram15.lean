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
private def box11439_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram14_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_7_gram15_run0 : Option (Grid 12) := box11439_7_gram15_run0Rows.map Grid.ofRows
private theorem box11439_7_gram15_run0_eq : (box11439_7_gram14_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_7_gram15_run0 := by decide +kernel

private theorem box11439_7_gram15_run : box11439_7_gram14_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_7_gram15_run0 :=
  box11439_7_gram15_run0_eq

private def box11439_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram15_run0 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box11439_7_gram15_left : Option (Grid 12) := box11439_7_gram15_leftRows.map Grid.ofRows
private theorem box11439_7_gram15_left_eq : splitChild? row11439Orientation.signs box11439_7_gram15_run0 0 0 3 10 (-160344178163677) false = box11439_7_gram15_left := by decide +kernel

private def box11439_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram15_run0 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box11439_7_gram15_right : Option (Grid 12) := box11439_7_gram15_rightRows.map Grid.ofRows
private theorem box11439_7_gram15_right_eq : splitChild? row11439Orientation.signs box11439_7_gram15_run0 0 0 3 10 (-160344178163677) true = box11439_7_gram15_right := by decide +kernel

private def box11439_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram15_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_7_gram16_run0 : Option (Grid 12) := box11439_7_gram16_run0Rows.map Grid.ofRows
private theorem box11439_7_gram16_run0_eq : (box11439_7_gram15_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_7_gram16_run0 := by decide +kernel

private theorem box11439_7_gram16_run : box11439_7_gram15_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_7_gram16_run0 :=
  box11439_7_gram16_run0_eq

private def box11439_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram16_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram16_left : Option (Grid 12) := box11439_7_gram16_leftRows.map Grid.ofRows
private theorem box11439_7_gram16_left_eq : splitChild? row11439Orientation.signs box11439_7_gram16_run0 0 0 0 5 (67167443027604) false = box11439_7_gram16_left := by decide +kernel

private def box11439_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram16_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram16_right : Option (Grid 12) := box11439_7_gram16_rightRows.map Grid.ofRows
private theorem box11439_7_gram16_right_eq : splitChild? row11439Orientation.signs box11439_7_gram16_run0 0 0 0 5 (67167443027604) true = box11439_7_gram16_right := by decide +kernel

private def box11439_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram16_left.bind (run row11439Orientation.signs 32 0x85a351832150213051205310321085a35183213051205310321085a321305120531032102150213051203210518321502130321085a351832150531085a351835120531085a32130512053103210213051203210a183815021305120321082302130321021505130))).map Grid.toRows)
private def box11439_7_gram17_run0 : Option (Grid 12) := box11439_7_gram17_run0Rows.map Grid.ofRows
private theorem box11439_7_gram17_run0_eq : (box11439_7_gram16_left.bind (run row11439Orientation.signs 32 0x85a351832150213051205310321085a35183213051205310321085a321305120531032102150213051203210518321502130321085a351832150531085a351835120531085a32130512053103210213051203210a183815021305120321082302130321021505130)) = box11439_7_gram17_run0 := by decide +kernel

private def box11439_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram17_run0.bind (run row11439Orientation.signs 20 0x85a351832150213051205310321085a35183213051205310321085a3213051205310321021502130))).map Grid.toRows)
private def box11439_7_gram17_run32 : Option (Grid 12) := box11439_7_gram17_run32Rows.map Grid.ofRows
private theorem box11439_7_gram17_run32_eq : (box11439_7_gram17_run0.bind (run row11439Orientation.signs 20 0x85a351832150213051205310321085a35183213051205310321085a3213051205310321021502130)) = box11439_7_gram17_run32 := by decide +kernel

private theorem box11439_7_gram17_run : box11439_7_gram16_left.bind (run row11439Orientation.signs 52 0x85a351832150213051205310321085a35183213051205310321085a321305120531032102150213051203210518321502130321085a351832150531085a351835120531085a32130512053103210213051203210a183815021305120321082302130321021505130) = box11439_7_gram17_run32 :=
  run_from_eq row11439Orientation.signs 32 20 0x85a351832150213051205310321085a35183213051205310321085a321305120531032102150213051203210518321502130321085a351832150531085a351835120531085a32130512053103210213051203210a183815021305120321082302130321021505130 box11439_7_gram17_run0_eq (box11439_7_gram17_run32_eq)

private def box11439_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram17_run32 0 0 3 10 (-183543774278827) false).map Grid.toRows)
private def box11439_7_gram17_left : Option (Grid 12) := box11439_7_gram17_leftRows.map Grid.ofRows
private theorem box11439_7_gram17_left_eq : splitChild? row11439Orientation.signs box11439_7_gram17_run32 0 0 3 10 (-183543774278827) false = box11439_7_gram17_left := by decide +kernel

private def box11439_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram17_run32 0 0 3 10 (-183543774278827) true).map Grid.toRows)
private def box11439_7_gram17_right : Option (Grid 12) := box11439_7_gram17_rightRows.map Grid.ofRows
private theorem box11439_7_gram17_right_eq : splitChild? row11439Orientation.signs box11439_7_gram17_run32 0 0 3 10 (-183543774278827) true = box11439_7_gram17_right := by decide +kernel

private def box11439_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram17_left.bind (run row11439Orientation.signs 32 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071a7518231215021305120321021a55183a083a073a15271327032a27181502150213051203210708587a385a3a783a18351838732823181502150213053103210))).map Grid.toRows)
private def box11439_7_gram18_run0 : Option (Grid 12) := box11439_7_gram18_run0Rows.map Grid.ofRows
private theorem box11439_7_gram18_run0_eq : (box11439_7_gram17_left.bind (run row11439Orientation.signs 32 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071a7518231215021305120321021a55183a083a073a15271327032a27181502150213051203210708587a385a3a783a18351838732823181502150213053103210)) = box11439_7_gram18_run0 := by decide +kernel

private def box11439_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram18_run0.bind (run row11439Orientation.signs 25 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071))).map Grid.toRows)
private def box11439_7_gram18_run32 : Option (Grid 12) := box11439_7_gram18_run32Rows.map Grid.ofRows
private theorem box11439_7_gram18_run32_eq : (box11439_7_gram18_run0.bind (run row11439Orientation.signs 25 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071)) = box11439_7_gram18_run32 := by decide +kernel

private theorem box11439_7_gram18_run : box11439_7_gram17_left.bind (run row11439Orientation.signs 57 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071a7518231215021305120321021a55183a083a073a15271327032a27181502150213051203210708587a385a3a783a18351838732823181502150213053103210) = box11439_7_gram18_run32 :=
  run_from_eq row11439Orientation.signs 32 25 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071a7518231215021305120321021a55183a083a073a15271327032a27181502150213051203210708587a385a3a783a18351838732823181502150213053103210 box11439_7_gram18_run0_eq (box11439_7_gram18_run32_eq)

def box11439_7_gram18 : Tree 12 := .close 57 0x80a5a073507385327032a071a7518231703185a0215071302130532051203210508772a571a570a587a3a78387327032a071a7518231215021305120321021a55183a083a073a15271327032a27181502150213051203210708587a385a3a783a18351838732823181502150213053103210
private theorem box11439_7_gram18_checked : box11439_7_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram18_run (by decide +kernel)

private def box11439_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram17_right.bind (run row11439Orientation.signs 10 0x82a585a38532823121305320321021a5a183a271))).map Grid.toRows)
private def box11439_7_gram19_run0 : Option (Grid 12) := box11439_7_gram19_run0Rows.map Grid.ofRows
private theorem box11439_7_gram19_run0_eq : (box11439_7_gram17_right.bind (run row11439Orientation.signs 10 0x82a585a38532823121305320321021a5a183a271)) = box11439_7_gram19_run0 := by decide +kernel

private theorem box11439_7_gram19_run : box11439_7_gram17_right.bind (run row11439Orientation.signs 10 0x82a585a38532823121305320321021a5a183a271) = box11439_7_gram19_run0 :=
  box11439_7_gram19_run0_eq

def box11439_7_gram19 : Tree 12 := .close 10 0x82a585a38532823121305320321021a5a183a271
private theorem box11439_7_gram19_checked : box11439_7_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram19_run (by decide +kernel)

def box11439_7_gram17 : Tree 12 := .split 52 0x85a351832150213051205310321085a35183213051205310321085a321305120531032102150213051203210518321502130321085a351832150531085a351835120531085a32130512053103210213051203210a183815021305120321082302130321021505130 3 10 (-183543774278827) box11439_7_gram18 box11439_7_gram19
private theorem box11439_7_gram17_checked : box11439_7_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram17_run box11439_7_gram17_left_eq box11439_7_gram17_right_eq box11439_7_gram18_checked box11439_7_gram19_checked

private theorem box11439_7_gram20_run : box11439_7_gram16_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram16_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram16_right

private def box11439_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram16_right 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box11439_7_gram20_left : Option (Grid 12) := box11439_7_gram20_leftRows.map Grid.ofRows
private theorem box11439_7_gram20_left_eq : splitChild? row11439Orientation.signs box11439_7_gram16_right 0 0 3 5 (-90745389818229) false = box11439_7_gram20_left := by decide +kernel

private def box11439_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram16_right 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box11439_7_gram20_right : Option (Grid 12) := box11439_7_gram20_rightRows.map Grid.ofRows
private theorem box11439_7_gram20_right_eq : splitChild? row11439Orientation.signs box11439_7_gram16_right 0 0 3 5 (-90745389818229) true = box11439_7_gram20_right := by decide +kernel

private def box11439_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram20_left.bind (run row11439Orientation.signs 6 0xa853853053a8a38585a38530))).map Grid.toRows)
private def box11439_7_gram21_run0 : Option (Grid 12) := box11439_7_gram21_run0Rows.map Grid.ofRows
private theorem box11439_7_gram21_run0_eq : (box11439_7_gram20_left.bind (run row11439Orientation.signs 6 0xa853853053a8a38585a38530)) = box11439_7_gram21_run0 := by decide +kernel

private theorem box11439_7_gram21_run : box11439_7_gram20_left.bind (run row11439Orientation.signs 6 0xa853853053a8a38585a38530) = box11439_7_gram21_run0 :=
  box11439_7_gram21_run0_eq

def box11439_7_gram21 : Tree 12 := .close 6 0xa853853053a8a38585a38530
private theorem box11439_7_gram21_checked : box11439_7_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram21_run (by decide +kernel)

private theorem box11439_7_gram22_run : box11439_7_gram20_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram20_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram20_right

private def box11439_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram20_right 0 0 3 10 (-183543774278827) false).map Grid.toRows)
private def box11439_7_gram22_left : Option (Grid 12) := box11439_7_gram22_leftRows.map Grid.ofRows
private theorem box11439_7_gram22_left_eq : splitChild? row11439Orientation.signs box11439_7_gram20_right 0 0 3 10 (-183543774278827) false = box11439_7_gram22_left := by decide +kernel

private def box11439_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram20_right 0 0 3 10 (-183543774278827) true).map Grid.toRows)
private def box11439_7_gram22_right : Option (Grid 12) := box11439_7_gram22_rightRows.map Grid.ofRows
private theorem box11439_7_gram22_right_eq : splitChild? row11439Orientation.signs box11439_7_gram20_right 0 0 3 10 (-183543774278827) true = box11439_7_gram22_right := by decide +kernel

private def box11439_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram22_left.bind (run row11439Orientation.signs 17 0x518381308172823021303210215051836072815051837083817387538253805385a3))).map Grid.toRows)
private def box11439_7_gram23_run0 : Option (Grid 12) := box11439_7_gram23_run0Rows.map Grid.ofRows
private theorem box11439_7_gram23_run0_eq : (box11439_7_gram22_left.bind (run row11439Orientation.signs 17 0x518381308172823021303210215051836072815051837083817387538253805385a3)) = box11439_7_gram23_run0 := by decide +kernel

private theorem box11439_7_gram23_run : box11439_7_gram22_left.bind (run row11439Orientation.signs 17 0x518381308172823021303210215051836072815051837083817387538253805385a3) = box11439_7_gram23_run0 :=
  box11439_7_gram23_run0_eq

private def box11439_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram23_run0 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11439_7_gram23_left : Option (Grid 12) := box11439_7_gram23_leftRows.map Grid.ofRows
private theorem box11439_7_gram23_left_eq : splitChild? row11439Orientation.signs box11439_7_gram23_run0 0 0 0 5 (90177863805016) false = box11439_7_gram23_left := by decide +kernel

private def box11439_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram23_run0 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11439_7_gram23_right : Option (Grid 12) := box11439_7_gram23_rightRows.map Grid.ofRows
private theorem box11439_7_gram23_right_eq : splitChild? row11439Orientation.signs box11439_7_gram23_run0 0 0 0 5 (90177863805016) true = box11439_7_gram23_right := by decide +kernel

private def box11439_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram23_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a621838653658282a663a4865365826432823143218650213063a56452653263a16571a27142517130612051203210518360727032603263a121508130213061203210a183518380537053617281502150513021303210))).map Grid.toRows)
private def box11439_7_gram24_run0 : Option (Grid 12) := box11439_7_gram24_run0Rows.map Grid.ofRows
private theorem box11439_7_gram24_run0_eq : (box11439_7_gram23_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a621838653658282a663a4865365826432823143218650213063a56452653263a16571a27142517130612051203210518360727032603263a121508130213061203210a183518380537053617281502150513021303210)) = box11439_7_gram24_run0 := by decide +kernel

private def box11439_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram24_run0.bind (run row11439Orientation.signs 17 0x3182813282312130321082a621838653658282a663a4865365826432823143218650))).map Grid.toRows)
private def box11439_7_gram24_run32 : Option (Grid 12) := box11439_7_gram24_run32Rows.map Grid.ofRows
private theorem box11439_7_gram24_run32_eq : (box11439_7_gram24_run0.bind (run row11439Orientation.signs 17 0x3182813282312130321082a621838653658282a663a4865365826432823143218650)) = box11439_7_gram24_run32 := by decide +kernel

private theorem box11439_7_gram24_run : box11439_7_gram23_left.bind (run row11439Orientation.signs 49 0x3182813282312130321082a621838653658282a663a4865365826432823143218650213063a56452653263a16571a27142517130612051203210518360727032603263a121508130213061203210a183518380537053617281502150513021303210) = box11439_7_gram24_run32 :=
  run_from_eq row11439Orientation.signs 32 17 0x3182813282312130321082a621838653658282a663a4865365826432823143218650213063a56452653263a16571a27142517130612051203210518360727032603263a121508130213061203210a183518380537053617281502150513021303210 box11439_7_gram24_run0_eq (box11439_7_gram24_run32_eq)

def box11439_7_gram24 : Tree 12 := .close 49 0x3182813282312130321082a621838653658282a663a4865365826432823143218650213063a56452653263a16571a27142517130612051203210518360727032603263a121508130213061203210a183518380537053617281502150513021303210
private theorem box11439_7_gram24_checked : box11439_7_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram24_run (by decide +kernel)

private def box11439_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram23_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_7_gram25_run0 : Option (Grid 12) := box11439_7_gram25_run0Rows.map Grid.ofRows
private theorem box11439_7_gram25_run0_eq : (box11439_7_gram23_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_7_gram25_run0 := by decide +kernel

private theorem box11439_7_gram25_run : box11439_7_gram23_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_7_gram25_run0 :=
  box11439_7_gram25_run0_eq

def box11439_7_gram25 : Tree 12 := .close 2 0xa3858530
private theorem box11439_7_gram25_checked : box11439_7_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram25_run (by decide +kernel)

def box11439_7_gram23 : Tree 12 := .split 17 0x518381308172823021303210215051836072815051837083817387538253805385a3 0 5 (90177863805016) box11439_7_gram24 box11439_7_gram25
private theorem box11439_7_gram23_checked : box11439_7_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram23_run box11439_7_gram23_left_eq box11439_7_gram23_right_eq box11439_7_gram24_checked box11439_7_gram25_checked

private def box11439_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram22_right.bind (run row11439Orientation.signs 23 0xa18351836372607240a121508230813072a55183a0738053a052a2718150a183518370838173875393a885a3a753))).map Grid.toRows)
private def box11439_7_gram26_run0 : Option (Grid 12) := box11439_7_gram26_run0Rows.map Grid.ofRows
private theorem box11439_7_gram26_run0_eq : (box11439_7_gram22_right.bind (run row11439Orientation.signs 23 0xa18351836372607240a121508230813072a55183a0738053a052a2718150a183518370838173875393a885a3a753)) = box11439_7_gram26_run0 := by decide +kernel

private theorem box11439_7_gram26_run : box11439_7_gram22_right.bind (run row11439Orientation.signs 23 0xa18351836372607240a121508230813072a55183a0738053a052a2718150a183518370838173875393a885a3a753) = box11439_7_gram26_run0 :=
  box11439_7_gram26_run0_eq

private def box11439_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram26_run0 0 0 0 5 (89998217266681) false).map Grid.toRows)
private def box11439_7_gram26_left : Option (Grid 12) := box11439_7_gram26_leftRows.map Grid.ofRows
private theorem box11439_7_gram26_left_eq : splitChild? row11439Orientation.signs box11439_7_gram26_run0 0 0 0 5 (89998217266681) false = box11439_7_gram26_left := by decide +kernel

private def box11439_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram26_run0 0 0 0 5 (89998217266681) true).map Grid.toRows)
private def box11439_7_gram26_right : Option (Grid 12) := box11439_7_gram26_rightRows.map Grid.ofRows
private theorem box11439_7_gram26_right_eq : splitChild? row11439Orientation.signs box11439_7_gram26_run0 0 0 0 5 (89998217266681) true = box11439_7_gram26_right := by decide +kernel

private def box11439_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram26_left.bind (run row11439Orientation.signs 32 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231432140214250a150815021306420612051203210a47580737453a2538253914365a261727432703240a1a2714321402121303210a052a2714250215021303210))).map Grid.toRows)
private def box11439_7_gram27_run0 : Option (Grid 12) := box11439_7_gram27_run0Rows.map Grid.ofRows
private theorem box11439_7_gram27_run0_eq : (box11439_7_gram26_left.bind (run row11439Orientation.signs 32 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231432140214250a150815021306420612051203210a47580737453a2538253914365a261727432703240a1a2714321402121303210a052a2714250215021303210)) = box11439_7_gram27_run0 := by decide +kernel

private def box11439_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram27_run0.bind (run row11439Orientation.signs 32 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231))).map Grid.toRows)
private def box11439_7_gram27_run32 : Option (Grid 12) := box11439_7_gram27_run32Rows.map Grid.ofRows
private theorem box11439_7_gram27_run32_eq : (box11439_7_gram27_run0.bind (run row11439Orientation.signs 32 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231)) = box11439_7_gram27_run32 := by decide +kernel

private def box11439_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram27_run32.bind (run row11439Orientation.signs 31 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582))).map Grid.toRows)
private def box11439_7_gram27_run64 : Option (Grid 12) := box11439_7_gram27_run64Rows.map Grid.ofRows
private theorem box11439_7_gram27_run64_eq : (box11439_7_gram27_run32.bind (run row11439Orientation.signs 31 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582)) = box11439_7_gram27_run64 := by decide +kernel

private theorem box11439_7_gram27_run : box11439_7_gram26_left.bind (run row11439Orientation.signs 95 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231432140214250a150815021306420612051203210a47580737453a2538253914365a261727432703240a1a2714321402121303210a052a2714250215021303210) = box11439_7_gram27_run64 :=
  run_from_eq row11439Orientation.signs 32 63 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231432140214250a150815021306420612051203210a47580737453a2538253914365a261727432703240a1a2714321402121303210a052a2714250215021303210 box11439_7_gram27_run0_eq (run_from_eq row11439Orientation.signs 32 31 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231 box11439_7_gram27_run32_eq (box11439_7_gram27_run64_eq))

def box11439_7_gram27 : Tree 12 := .close 95 0x2164615464934293518392639643658293826432613242a18231432185a0215021306320321060a892b682a6b276a47563a4518380738753865392436582653274326432703276a142a1a251a0518231432185a086502130612051204210321063a4a7838073a043a15287326532643271327032603263a140a192418231432140214250a150815021306420612051203210a47580737453a2538253914365a261727432703240a1a2714321402121303210a052a2714250215021303210
private theorem box11439_7_gram27_checked : box11439_7_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram27_run (by decide +kernel)

private def box11439_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram26_right.bind (run row11439Orientation.signs 11 0x70a880a570a5a785a085a083508387538053a0528530))).map Grid.toRows)
private def box11439_7_gram28_run0 : Option (Grid 12) := box11439_7_gram28_run0Rows.map Grid.ofRows
private theorem box11439_7_gram28_run0_eq : (box11439_7_gram26_right.bind (run row11439Orientation.signs 11 0x70a880a570a5a785a085a083508387538053a0528530)) = box11439_7_gram28_run0 := by decide +kernel

private theorem box11439_7_gram28_run : box11439_7_gram26_right.bind (run row11439Orientation.signs 11 0x70a880a570a5a785a085a083508387538053a0528530) = box11439_7_gram28_run0 :=
  box11439_7_gram28_run0_eq

def box11439_7_gram28 : Tree 12 := .close 11 0x70a880a570a5a785a085a083508387538053a0528530
private theorem box11439_7_gram28_checked : box11439_7_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram28_run (by decide +kernel)

def box11439_7_gram26 : Tree 12 := .split 23 0xa18351836372607240a121508230813072a55183a0738053a052a2718150a183518370838173875393a885a3a753 0 5 (89998217266681) box11439_7_gram27 box11439_7_gram28
private theorem box11439_7_gram26_checked : box11439_7_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram26_run box11439_7_gram26_left_eq box11439_7_gram26_right_eq box11439_7_gram27_checked box11439_7_gram28_checked

def box11439_7_gram22 : Tree 12 := .split 0 0x0 3 10 (-183543774278827) box11439_7_gram23 box11439_7_gram26
private theorem box11439_7_gram22_checked : box11439_7_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram22_run box11439_7_gram22_left_eq box11439_7_gram22_right_eq box11439_7_gram23_checked box11439_7_gram26_checked

def box11439_7_gram20 : Tree 12 := .split 0 0x0 3 5 (-90745389818229) box11439_7_gram21 box11439_7_gram22
private theorem box11439_7_gram20_checked : box11439_7_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram20_run box11439_7_gram20_left_eq box11439_7_gram20_right_eq box11439_7_gram21_checked box11439_7_gram22_checked

def box11439_7_gram16 : Tree 12 := .split 1 0x85a3 0 5 (67167443027604) box11439_7_gram17 box11439_7_gram20
private theorem box11439_7_gram16_checked : box11439_7_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram16_run box11439_7_gram16_left_eq box11439_7_gram16_right_eq box11439_7_gram17_checked box11439_7_gram20_checked

private def box11439_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram15_right.bind (run row11439Orientation.signs 2 0x85a3a753))).map Grid.toRows)
private def box11439_7_gram29_run0 : Option (Grid 12) := box11439_7_gram29_run0Rows.map Grid.ofRows
private theorem box11439_7_gram29_run0_eq : (box11439_7_gram15_right.bind (run row11439Orientation.signs 2 0x85a3a753)) = box11439_7_gram29_run0 := by decide +kernel

private theorem box11439_7_gram29_run : box11439_7_gram15_right.bind (run row11439Orientation.signs 2 0x85a3a753) = box11439_7_gram29_run0 :=
  box11439_7_gram29_run0_eq

private def box11439_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram29_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram29_left : Option (Grid 12) := box11439_7_gram29_leftRows.map Grid.ofRows
private theorem box11439_7_gram29_left_eq : splitChild? row11439Orientation.signs box11439_7_gram29_run0 0 0 0 5 (67167443027604) false = box11439_7_gram29_left := by decide +kernel

private def box11439_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram29_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram29_right : Option (Grid 12) := box11439_7_gram29_rightRows.map Grid.ofRows
private theorem box11439_7_gram29_right_eq : splitChild? row11439Orientation.signs box11439_7_gram29_run0 0 0 0 5 (67167443027604) true = box11439_7_gram29_right := by decide +kernel

private def box11439_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram29_left.bind (run row11439Orientation.signs 28 0x312021a5a18351a2a352a251a231213053205120321021a5a152a271213051203210a154a183518381502130512032102130321021505130))).map Grid.toRows)
private def box11439_7_gram30_run0 : Option (Grid 12) := box11439_7_gram30_run0Rows.map Grid.ofRows
private theorem box11439_7_gram30_run0_eq : (box11439_7_gram29_left.bind (run row11439Orientation.signs 28 0x312021a5a18351a2a352a251a231213053205120321021a5a152a271213051203210a154a183518381502130512032102130321021505130)) = box11439_7_gram30_run0 := by decide +kernel

private theorem box11439_7_gram30_run : box11439_7_gram29_left.bind (run row11439Orientation.signs 28 0x312021a5a18351a2a352a251a231213053205120321021a5a152a271213051203210a154a183518381502130512032102130321021505130) = box11439_7_gram30_run0 :=
  box11439_7_gram30_run0_eq

def box11439_7_gram30 : Tree 12 := .close 28 0x312021a5a18351a2a352a251a231213053205120321021a5a152a271213051203210a154a183518381502130512032102130321021505130
private theorem box11439_7_gram30_checked : box11439_7_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram30_run (by decide +kernel)

private def box11439_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram29_right.bind (run row11439Orientation.signs 4 0x8230213032707053))).map Grid.toRows)
private def box11439_7_gram31_run0 : Option (Grid 12) := box11439_7_gram31_run0Rows.map Grid.ofRows
private theorem box11439_7_gram31_run0_eq : (box11439_7_gram29_right.bind (run row11439Orientation.signs 4 0x8230213032707053)) = box11439_7_gram31_run0 := by decide +kernel

private theorem box11439_7_gram31_run : box11439_7_gram29_right.bind (run row11439Orientation.signs 4 0x8230213032707053) = box11439_7_gram31_run0 :=
  box11439_7_gram31_run0_eq

private def box11439_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram31_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box11439_7_gram31_left : Option (Grid 12) := box11439_7_gram31_leftRows.map Grid.ofRows
private theorem box11439_7_gram31_left_eq : splitChild? row11439Orientation.signs box11439_7_gram31_run0 0 0 3 5 (-90745389818229) false = box11439_7_gram31_left := by decide +kernel

private def box11439_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram31_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box11439_7_gram31_right : Option (Grid 12) := box11439_7_gram31_rightRows.map Grid.ofRows
private theorem box11439_7_gram31_right_eq : splitChild? row11439Orientation.signs box11439_7_gram31_run0 0 0 3 5 (-90745389818229) true = box11439_7_gram31_right := by decide +kernel

private def box11439_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram31_left.bind (run row11439Orientation.signs 32 0x80a5a085a0835082a0528052a271827187a085a0873082307130213032102187a08782a570a57083a07380738753a052a27185a3a1837083a75387537053815085305130))).map Grid.toRows)
private def box11439_7_gram32_run0 : Option (Grid 12) := box11439_7_gram32_run0Rows.map Grid.ofRows
private theorem box11439_7_gram32_run0_eq : (box11439_7_gram31_left.bind (run row11439Orientation.signs 32 0x80a5a085a0835082a0528052a271827187a085a0873082307130213032102187a08782a570a57083a07380738753a052a27185a3a1837083a75387537053815085305130)) = box11439_7_gram32_run0 := by decide +kernel

private def box11439_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram32_run0.bind (run row11439Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box11439_7_gram32_run32 : Option (Grid 12) := box11439_7_gram32_run32Rows.map Grid.ofRows
private theorem box11439_7_gram32_run32_eq : (box11439_7_gram32_run0.bind (run row11439Orientation.signs 2 0x80a5a085)) = box11439_7_gram32_run32 := by decide +kernel

private theorem box11439_7_gram32_run : box11439_7_gram31_left.bind (run row11439Orientation.signs 34 0x80a5a085a0835082a0528052a271827187a085a0873082307130213032102187a08782a570a57083a07380738753a052a27185a3a1837083a75387537053815085305130) = box11439_7_gram32_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0x80a5a085a0835082a0528052a271827187a085a0873082307130213032102187a08782a570a57083a07380738753a052a27185a3a1837083a75387537053815085305130 box11439_7_gram32_run0_eq (box11439_7_gram32_run32_eq)

def box11439_7_gram32 : Tree 12 := .close 34 0x80a5a085a0835082a0528052a271827187a085a0873082307130213032102187a08782a570a57083a07380738753a052a27185a3a1837083a75387537053815085305130
private theorem box11439_7_gram32_checked : box11439_7_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram32_run (by decide +kernel)

private def box11439_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram31_right.bind (run row11439Orientation.signs 3 0x8173875385a3))).map Grid.toRows)
private def box11439_7_gram33_run0 : Option (Grid 12) := box11439_7_gram33_run0Rows.map Grid.ofRows
private theorem box11439_7_gram33_run0_eq : (box11439_7_gram31_right.bind (run row11439Orientation.signs 3 0x8173875385a3)) = box11439_7_gram33_run0 := by decide +kernel

private theorem box11439_7_gram33_run : box11439_7_gram31_right.bind (run row11439Orientation.signs 3 0x8173875385a3) = box11439_7_gram33_run0 :=
  box11439_7_gram33_run0_eq

private def box11439_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram33_run0 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box11439_7_gram33_left : Option (Grid 12) := box11439_7_gram33_leftRows.map Grid.ofRows
private theorem box11439_7_gram33_left_eq : splitChild? row11439Orientation.signs box11439_7_gram33_run0 0 0 3 10 (-137144582048528) false = box11439_7_gram33_left := by decide +kernel

private def box11439_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram33_run0 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box11439_7_gram33_right : Option (Grid 12) := box11439_7_gram33_rightRows.map Grid.ofRows
private theorem box11439_7_gram33_right_eq : splitChild? row11439Orientation.signs box11439_7_gram33_run0 0 0 3 10 (-137144582048528) true = box11439_7_gram33_right := by decide +kernel

private def box11439_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram33_left.bind (run row11439Orientation.signs 32 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a72121303210a172a271214021304320321072a540a1a271a15021402130321021a7a183518340a18130a183a073a052a2718150a1835183708381738753805385a3a753))).map Grid.toRows)
private def box11439_7_gram34_run0 : Option (Grid 12) := box11439_7_gram34_run0Rows.map Grid.ofRows
private theorem box11439_7_gram34_run0_eq : (box11439_7_gram33_left.bind (run row11439Orientation.signs 32 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a72121303210a172a271214021304320321072a540a1a271a15021402130321021a7a183518340a18130a183a073a052a2718150a1835183708381738753805385a3a753)) = box11439_7_gram34_run0 := by decide +kernel

private def box11439_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram34_run0.bind (run row11439Orientation.signs 32 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a7212130))).map Grid.toRows)
private def box11439_7_gram34_run32 : Option (Grid 12) := box11439_7_gram34_run32Rows.map Grid.ofRows
private theorem box11439_7_gram34_run32_eq : (box11439_7_gram34_run0.bind (run row11439Orientation.signs 32 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a7212130)) = box11439_7_gram34_run32 := by decide +kernel

private def box11439_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram34_run32.bind (run row11439Orientation.signs 7 0xa421a13021303210a47521a4a043))).map Grid.toRows)
private def box11439_7_gram34_run64 : Option (Grid 12) := box11439_7_gram34_run64Rows.map Grid.ofRows
private theorem box11439_7_gram34_run64_eq : (box11439_7_gram34_run32.bind (run row11439Orientation.signs 7 0xa421a13021303210a47521a4a043)) = box11439_7_gram34_run64 := by decide +kernel

private theorem box11439_7_gram34_run : box11439_7_gram33_left.bind (run row11439Orientation.signs 71 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a72121303210a172a271214021304320321072a540a1a271a15021402130321021a7a183518340a18130a183a073a052a2718150a1835183708381738753805385a3a753) = box11439_7_gram34_run64 :=
  run_from_eq row11439Orientation.signs 32 39 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a72121303210a172a271214021304320321072a540a1a271a15021402130321021a7a183518340a18130a183a073a052a2718150a1835183708381738753805385a3a753 box11439_7_gram34_run0_eq (run_from_eq row11439Orientation.signs 32 7 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a7212130 box11439_7_gram34_run32_eq (box11439_7_gram34_run64_eq))

def box11439_7_gram34 : Tree 12 := .close 71 0xa421a13021303210a47521a4a043a042743272a142a140a1a72140212130432042103210a47521a440a1a72171304210a4757453a1727432703270a1a271a72121304210321072a5a172a72121303210a172a271214021304320321072a540a1a271a15021402130321021a7a183518340a18130a183a073a052a2718150a1835183708381738753805385a3a753
private theorem box11439_7_gram34_checked : box11439_7_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram34_run (by decide +kernel)

private def box11439_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram33_right.bind (run row11439Orientation.signs 8 0x723032a570838753a27185a3a183a753))).map Grid.toRows)
private def box11439_7_gram35_run0 : Option (Grid 12) := box11439_7_gram35_run0Rows.map Grid.ofRows
private theorem box11439_7_gram35_run0_eq : (box11439_7_gram33_right.bind (run row11439Orientation.signs 8 0x723032a570838753a27185a3a183a753)) = box11439_7_gram35_run0 := by decide +kernel

private theorem box11439_7_gram35_run : box11439_7_gram33_right.bind (run row11439Orientation.signs 8 0x723032a570838753a27185a3a183a753) = box11439_7_gram35_run0 :=
  box11439_7_gram35_run0_eq

def box11439_7_gram35 : Tree 12 := .close 8 0x723032a570838753a27185a3a183a753
private theorem box11439_7_gram35_checked : box11439_7_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram35_run (by decide +kernel)

def box11439_7_gram33 : Tree 12 := .split 3 0x8173875385a3 3 10 (-137144582048528) box11439_7_gram34 box11439_7_gram35
private theorem box11439_7_gram33_checked : box11439_7_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram33_run box11439_7_gram33_left_eq box11439_7_gram33_right_eq box11439_7_gram34_checked box11439_7_gram35_checked

def box11439_7_gram31 : Tree 12 := .split 4 0x8230213032707053 3 5 (-90745389818229) box11439_7_gram32 box11439_7_gram33
private theorem box11439_7_gram31_checked : box11439_7_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram31_run box11439_7_gram31_left_eq box11439_7_gram31_right_eq box11439_7_gram32_checked box11439_7_gram33_checked

def box11439_7_gram29 : Tree 12 := .split 2 0x85a3a753 0 5 (67167443027604) box11439_7_gram30 box11439_7_gram31
private theorem box11439_7_gram29_checked : box11439_7_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram29_run box11439_7_gram29_left_eq box11439_7_gram29_right_eq box11439_7_gram30_checked box11439_7_gram31_checked

def box11439_7_gram15 : Tree 12 := .split 1 0x4253 3 10 (-160344178163677) box11439_7_gram16 box11439_7_gram29
theorem box11439_7_gram15_checked : box11439_7_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram15_run box11439_7_gram15_left_eq box11439_7_gram15_right_eq box11439_7_gram16_checked box11439_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
