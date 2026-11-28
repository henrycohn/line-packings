module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

/-! # Gram checks for row 11439 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram6_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_8_gram7_run0 : Option (Grid 12) := box11439_8_gram7_run0Rows.map Grid.ofRows
private theorem box11439_8_gram7_run0_eq : (box11439_8_gram6_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_8_gram7_run0 := by decide +kernel

private theorem box11439_8_gram7_run : box11439_8_gram6_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_8_gram7_run0 :=
  box11439_8_gram7_run0_eq

private def box11439_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram7_run0 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box11439_8_gram7_left : Option (Grid 12) := box11439_8_gram7_leftRows.map Grid.ofRows
private theorem box11439_8_gram7_left_eq : splitChild? row11439Orientation.signs box11439_8_gram7_run0 0 0 3 10 (-160892363325204) false = box11439_8_gram7_left := by decide +kernel

private def box11439_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram7_run0 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box11439_8_gram7_right : Option (Grid 12) := box11439_8_gram7_rightRows.map Grid.ofRows
private theorem box11439_8_gram7_right_eq : splitChild? row11439Orientation.signs box11439_8_gram7_run0 0 0 3 10 (-160892363325204) true = box11439_8_gram7_right := by decide +kernel

private def box11439_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram7_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_8_gram8_run0 : Option (Grid 12) := box11439_8_gram8_run0Rows.map Grid.ofRows
private theorem box11439_8_gram8_run0_eq : (box11439_8_gram7_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_8_gram8_run0 := by decide +kernel

private theorem box11439_8_gram8_run : box11439_8_gram7_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_8_gram8_run0 :=
  box11439_8_gram8_run0_eq

private def box11439_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram8_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram8_left : Option (Grid 12) := box11439_8_gram8_leftRows.map Grid.ofRows
private theorem box11439_8_gram8_left_eq : splitChild? row11439Orientation.signs box11439_8_gram8_run0 0 0 0 5 (67768221606021) false = box11439_8_gram8_left := by decide +kernel

private def box11439_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram8_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram8_right : Option (Grid 12) := box11439_8_gram8_rightRows.map Grid.ofRows
private theorem box11439_8_gram8_right_eq : splitChild? row11439Orientation.signs box11439_8_gram8_run0 0 0 0 5 (67768221606021) true = box11439_8_gram8_right := by decide +kernel

private def box11439_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram8_left.bind (run row11439Orientation.signs 15 0xa271a1525120a27121303210a18381502130512032108230213032102150))).map Grid.toRows)
private def box11439_8_gram9_run0 : Option (Grid 12) := box11439_8_gram9_run0Rows.map Grid.ofRows
private theorem box11439_8_gram9_run0_eq : (box11439_8_gram8_left.bind (run row11439Orientation.signs 15 0xa271a1525120a27121303210a18381502130512032108230213032102150)) = box11439_8_gram9_run0 := by decide +kernel

private theorem box11439_8_gram9_run : box11439_8_gram8_left.bind (run row11439Orientation.signs 15 0xa271a1525120a27121303210a18381502130512032108230213032102150) = box11439_8_gram9_run0 :=
  box11439_8_gram9_run0_eq

private def box11439_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram9_run0 0 0 3 10 (-184002584813056) false).map Grid.toRows)
private def box11439_8_gram9_left : Option (Grid 12) := box11439_8_gram9_leftRows.map Grid.ofRows
private theorem box11439_8_gram9_left_eq : splitChild? row11439Orientation.signs box11439_8_gram9_run0 0 0 3 10 (-184002584813056) false = box11439_8_gram9_left := by decide +kernel

private def box11439_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram9_run0 0 0 3 10 (-184002584813056) true).map Grid.toRows)
private def box11439_8_gram9_right : Option (Grid 12) := box11439_8_gram9_rightRows.map Grid.ofRows
private theorem box11439_8_gram9_right_eq : splitChild? row11439Orientation.signs box11439_8_gram9_run0 0 0 3 10 (-184002584813056) true = box11439_8_gram9_right := by decide +kernel

private def box11439_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram9_left.bind (run row11439Orientation.signs 24 0x703171a5a783873271327032a751823151203210708521303210a1528732215051838231815087a385a3a783a1838150))).map Grid.toRows)
private def box11439_8_gram10_run0 : Option (Grid 12) := box11439_8_gram10_run0Rows.map Grid.ofRows
private theorem box11439_8_gram10_run0_eq : (box11439_8_gram9_left.bind (run row11439Orientation.signs 24 0x703171a5a783873271327032a751823151203210708521303210a1528732215051838231815087a385a3a783a1838150)) = box11439_8_gram10_run0 := by decide +kernel

private theorem box11439_8_gram10_run : box11439_8_gram9_left.bind (run row11439Orientation.signs 24 0x703171a5a783873271327032a751823151203210708521303210a1528732215051838231815087a385a3a783a1838150) = box11439_8_gram10_run0 :=
  box11439_8_gram10_run0_eq

def box11439_8_gram10 : Tree 12 := .close 24 0x703171a5a783873271327032a751823151203210708521303210a1528732215051838231815087a385a3a783a1838150
private theorem box11439_8_gram10_checked : box11439_8_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram10_run (by decide +kernel)

private def box11439_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram9_right.bind (run row11439Orientation.signs 17 0x52a1a25121305120321021a55183a152a271a72181502130321021a585a3a1838150))).map Grid.toRows)
private def box11439_8_gram11_run0 : Option (Grid 12) := box11439_8_gram11_run0Rows.map Grid.ofRows
private theorem box11439_8_gram11_run0_eq : (box11439_8_gram9_right.bind (run row11439Orientation.signs 17 0x52a1a25121305120321021a55183a152a271a72181502130321021a585a3a1838150)) = box11439_8_gram11_run0 := by decide +kernel

private theorem box11439_8_gram11_run : box11439_8_gram9_right.bind (run row11439Orientation.signs 17 0x52a1a25121305120321021a55183a152a271a72181502130321021a585a3a1838150) = box11439_8_gram11_run0 :=
  box11439_8_gram11_run0_eq

def box11439_8_gram11 : Tree 12 := .close 17 0x52a1a25121305120321021a55183a152a271a72181502130321021a585a3a1838150
private theorem box11439_8_gram11_checked : box11439_8_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram11_run (by decide +kernel)

def box11439_8_gram9 : Tree 12 := .split 15 0xa271a1525120a27121303210a18381502130512032108230213032102150 3 10 (-184002584813056) box11439_8_gram10 box11439_8_gram11
private theorem box11439_8_gram9_checked : box11439_8_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram9_run box11439_8_gram9_left_eq box11439_8_gram9_right_eq box11439_8_gram10_checked box11439_8_gram11_checked

private def box11439_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram8_right.bind (run row11439Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11439_8_gram12_run0 : Option (Grid 12) := box11439_8_gram12_run0Rows.map Grid.ofRows
private theorem box11439_8_gram12_run0_eq : (box11439_8_gram8_right.bind (run row11439Orientation.signs 1 0x5130)) = box11439_8_gram12_run0 := by decide +kernel

private theorem box11439_8_gram12_run : box11439_8_gram8_right.bind (run row11439Orientation.signs 1 0x5130) = box11439_8_gram12_run0 :=
  box11439_8_gram12_run0_eq

private def box11439_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram12_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box11439_8_gram12_left : Option (Grid 12) := box11439_8_gram12_leftRows.map Grid.ofRows
private theorem box11439_8_gram12_left_eq : splitChild? row11439Orientation.signs box11439_8_gram12_run0 0 0 3 5 (-91561698861648) false = box11439_8_gram12_left := by decide +kernel

private def box11439_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram12_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box11439_8_gram12_right : Option (Grid 12) := box11439_8_gram12_rightRows.map Grid.ofRows
private theorem box11439_8_gram12_right_eq : splitChild? row11439Orientation.signs box11439_8_gram12_run0 0 0 3 5 (-91561698861648) true = box11439_8_gram12_right := by decide +kernel

private def box11439_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram12_left.bind (run row11439Orientation.signs 4 0x53a8a38585a38530))).map Grid.toRows)
private def box11439_8_gram13_run0 : Option (Grid 12) := box11439_8_gram13_run0Rows.map Grid.ofRows
private theorem box11439_8_gram13_run0_eq : (box11439_8_gram12_left.bind (run row11439Orientation.signs 4 0x53a8a38585a38530)) = box11439_8_gram13_run0 := by decide +kernel

private theorem box11439_8_gram13_run : box11439_8_gram12_left.bind (run row11439Orientation.signs 4 0x53a8a38585a38530) = box11439_8_gram13_run0 :=
  box11439_8_gram13_run0_eq

def box11439_8_gram13 : Tree 12 := .close 4 0x53a8a38585a38530
private theorem box11439_8_gram13_checked : box11439_8_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram13_run (by decide +kernel)

private theorem box11439_8_gram14_run : box11439_8_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram12_right

private def box11439_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram12_right 0 0 3 10 (-184002584813056) false).map Grid.toRows)
private def box11439_8_gram14_left : Option (Grid 12) := box11439_8_gram14_leftRows.map Grid.ofRows
private theorem box11439_8_gram14_left_eq : splitChild? row11439Orientation.signs box11439_8_gram12_right 0 0 3 10 (-184002584813056) false = box11439_8_gram14_left := by decide +kernel

private def box11439_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram12_right 0 0 3 10 (-184002584813056) true).map Grid.toRows)
private def box11439_8_gram14_right : Option (Grid 12) := box11439_8_gram14_rightRows.map Grid.ofRows
private theorem box11439_8_gram14_right_eq : splitChild? row11439Orientation.signs box11439_8_gram12_right 0 0 3 10 (-184002584813056) true = box11439_8_gram14_right := by decide +kernel

private def box11439_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram14_left.bind (run row11439Orientation.signs 22 0x518381728230213032102150213061a3a183518382536072327081505183708387538053815063a585a3a753))).map Grid.toRows)
private def box11439_8_gram15_run0 : Option (Grid 12) := box11439_8_gram15_run0Rows.map Grid.ofRows
private theorem box11439_8_gram15_run0_eq : (box11439_8_gram14_left.bind (run row11439Orientation.signs 22 0x518381728230213032102150213061a3a183518382536072327081505183708387538053815063a585a3a753)) = box11439_8_gram15_run0 := by decide +kernel

private theorem box11439_8_gram15_run : box11439_8_gram14_left.bind (run row11439Orientation.signs 22 0x518381728230213032102150213061a3a183518382536072327081505183708387538053815063a585a3a753) = box11439_8_gram15_run0 :=
  box11439_8_gram15_run0_eq

private def box11439_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram15_run0 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11439_8_gram15_left : Option (Grid 12) := box11439_8_gram15_leftRows.map Grid.ofRows
private theorem box11439_8_gram15_left_eq : splitChild? row11439Orientation.signs box11439_8_gram15_run0 0 0 0 5 (90536815209986) false = box11439_8_gram15_left := by decide +kernel

private def box11439_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram15_run0 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11439_8_gram15_right : Option (Grid 12) := box11439_8_gram15_rightRows.map Grid.ofRows
private theorem box11439_8_gram15_right_eq : splitChild? row11439Orientation.signs box11439_8_gram15_run0 0 0 0 5 (90536815209986) true = box11439_8_gram15_right := by decide +kernel

private def box11439_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram15_left.bind (run row11439Orientation.signs 32 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a5825342536452653263a16571a2714321425071302130612051203210617260727032603263a140a121502130612032105183a083a0737053603281502150513021303210))).map Grid.toRows)
private def box11439_8_gram16_run0 : Option (Grid 12) := box11439_8_gram16_run0Rows.map Grid.ofRows
private theorem box11439_8_gram16_run0_eq : (box11439_8_gram15_left.bind (run row11439Orientation.signs 32 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a5825342536452653263a16571a2714321425071302130612051203210617260727032603263a140a121502130612032105183a083a0737053603281502150513021303210)) = box11439_8_gram16_run0 := by decide +kernel

private def box11439_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram16_run0.bind (run row11439Orientation.signs 32 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a582534253))).map Grid.toRows)
private def box11439_8_gram16_run32 : Option (Grid 12) := box11439_8_gram16_run32Rows.map Grid.ofRows
private theorem box11439_8_gram16_run32_eq : (box11439_8_gram16_run0.bind (run row11439Orientation.signs 32 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a582534253)) = box11439_8_gram16_run32 := by decide +kernel

private theorem box11439_8_gram16_run : box11439_8_gram15_left.bind (run row11439Orientation.signs 64 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a5825342536452653263a16571a2714321425071302130612051203210617260727032603263a140a121502130612032105183a083a0737053603281502150513021303210) = box11439_8_gram16_run32 :=
  run_from_eq row11439Orientation.signs 32 32 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a5825342536452653263a16571a2714321425071302130612051203210617260727032603263a140a121502130612032105183a083a0737053603281502150513021303210 box11439_8_gram16_run0_eq (box11439_8_gram16_run32_eq)

def box11439_8_gram16 : Tree 12 := .close 64 0x83212130321082a621838132823186502130321082a66085218386536582653260322130321082a663a48653658265326432823186502130321063a5825342536452653263a16571a2714321425071302130612051203210617260727032603263a140a121502130612032105183a083a0737053603281502150513021303210
private theorem box11439_8_gram16_checked : box11439_8_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram16_run (by decide +kernel)

private def box11439_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram15_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_8_gram17_run0 : Option (Grid 12) := box11439_8_gram17_run0Rows.map Grid.ofRows
private theorem box11439_8_gram17_run0_eq : (box11439_8_gram15_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_8_gram17_run0 := by decide +kernel

private theorem box11439_8_gram17_run : box11439_8_gram15_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_8_gram17_run0 :=
  box11439_8_gram17_run0_eq

def box11439_8_gram17 : Tree 12 := .close 2 0xa3858530
private theorem box11439_8_gram17_checked : box11439_8_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram17_run (by decide +kernel)

def box11439_8_gram15 : Tree 12 := .split 22 0x518381728230213032102150213061a3a183518382536072327081505183708387538053815063a585a3a753 0 5 (90536815209986) box11439_8_gram16 box11439_8_gram17
private theorem box11439_8_gram15_checked : box11439_8_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram15_run box11439_8_gram15_left_eq box11439_8_gram15_right_eq box11439_8_gram16_checked box11439_8_gram17_checked

private def box11439_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram14_right.bind (run row11439Orientation.signs 13 0xa1835183a0736072215081305183708387538053815085a3a753))).map Grid.toRows)
private def box11439_8_gram18_run0 : Option (Grid 12) := box11439_8_gram18_run0Rows.map Grid.ofRows
private theorem box11439_8_gram18_run0_eq : (box11439_8_gram14_right.bind (run row11439Orientation.signs 13 0xa1835183a0736072215081305183708387538053815085a3a753)) = box11439_8_gram18_run0 := by decide +kernel

private theorem box11439_8_gram18_run : box11439_8_gram14_right.bind (run row11439Orientation.signs 13 0xa1835183a0736072215081305183708387538053815085a3a753) = box11439_8_gram18_run0 :=
  box11439_8_gram18_run0_eq

private def box11439_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram18_run0 0 0 0 5 (89874437308788) false).map Grid.toRows)
private def box11439_8_gram18_left : Option (Grid 12) := box11439_8_gram18_leftRows.map Grid.ofRows
private theorem box11439_8_gram18_left_eq : splitChild? row11439Orientation.signs box11439_8_gram18_run0 0 0 0 5 (89874437308788) false = box11439_8_gram18_left := by decide +kernel

private def box11439_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram18_run0 0 0 0 5 (89874437308788) true).map Grid.toRows)
private def box11439_8_gram18_right : Option (Grid 12) := box11439_8_gram18_rightRows.map Grid.ofRows
private theorem box11439_8_gram18_right_eq : splitChild? row11439Orientation.signs box11439_8_gram18_run0 0 0 0 5 (89874437308788) true = box11439_8_gram18_right := by decide +kernel

private def box11439_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram18_left.bind (run row11439Orientation.signs 32 0x3182813282a6218386a2a2518231865021305120321060a882a68653a1526532603221305120321063a4a253a0436432432140214250213064204210321063a140a14021213061203210a052a271215021303210))).map Grid.toRows)
private def box11439_8_gram19_run0 : Option (Grid 12) := box11439_8_gram19_run0Rows.map Grid.ofRows
private theorem box11439_8_gram19_run0_eq : (box11439_8_gram18_left.bind (run row11439Orientation.signs 32 0x3182813282a6218386a2a2518231865021305120321060a882a68653a1526532603221305120321063a4a253a0436432432140214250213064204210321063a140a14021213061203210a052a271215021303210)) = box11439_8_gram19_run0 := by decide +kernel

private def box11439_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram19_run0.bind (run row11439Orientation.signs 10 0x3182813282a6218386a2a2518231865021305120))).map Grid.toRows)
private def box11439_8_gram19_run32 : Option (Grid 12) := box11439_8_gram19_run32Rows.map Grid.ofRows
private theorem box11439_8_gram19_run32_eq : (box11439_8_gram19_run0.bind (run row11439Orientation.signs 10 0x3182813282a6218386a2a2518231865021305120)) = box11439_8_gram19_run32 := by decide +kernel

private theorem box11439_8_gram19_run : box11439_8_gram18_left.bind (run row11439Orientation.signs 42 0x3182813282a6218386a2a2518231865021305120321060a882a68653a1526532603221305120321063a4a253a0436432432140214250213064204210321063a140a14021213061203210a052a271215021303210) = box11439_8_gram19_run32 :=
  run_from_eq row11439Orientation.signs 32 10 0x3182813282a6218386a2a2518231865021305120321060a882a68653a1526532603221305120321063a4a253a0436432432140214250213064204210321063a140a14021213061203210a052a271215021303210 box11439_8_gram19_run0_eq (box11439_8_gram19_run32_eq)

def box11439_8_gram19 : Tree 12 := .close 42 0x3182813282a6218386a2a2518231865021305120321060a882a68653a1526532603221305120321063a4a253a0436432432140214250213064204210321063a140a14021213061203210a052a271215021303210
private theorem box11439_8_gram19_checked : box11439_8_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram19_run (by decide +kernel)

private def box11439_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram18_right.bind (run row11439Orientation.signs 12 0x80a787a580a570a5a785a085a08350838053a052a2718530))).map Grid.toRows)
private def box11439_8_gram20_run0 : Option (Grid 12) := box11439_8_gram20_run0Rows.map Grid.ofRows
private theorem box11439_8_gram20_run0_eq : (box11439_8_gram18_right.bind (run row11439Orientation.signs 12 0x80a787a580a570a5a785a085a08350838053a052a2718530)) = box11439_8_gram20_run0 := by decide +kernel

private theorem box11439_8_gram20_run : box11439_8_gram18_right.bind (run row11439Orientation.signs 12 0x80a787a580a570a5a785a085a08350838053a052a2718530) = box11439_8_gram20_run0 :=
  box11439_8_gram20_run0_eq

def box11439_8_gram20 : Tree 12 := .close 12 0x80a787a580a570a5a785a085a08350838053a052a2718530
private theorem box11439_8_gram20_checked : box11439_8_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram20_run (by decide +kernel)

def box11439_8_gram18 : Tree 12 := .split 13 0xa1835183a0736072215081305183708387538053815085a3a753 0 5 (89874437308788) box11439_8_gram19 box11439_8_gram20
private theorem box11439_8_gram18_checked : box11439_8_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram18_run box11439_8_gram18_left_eq box11439_8_gram18_right_eq box11439_8_gram19_checked box11439_8_gram20_checked

def box11439_8_gram14 : Tree 12 := .split 0 0x0 3 10 (-184002584813056) box11439_8_gram15 box11439_8_gram18
private theorem box11439_8_gram14_checked : box11439_8_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram14_run box11439_8_gram14_left_eq box11439_8_gram14_right_eq box11439_8_gram15_checked box11439_8_gram18_checked

def box11439_8_gram12 : Tree 12 := .split 1 0x5130 3 5 (-91561698861648) box11439_8_gram13 box11439_8_gram14
private theorem box11439_8_gram12_checked : box11439_8_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram12_run box11439_8_gram12_left_eq box11439_8_gram12_right_eq box11439_8_gram13_checked box11439_8_gram14_checked

def box11439_8_gram8 : Tree 12 := .split 1 0x85a3 0 5 (67768221606021) box11439_8_gram9 box11439_8_gram12
private theorem box11439_8_gram8_checked : box11439_8_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram8_run box11439_8_gram8_left_eq box11439_8_gram8_right_eq box11439_8_gram9_checked box11439_8_gram12_checked

private def box11439_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram7_right.bind (run row11439Orientation.signs 6 0x21303270708387a385a3a753))).map Grid.toRows)
private def box11439_8_gram21_run0 : Option (Grid 12) := box11439_8_gram21_run0Rows.map Grid.ofRows
private theorem box11439_8_gram21_run0_eq : (box11439_8_gram7_right.bind (run row11439Orientation.signs 6 0x21303270708387a385a3a753)) = box11439_8_gram21_run0 := by decide +kernel

private theorem box11439_8_gram21_run : box11439_8_gram7_right.bind (run row11439Orientation.signs 6 0x21303270708387a385a3a753) = box11439_8_gram21_run0 :=
  box11439_8_gram21_run0_eq

private def box11439_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram21_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram21_left : Option (Grid 12) := box11439_8_gram21_leftRows.map Grid.ofRows
private theorem box11439_8_gram21_left_eq : splitChild? row11439Orientation.signs box11439_8_gram21_run0 0 0 0 5 (67768221606021) false = box11439_8_gram21_left := by decide +kernel

private def box11439_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram21_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram21_right : Option (Grid 12) := box11439_8_gram21_rightRows.map Grid.ofRows
private theorem box11439_8_gram21_right_eq : splitChild? row11439Orientation.signs box11439_8_gram21_run0 0 0 0 5 (67768221606021) true = box11439_8_gram21_right := by decide +kernel

private def box11439_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram21_left.bind (run row11439Orientation.signs 31 0x312021a551a2a25121305120321021a55183a152a271213053205120321021a5a152a271213051203210a154a18351838150213051203210213032102150))).map Grid.toRows)
private def box11439_8_gram22_run0 : Option (Grid 12) := box11439_8_gram22_run0Rows.map Grid.ofRows
private theorem box11439_8_gram22_run0_eq : (box11439_8_gram21_left.bind (run row11439Orientation.signs 31 0x312021a551a2a25121305120321021a55183a152a271213053205120321021a5a152a271213051203210a154a18351838150213051203210213032102150)) = box11439_8_gram22_run0 := by decide +kernel

private theorem box11439_8_gram22_run : box11439_8_gram21_left.bind (run row11439Orientation.signs 31 0x312021a551a2a25121305120321021a55183a152a271213053205120321021a5a152a271213051203210a154a18351838150213051203210213032102150) = box11439_8_gram22_run0 :=
  box11439_8_gram22_run0_eq

def box11439_8_gram22 : Tree 12 := .close 31 0x312021a551a2a25121305120321021a55183a152a271213053205120321021a5a152a271213051203210a154a18351838150213051203210213032102150
private theorem box11439_8_gram22_checked : box11439_8_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram22_run (by decide +kernel)

private def box11439_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram21_right.bind (run row11439Orientation.signs 5 0x40314350823032707053))).map Grid.toRows)
private def box11439_8_gram23_run0 : Option (Grid 12) := box11439_8_gram23_run0Rows.map Grid.ofRows
private theorem box11439_8_gram23_run0_eq : (box11439_8_gram21_right.bind (run row11439Orientation.signs 5 0x40314350823032707053)) = box11439_8_gram23_run0 := by decide +kernel

private theorem box11439_8_gram23_run : box11439_8_gram21_right.bind (run row11439Orientation.signs 5 0x40314350823032707053) = box11439_8_gram23_run0 :=
  box11439_8_gram23_run0_eq

private def box11439_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram23_run0 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box11439_8_gram23_left : Option (Grid 12) := box11439_8_gram23_leftRows.map Grid.ofRows
private theorem box11439_8_gram23_left_eq : splitChild? row11439Orientation.signs box11439_8_gram23_run0 0 0 3 5 (-91561698861648) false = box11439_8_gram23_left := by decide +kernel

private def box11439_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram23_run0 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box11439_8_gram23_right : Option (Grid 12) := box11439_8_gram23_rightRows.map Grid.ofRows
private theorem box11439_8_gram23_right_eq : splitChild? row11439Orientation.signs box11439_8_gram23_run0 0 0 3 5 (-91561698861648) true = box11439_8_gram23_right := by decide +kernel

private def box11439_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram23_left.bind (run row11439Orientation.signs 32 0x80a5a085a0835082a0528052a271827187a085a08230213032102187a08782a570a570838753a043a052a2714031431085a3a183a073a753405340314350815085305130))).map Grid.toRows)
private def box11439_8_gram24_run0 : Option (Grid 12) := box11439_8_gram24_run0Rows.map Grid.ofRows
private theorem box11439_8_gram24_run0_eq : (box11439_8_gram23_left.bind (run row11439Orientation.signs 32 0x80a5a085a0835082a0528052a271827187a085a08230213032102187a08782a570a570838753a043a052a2714031431085a3a183a073a753405340314350815085305130)) = box11439_8_gram24_run0 := by decide +kernel

private def box11439_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram24_run0.bind (run row11439Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box11439_8_gram24_run32 : Option (Grid 12) := box11439_8_gram24_run32Rows.map Grid.ofRows
private theorem box11439_8_gram24_run32_eq : (box11439_8_gram24_run0.bind (run row11439Orientation.signs 2 0x80a5a085)) = box11439_8_gram24_run32 := by decide +kernel

private theorem box11439_8_gram24_run : box11439_8_gram23_left.bind (run row11439Orientation.signs 34 0x80a5a085a0835082a0528052a271827187a085a08230213032102187a08782a570a570838753a043a052a2714031431085a3a183a073a753405340314350815085305130) = box11439_8_gram24_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0x80a5a085a0835082a0528052a271827187a085a08230213032102187a08782a570a570838753a043a052a2714031431085a3a183a073a753405340314350815085305130 box11439_8_gram24_run0_eq (box11439_8_gram24_run32_eq)

def box11439_8_gram24 : Tree 12 := .close 34 0x80a5a085a0835082a0528052a271827187a085a08230213032102187a08782a570a570838753a043a052a2714031431085a3a183a073a753405340314350815085305130
private theorem box11439_8_gram24_checked : box11439_8_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram24_run (by decide +kernel)

private def box11439_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram23_right.bind (run row11439Orientation.signs 10 0x51838170213070838753327085a3708387537053))).map Grid.toRows)
private def box11439_8_gram25_run0 : Option (Grid 12) := box11439_8_gram25_run0Rows.map Grid.ofRows
private theorem box11439_8_gram25_run0_eq : (box11439_8_gram23_right.bind (run row11439Orientation.signs 10 0x51838170213070838753327085a3708387537053)) = box11439_8_gram25_run0 := by decide +kernel

private theorem box11439_8_gram25_run : box11439_8_gram23_right.bind (run row11439Orientation.signs 10 0x51838170213070838753327085a3708387537053) = box11439_8_gram25_run0 :=
  box11439_8_gram25_run0_eq

private def box11439_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram25_run0 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box11439_8_gram25_left : Option (Grid 12) := box11439_8_gram25_leftRows.map Grid.ofRows
private theorem box11439_8_gram25_left_eq : splitChild? row11439Orientation.signs box11439_8_gram25_run0 0 0 3 10 (-137782141837352) false = box11439_8_gram25_left := by decide +kernel

private def box11439_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram25_run0 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box11439_8_gram25_right : Option (Grid 12) := box11439_8_gram25_rightRows.map Grid.ofRows
private theorem box11439_8_gram25_right_eq : splitChild? row11439Orientation.signs box11439_8_gram25_run0 0 0 3 10 (-137782141837352) true = box11439_8_gram25_right := by decide +kernel

private def box11439_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram25_left.bind (run row11439Orientation.signs 32 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172214021303210825340a1a150214082302130321072a5a18340a1a271215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753))).map Grid.toRows)
private def box11439_8_gram26_run0 : Option (Grid 12) := box11439_8_gram26_run0Rows.map Grid.ofRows
private theorem box11439_8_gram26_run0_eq : (box11439_8_gram25_left.bind (run row11439Orientation.signs 32 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172214021303210825340a1a150214082302130321072a5a18340a1a271215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753)) = box11439_8_gram26_run0 := by decide +kernel

private def box11439_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram26_run0.bind (run row11439Orientation.signs 32 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172))).map Grid.toRows)
private def box11439_8_gram26_run32 : Option (Grid 12) := box11439_8_gram26_run32Rows.map Grid.ofRows
private theorem box11439_8_gram26_run32_eq : (box11439_8_gram26_run0.bind (run row11439Orientation.signs 32 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172)) = box11439_8_gram26_run32 := by decide +kernel

private def box11439_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram26_run32.bind (run row11439Orientation.signs 10 0x72a5a0738073a172703270a1a271a72171302130))).map Grid.toRows)
private def box11439_8_gram26_run64 : Option (Grid 12) := box11439_8_gram26_run64Rows.map Grid.ofRows
private theorem box11439_8_gram26_run64_eq : (box11439_8_gram26_run32.bind (run row11439Orientation.signs 10 0x72a5a0738073a172703270a1a271a72171302130)) = box11439_8_gram26_run64 := by decide +kernel

private theorem box11439_8_gram26_run : box11439_8_gram25_left.bind (run row11439Orientation.signs 74 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172214021303210825340a1a150214082302130321072a5a18340a1a271215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753) = box11439_8_gram26_run64 :=
  run_from_eq row11439Orientation.signs 32 42 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172214021303210825340a1a150214082302130321072a5a18340a1a271215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753 box11439_8_gram26_run0_eq (run_from_eq row11439Orientation.signs 32 10 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172 box11439_8_gram26_run32_eq (box11439_8_gram26_run64_eq))

private def box11439_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram26_run64 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11439_8_gram26_left : Option (Grid 12) := box11439_8_gram26_leftRows.map Grid.ofRows
private theorem box11439_8_gram26_left_eq : splitChild? row11439Orientation.signs box11439_8_gram26_run64 0 0 0 5 (90536815209986) false = box11439_8_gram26_left := by decide +kernel

private def box11439_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram26_run64 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11439_8_gram26_right : Option (Grid 12) := box11439_8_gram26_rightRows.map Grid.ofRows
private theorem box11439_8_gram26_right_eq : splitChild? row11439Orientation.signs box11439_8_gram26_run64 0 0 0 5 (90536815209986) true = box11439_8_gram26_right := by decide +kernel

private def box11439_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram26_left.bind (run row11439Orientation.signs 32 0xa421a13021303210a47521a4a043a042743272a142a140a1a271a721432140214250a1502150713021305120321072a5a4757083a07387537453a052703240a1a72174214321402185a051a0a4504250325021507130))).map Grid.toRows)
private def box11439_8_gram27_run0 : Option (Grid 12) := box11439_8_gram27_run0Rows.map Grid.ofRows
private theorem box11439_8_gram27_run0_eq : (box11439_8_gram26_left.bind (run row11439Orientation.signs 32 0xa421a13021303210a47521a4a043a042743272a142a140a1a271a721432140214250a1502150713021305120321072a5a4757083a07387537453a052703240a1a72174214321402185a051a0a4504250325021507130)) = box11439_8_gram27_run0 := by decide +kernel

private def box11439_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram27_run0.bind (run row11439Orientation.signs 11 0xa421a13021303210a47521a4a043a042743272a142a1))).map Grid.toRows)
private def box11439_8_gram27_run32 : Option (Grid 12) := box11439_8_gram27_run32Rows.map Grid.ofRows
private theorem box11439_8_gram27_run32_eq : (box11439_8_gram27_run0.bind (run row11439Orientation.signs 11 0xa421a13021303210a47521a4a043a042743272a142a1)) = box11439_8_gram27_run32 := by decide +kernel

private theorem box11439_8_gram27_run : box11439_8_gram26_left.bind (run row11439Orientation.signs 43 0xa421a13021303210a47521a4a043a042743272a142a140a1a271a721432140214250a1502150713021305120321072a5a4757083a07387537453a052703240a1a72174214321402185a051a0a4504250325021507130) = box11439_8_gram27_run32 :=
  run_from_eq row11439Orientation.signs 32 11 0xa421a13021303210a47521a4a043a042743272a142a140a1a271a721432140214250a1502150713021305120321072a5a4757083a07387537453a052703240a1a72174214321402185a051a0a4504250325021507130 box11439_8_gram27_run0_eq (box11439_8_gram27_run32_eq)

def box11439_8_gram27 : Tree 12 := .close 43 0xa421a13021303210a47521a4a043a042743272a142a140a1a271a721432140214250a1502150713021305120321072a5a4757083a07387537453a052703240a1a72174214321402185a051a0a4504250325021507130
private theorem box11439_8_gram27_checked : box11439_8_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram27_run (by decide +kernel)

private def box11439_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram26_right.bind (run row11439Orientation.signs 6 0xa085a0838053a05285a08530))).map Grid.toRows)
private def box11439_8_gram28_run0 : Option (Grid 12) := box11439_8_gram28_run0Rows.map Grid.ofRows
private theorem box11439_8_gram28_run0_eq : (box11439_8_gram26_right.bind (run row11439Orientation.signs 6 0xa085a0838053a05285a08530)) = box11439_8_gram28_run0 := by decide +kernel

private theorem box11439_8_gram28_run : box11439_8_gram26_right.bind (run row11439Orientation.signs 6 0xa085a0838053a05285a08530) = box11439_8_gram28_run0 :=
  box11439_8_gram28_run0_eq

def box11439_8_gram28 : Tree 12 := .close 6 0xa085a0838053a05285a08530
private theorem box11439_8_gram28_checked : box11439_8_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram28_run (by decide +kernel)

def box11439_8_gram26 : Tree 12 := .split 74 0x72a5a0738073a172703270a1a271a72171302130321072a5a172703270a1a271a72171302130321072a5a172703270a1a271a721713021303210a1727032a27171302130321072a57032a2712130321051838172214021303210825340a1a150214082302130321072a5a18340a1a271215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753 0 5 (90536815209986) box11439_8_gram27 box11439_8_gram28
private theorem box11439_8_gram26_checked : box11439_8_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram26_run box11439_8_gram26_left_eq box11439_8_gram26_right_eq box11439_8_gram27_checked box11439_8_gram28_checked

private def box11439_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram25_right.bind (run row11439Orientation.signs 8 0x723032a570838753a27185a3a183a753))).map Grid.toRows)
private def box11439_8_gram29_run0 : Option (Grid 12) := box11439_8_gram29_run0Rows.map Grid.ofRows
private theorem box11439_8_gram29_run0_eq : (box11439_8_gram25_right.bind (run row11439Orientation.signs 8 0x723032a570838753a27185a3a183a753)) = box11439_8_gram29_run0 := by decide +kernel

private theorem box11439_8_gram29_run : box11439_8_gram25_right.bind (run row11439Orientation.signs 8 0x723032a570838753a27185a3a183a753) = box11439_8_gram29_run0 :=
  box11439_8_gram29_run0_eq

def box11439_8_gram29 : Tree 12 := .close 8 0x723032a570838753a27185a3a183a753
private theorem box11439_8_gram29_checked : box11439_8_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram29_run (by decide +kernel)

def box11439_8_gram25 : Tree 12 := .split 10 0x51838170213070838753327085a3708387537053 3 10 (-137782141837352) box11439_8_gram26 box11439_8_gram29
private theorem box11439_8_gram25_checked : box11439_8_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram25_run box11439_8_gram25_left_eq box11439_8_gram25_right_eq box11439_8_gram26_checked box11439_8_gram29_checked

def box11439_8_gram23 : Tree 12 := .split 5 0x40314350823032707053 3 5 (-91561698861648) box11439_8_gram24 box11439_8_gram25
private theorem box11439_8_gram23_checked : box11439_8_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram23_run box11439_8_gram23_left_eq box11439_8_gram23_right_eq box11439_8_gram24_checked box11439_8_gram25_checked

def box11439_8_gram21 : Tree 12 := .split 6 0x21303270708387a385a3a753 0 5 (67768221606021) box11439_8_gram22 box11439_8_gram23
private theorem box11439_8_gram21_checked : box11439_8_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram21_run box11439_8_gram21_left_eq box11439_8_gram21_right_eq box11439_8_gram22_checked box11439_8_gram23_checked

def box11439_8_gram7 : Tree 12 := .split 1 0x4253 3 10 (-160892363325204) box11439_8_gram8 box11439_8_gram21
theorem box11439_8_gram7_checked : box11439_8_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram7_run box11439_8_gram7_left_eq box11439_8_gram7_right_eq box11439_8_gram8_checked box11439_8_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
