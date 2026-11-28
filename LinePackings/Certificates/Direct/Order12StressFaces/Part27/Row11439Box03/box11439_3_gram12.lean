module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

/-! # Gram checks for row 11439 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_3_gram12_run : box11439_3_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram2_right

private def box11439_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram2_right 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11439_3_gram12_left : Option (Grid 12) := box11439_3_gram12_leftRows.map Grid.ofRows
private theorem box11439_3_gram12_left_eq : splitChild? row11439Orientation.signs box11439_3_gram2_right 0 0 0 5 (63937605559042) false = box11439_3_gram12_left := by decide +kernel

private def box11439_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram2_right 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11439_3_gram12_right : Option (Grid 12) := box11439_3_gram12_rightRows.map Grid.ofRows
private theorem box11439_3_gram12_right_eq : splitChild? row11439Orientation.signs box11439_3_gram2_right 0 0 0 5 (63937605559042) true = box11439_3_gram12_right := by decide +kernel

private def box11439_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram12_left.bind (run row11439Orientation.signs 32 0x853185a081508530513053205120321085a35073a053a043a352a0527032a2714051432121507230713051303210a154a1835073a75342537053703242517051815021305320512032102130321021505130))).map Grid.toRows)
private def box11439_3_gram13_run0 : Option (Grid 12) := box11439_3_gram13_run0Rows.map Grid.ofRows
private theorem box11439_3_gram13_run0_eq : (box11439_3_gram12_left.bind (run row11439Orientation.signs 32 0x853185a081508530513053205120321085a35073a053a043a352a0527032a2714051432121507230713051303210a154a1835073a75342537053703242517051815021305320512032102130321021505130)) = box11439_3_gram13_run0 := by decide +kernel

private def box11439_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram13_run0.bind (run row11439Orientation.signs 9 0x853185a081508530513053205120321085a3))).map Grid.toRows)
private def box11439_3_gram13_run32 : Option (Grid 12) := box11439_3_gram13_run32Rows.map Grid.ofRows
private theorem box11439_3_gram13_run32_eq : (box11439_3_gram13_run0.bind (run row11439Orientation.signs 9 0x853185a081508530513053205120321085a3)) = box11439_3_gram13_run32 := by decide +kernel

private theorem box11439_3_gram13_run : box11439_3_gram12_left.bind (run row11439Orientation.signs 41 0x853185a081508530513053205120321085a35073a053a043a352a0527032a2714051432121507230713051303210a154a1835073a75342537053703242517051815021305320512032102130321021505130) = box11439_3_gram13_run32 :=
  run_from_eq row11439Orientation.signs 32 9 0x853185a081508530513053205120321085a35073a053a043a352a0527032a2714051432121507230713051303210a154a1835073a75342537053703242517051815021305320512032102130321021505130 box11439_3_gram13_run0_eq (box11439_3_gram13_run32_eq)

def box11439_3_gram13 : Tree 12 := .close 41 0x853185a081508530513053205120321085a35073a053a043a352a0527032a2714051432121507230713051303210a154a1835073a75342537053703242517051815021305320512032102130321021505130
private theorem box11439_3_gram13_checked : box11439_3_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram13_run (by decide +kernel)

private theorem box11439_3_gram14_run : box11439_3_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram12_right

private def box11439_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram12_right 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box11439_3_gram14_left : Option (Grid 12) := box11439_3_gram14_leftRows.map Grid.ofRows
private theorem box11439_3_gram14_left_eq : splitChild? row11439Orientation.signs box11439_3_gram12_right 0 0 3 10 (-158156286363845) false = box11439_3_gram14_left := by decide +kernel

private def box11439_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram12_right 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box11439_3_gram14_right : Option (Grid 12) := box11439_3_gram14_rightRows.map Grid.ofRows
private theorem box11439_3_gram14_right_eq : splitChild? row11439Orientation.signs box11439_3_gram12_right 0 0 3 10 (-158156286363845) true = box11439_3_gram14_right := by decide +kernel

private def box11439_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753))).map Grid.toRows)
private def box11439_3_gram15_run0 : Option (Grid 12) := box11439_3_gram15_run0Rows.map Grid.ofRows
private theorem box11439_3_gram15_run0_eq : (box11439_3_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753)) = box11439_3_gram15_run0 := by decide +kernel

private theorem box11439_3_gram15_run : box11439_3_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753) = box11439_3_gram15_run0 :=
  box11439_3_gram15_run0_eq

private def box11439_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram15_run0 0 0 3 5 (-60336350429822) false).map Grid.toRows)
private def box11439_3_gram15_left : Option (Grid 12) := box11439_3_gram15_leftRows.map Grid.ofRows
private theorem box11439_3_gram15_left_eq : splitChild? row11439Orientation.signs box11439_3_gram15_run0 0 0 3 5 (-60336350429822) false = box11439_3_gram15_left := by decide +kernel

private def box11439_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram15_run0 0 0 3 5 (-60336350429822) true).map Grid.toRows)
private def box11439_3_gram15_right : Option (Grid 12) := box11439_3_gram15_rightRows.map Grid.ofRows
private theorem box11439_3_gram15_right_eq : splitChild? row11439Orientation.signs box11439_3_gram15_run0 0 0 3 5 (-60336350429822) true = box11439_3_gram15_right := by decide +kernel

private def box11439_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_3_gram16_run0 : Option (Grid 12) := box11439_3_gram16_run0Rows.map Grid.ofRows
private theorem box11439_3_gram16_run0_eq : (box11439_3_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_3_gram16_run0 := by decide +kernel

private theorem box11439_3_gram16_run : box11439_3_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_3_gram16_run0 :=
  box11439_3_gram16_run0_eq

private def box11439_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram16_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11439_3_gram16_left : Option (Grid 12) := box11439_3_gram16_leftRows.map Grid.ofRows
private theorem box11439_3_gram16_left_eq : splitChild? row11439Orientation.signs box11439_3_gram16_run0 0 0 0 5 (87492275760242) false = box11439_3_gram16_left := by decide +kernel

private def box11439_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram16_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11439_3_gram16_right : Option (Grid 12) := box11439_3_gram16_rightRows.map Grid.ofRows
private theorem box11439_3_gram16_right_eq : splitChild? row11439Orientation.signs box11439_3_gram16_run0 0 0 0 5 (87492275760242) true = box11439_3_gram16_right := by decide +kernel

private def box11439_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram16_left.bind (run row11439Orientation.signs 26 0x7032403143214350425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130))).map Grid.toRows)
private def box11439_3_gram17_run0 : Option (Grid 12) := box11439_3_gram17_run0Rows.map Grid.ofRows
private theorem box11439_3_gram17_run0_eq : (box11439_3_gram16_left.bind (run row11439Orientation.signs 26 0x7032403143214350425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130)) = box11439_3_gram17_run0 := by decide +kernel

private theorem box11439_3_gram17_run : box11439_3_gram16_left.bind (run row11439Orientation.signs 26 0x7032403143214350425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130) = box11439_3_gram17_run0 :=
  box11439_3_gram17_run0_eq

private def box11439_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram17_run0 0 0 3 10 (-181710956565045) false).map Grid.toRows)
private def box11439_3_gram17_left : Option (Grid 12) := box11439_3_gram17_leftRows.map Grid.ofRows
private theorem box11439_3_gram17_left_eq : splitChild? row11439Orientation.signs box11439_3_gram17_run0 0 0 3 10 (-181710956565045) false = box11439_3_gram17_left := by decide +kernel

private def box11439_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram17_run0 0 0 3 10 (-181710956565045) true).map Grid.toRows)
private def box11439_3_gram17_right : Option (Grid 12) := box11439_3_gram17_rightRows.map Grid.ofRows
private theorem box11439_3_gram17_right_eq : splitChild? row11439Orientation.signs box11439_3_gram17_run0 0 0 3 10 (-181710956565045) true = box11439_3_gram17_right := by decide +kernel

private def box11439_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram17_left.bind (run row11439Orientation.signs 29 0x63a47032432121306420321060322130321063a44321213064203210425040a1a071a183a0736072215051837083815087a385a3a753a052a271))).map Grid.toRows)
private def box11439_3_gram18_run0 : Option (Grid 12) := box11439_3_gram18_run0Rows.map Grid.ofRows
private theorem box11439_3_gram18_run0_eq : (box11439_3_gram17_left.bind (run row11439Orientation.signs 29 0x63a47032432121306420321060322130321063a44321213064203210425040a1a071a183a0736072215051837083815087a385a3a753a052a271)) = box11439_3_gram18_run0 := by decide +kernel

private theorem box11439_3_gram18_run : box11439_3_gram17_left.bind (run row11439Orientation.signs 29 0x63a47032432121306420321060322130321063a44321213064203210425040a1a071a183a0736072215051837083815087a385a3a753a052a271) = box11439_3_gram18_run0 :=
  box11439_3_gram18_run0_eq

private def box11439_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram18_run0 0 0 3 5 (-82090393066412) false).map Grid.toRows)
private def box11439_3_gram18_left : Option (Grid 12) := box11439_3_gram18_leftRows.map Grid.ofRows
private theorem box11439_3_gram18_left_eq : splitChild? row11439Orientation.signs box11439_3_gram18_run0 0 0 3 5 (-82090393066412) false = box11439_3_gram18_left := by decide +kernel

private def box11439_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram18_run0 0 0 3 5 (-82090393066412) true).map Grid.toRows)
private def box11439_3_gram18_right : Option (Grid 12) := box11439_3_gram18_rightRows.map Grid.ofRows
private theorem box11439_3_gram18_right_eq : splitChild? row11439Orientation.signs box11439_3_gram18_run0 0 0 3 5 (-82090393066412) true = box11439_3_gram18_right := by decide +kernel

private def box11439_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram18_left.bind (run row11439Orientation.signs 4 0x853053a885a38530))).map Grid.toRows)
private def box11439_3_gram19_run0 : Option (Grid 12) := box11439_3_gram19_run0Rows.map Grid.ofRows
private theorem box11439_3_gram19_run0_eq : (box11439_3_gram18_left.bind (run row11439Orientation.signs 4 0x853053a885a38530)) = box11439_3_gram19_run0 := by decide +kernel

private theorem box11439_3_gram19_run : box11439_3_gram18_left.bind (run row11439Orientation.signs 4 0x853053a885a38530) = box11439_3_gram19_run0 :=
  box11439_3_gram19_run0_eq

def box11439_3_gram19 : Tree 12 := .close 4 0x853053a885a38530
private theorem box11439_3_gram19_checked : box11439_3_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram19_run (by decide +kernel)

private def box11439_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram18_right.bind (run row11439Orientation.signs 32 0x32812130321082a62183865365826532813263a1823121502130321082a6518386726172a152713276a1a271823186708150713021306120321076a582a585a3a753705361726032a271215051305120))).map Grid.toRows)
private def box11439_3_gram20_run0 : Option (Grid 12) := box11439_3_gram20_run0Rows.map Grid.ofRows
private theorem box11439_3_gram20_run0_eq : (box11439_3_gram18_right.bind (run row11439Orientation.signs 32 0x32812130321082a62183865365826532813263a1823121502130321082a6518386726172a152713276a1a271823186708150713021306120321076a582a585a3a753705361726032a271215051305120)) = box11439_3_gram20_run0 := by decide +kernel

private def box11439_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram20_run0.bind (run row11439Orientation.signs 8 0x32812130321082a62183865365826532))).map Grid.toRows)
private def box11439_3_gram20_run32 : Option (Grid 12) := box11439_3_gram20_run32Rows.map Grid.ofRows
private theorem box11439_3_gram20_run32_eq : (box11439_3_gram20_run0.bind (run row11439Orientation.signs 8 0x32812130321082a62183865365826532)) = box11439_3_gram20_run32 := by decide +kernel

private theorem box11439_3_gram20_run : box11439_3_gram18_right.bind (run row11439Orientation.signs 40 0x32812130321082a62183865365826532813263a1823121502130321082a6518386726172a152713276a1a271823186708150713021306120321076a582a585a3a753705361726032a271215051305120) = box11439_3_gram20_run32 :=
  run_from_eq row11439Orientation.signs 32 8 0x32812130321082a62183865365826532813263a1823121502130321082a6518386726172a152713276a1a271823186708150713021306120321076a582a585a3a753705361726032a271215051305120 box11439_3_gram20_run0_eq (box11439_3_gram20_run32_eq)

def box11439_3_gram20 : Tree 12 := .close 40 0x32812130321082a62183865365826532813263a1823121502130321082a6518386726172a152713276a1a271823186708150713021306120321076a582a585a3a753705361726032a271215051305120
private theorem box11439_3_gram20_checked : box11439_3_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram20_run (by decide +kernel)

def box11439_3_gram18 : Tree 12 := .split 29 0x63a47032432121306420321060322130321063a44321213064203210425040a1a071a183a0736072215051837083815087a385a3a753a052a271 3 5 (-82090393066412) box11439_3_gram19 box11439_3_gram20
private theorem box11439_3_gram18_checked : box11439_3_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram18_run box11439_3_gram18_left_eq box11439_3_gram18_right_eq box11439_3_gram19_checked box11439_3_gram20_checked

private def box11439_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram17_right.bind (run row11439Orientation.signs 32 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130512032109143a04340a1432185a051a0425021303210a04340a1432142502150a18351838073a04340a1815093a887a385a3a183a043a052a271403143214250))).map Grid.toRows)
private def box11439_3_gram21_run0 : Option (Grid 12) := box11439_3_gram21_run0Rows.map Grid.ofRows
private theorem box11439_3_gram21_run0_eq : (box11439_3_gram17_right.bind (run row11439Orientation.signs 32 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130512032109143a04340a1432185a051a0425021303210a04340a1432142502150a18351838073a04340a1815093a887a385a3a183a043a052a271403143214250)) = box11439_3_gram21_run0 := by decide +kernel

private def box11439_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram21_run0.bind (run row11439Orientation.signs 32 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130))).map Grid.toRows)
private def box11439_3_gram21_run32 : Option (Grid 12) := box11439_3_gram21_run32Rows.map Grid.ofRows
private theorem box11439_3_gram21_run32_eq : (box11439_3_gram21_run0.bind (run row11439Orientation.signs 32 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130)) = box11439_3_gram21_run32 := by decide +kernel

private def box11439_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram21_run32.bind (run row11439Orientation.signs 32 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a04365826532))).map Grid.toRows)
private def box11439_3_gram21_run64 : Option (Grid 12) := box11439_3_gram21_run64Rows.map Grid.ofRows
private theorem box11439_3_gram21_run64_eq : (box11439_3_gram21_run32.bind (run row11439Orientation.signs 32 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a04365826532)) = box11439_3_gram21_run64 := by decide +kernel

private def box11439_3_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram21_run64.bind (run row11439Orientation.signs 3 0x3296938563a4))).map Grid.toRows)
private def box11439_3_gram21_run96 : Option (Grid 12) := box11439_3_gram21_run96Rows.map Grid.ofRows
private theorem box11439_3_gram21_run96_eq : (box11439_3_gram21_run64.bind (run row11439Orientation.signs 3 0x3296938563a4)) = box11439_3_gram21_run96 := by decide +kernel

private theorem box11439_3_gram21_run : box11439_3_gram17_right.bind (run row11439Orientation.signs 99 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130512032109143a04340a1432185a051a0425021303210a04340a1432142502150a18351838073a04340a1815093a887a385a3a183a043a052a271403143214250) = box11439_3_gram21_run96 :=
  run_from_eq row11439Orientation.signs 32 67 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130512032109143a04340a1432185a051a0425021303210a04340a1432142502150a18351838073a04340a1815093a887a385a3a183a043a052a271403143214250 box11439_3_gram21_run0_eq (run_from_eq row11439Orientation.signs 32 35 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130 box11439_3_gram21_run32_eq (run_from_eq row11439Orientation.signs 32 3 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a04365826532 box11439_3_gram21_run64_eq (box11439_3_gram21_run96_eq)))

def box11439_3_gram21 : Tree 12 := .close 99 0x3296938563a46394965395439243658293829532643242a18231432185a065a064a08650a450215021306320321060a892b682a6b27686a463a4807387539243a043658265326432703276a142a18231a7214321402185a084a051a02150213064206120321082a563a4a04365a2645242a1a251a24192414321402151a04250a15021502130512032109143a04340a1432185a051a0425021303210a04340a1432142502150a18351838073a04340a1815093a887a385a3a183a043a052a271403143214250
private theorem box11439_3_gram21_checked : box11439_3_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram21_run (by decide +kernel)

def box11439_3_gram17 : Tree 12 := .split 26 0x7032403143214350425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130 3 10 (-181710956565045) box11439_3_gram18 box11439_3_gram21
private theorem box11439_3_gram17_checked : box11439_3_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram17_run box11439_3_gram17_left_eq box11439_3_gram17_right_eq box11439_3_gram18_checked box11439_3_gram21_checked

private def box11439_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram16_right.bind (run row11439Orientation.signs 9 0xa052a271a183705340538150215085305130))).map Grid.toRows)
private def box11439_3_gram22_run0 : Option (Grid 12) := box11439_3_gram22_run0Rows.map Grid.ofRows
private theorem box11439_3_gram22_run0_eq : (box11439_3_gram16_right.bind (run row11439Orientation.signs 9 0xa052a271a183705340538150215085305130)) = box11439_3_gram22_run0 := by decide +kernel

private theorem box11439_3_gram22_run : box11439_3_gram16_right.bind (run row11439Orientation.signs 9 0xa052a271a183705340538150215085305130) = box11439_3_gram22_run0 :=
  box11439_3_gram22_run0_eq

private def box11439_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram22_run0 0 0 3 10 (-181710956565045) false).map Grid.toRows)
private def box11439_3_gram22_left : Option (Grid 12) := box11439_3_gram22_leftRows.map Grid.ofRows
private theorem box11439_3_gram22_left_eq : splitChild? row11439Orientation.signs box11439_3_gram22_run0 0 0 3 10 (-181710956565045) false = box11439_3_gram22_left := by decide +kernel

private def box11439_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram22_run0 0 0 3 10 (-181710956565045) true).map Grid.toRows)
private def box11439_3_gram22_right : Option (Grid 12) := box11439_3_gram22_rightRows.map Grid.ofRows
private theorem box11439_3_gram22_right_eq : splitChild? row11439Orientation.signs box11439_3_gram22_run0 0 0 3 10 (-181710956565045) true = box11439_3_gram22_right := by decide +kernel

private def box11439_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram22_left.bind (run row11439Orientation.signs 32 0x63a4432132402130642060324250324063a440a143216420a183a0738172a7838732825042502130321040a18271823021303210a0736072215082a561a3a18351837083a052a271815087a385a3a183a753))).map Grid.toRows)
private def box11439_3_gram23_run0 : Option (Grid 12) := box11439_3_gram23_run0Rows.map Grid.ofRows
private theorem box11439_3_gram23_run0_eq : (box11439_3_gram22_left.bind (run row11439Orientation.signs 32 0x63a4432132402130642060324250324063a440a143216420a183a0738172a7838732825042502130321040a18271823021303210a0736072215082a561a3a18351837083a052a271815087a385a3a183a753)) = box11439_3_gram23_run0 := by decide +kernel

private def box11439_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram23_run0.bind (run row11439Orientation.signs 9 0x63a4432132402130642060324250324063a4))).map Grid.toRows)
private def box11439_3_gram23_run32 : Option (Grid 12) := box11439_3_gram23_run32Rows.map Grid.ofRows
private theorem box11439_3_gram23_run32_eq : (box11439_3_gram23_run0.bind (run row11439Orientation.signs 9 0x63a4432132402130642060324250324063a4)) = box11439_3_gram23_run32 := by decide +kernel

private theorem box11439_3_gram23_run : box11439_3_gram22_left.bind (run row11439Orientation.signs 41 0x63a4432132402130642060324250324063a440a143216420a183a0738172a7838732825042502130321040a18271823021303210a0736072215082a561a3a18351837083a052a271815087a385a3a183a753) = box11439_3_gram23_run32 :=
  run_from_eq row11439Orientation.signs 32 9 0x63a4432132402130642060324250324063a440a143216420a183a0738172a7838732825042502130321040a18271823021303210a0736072215082a561a3a18351837083a052a271815087a385a3a183a753 box11439_3_gram23_run0_eq (box11439_3_gram23_run32_eq)

private def box11439_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram23_run32 0 0 3 5 (-82090393066412) false).map Grid.toRows)
private def box11439_3_gram23_left : Option (Grid 12) := box11439_3_gram23_leftRows.map Grid.ofRows
private theorem box11439_3_gram23_left_eq : splitChild? row11439Orientation.signs box11439_3_gram23_run32 0 0 3 5 (-82090393066412) false = box11439_3_gram23_left := by decide +kernel

private def box11439_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram23_run32 0 0 3 5 (-82090393066412) true).map Grid.toRows)
private def box11439_3_gram23_right : Option (Grid 12) := box11439_3_gram23_rightRows.map Grid.ofRows
private theorem box11439_3_gram23_right_eq : splitChild? row11439Orientation.signs box11439_3_gram23_run32 0 0 3 5 (-82090393066412) true = box11439_3_gram23_right := by decide +kernel

private def box11439_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530))).map Grid.toRows)
private def box11439_3_gram24_run0 : Option (Grid 12) := box11439_3_gram24_run0Rows.map Grid.ofRows
private theorem box11439_3_gram24_run0_eq : (box11439_3_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530)) = box11439_3_gram24_run0 := by decide +kernel

private theorem box11439_3_gram24_run : box11439_3_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530) = box11439_3_gram24_run0 :=
  box11439_3_gram24_run0_eq

def box11439_3_gram24 : Tree 12 := .close 6 0xa87585a3a783a75387538530
private theorem box11439_3_gram24_checked : box11439_3_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram24_run (by decide +kernel)

private def box11439_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram23_right.bind (run row11439Orientation.signs 32 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a07386726172603276a1825042503250215071302130321063a45183708387538053617276a140a143212150813021306420612082a585a35183a0738073a7537053603232402130))).map Grid.toRows)
private def box11439_3_gram25_run0 : Option (Grid 12) := box11439_3_gram25_run0Rows.map Grid.ofRows
private theorem box11439_3_gram25_run0_eq : (box11439_3_gram23_right.bind (run row11439Orientation.signs 32 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a07386726172603276a1825042503250215071302130321063a45183708387538053617276a140a143212150813021306420612082a585a35183a0738073a7537053603232402130)) = box11439_3_gram25_run0 := by decide +kernel

private def box11439_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram25_run0.bind (run row11439Orientation.signs 32 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a073867261726032))).map Grid.toRows)
private def box11439_3_gram25_run32 : Option (Grid 12) := box11439_3_gram25_run32Rows.map Grid.ofRows
private theorem box11439_3_gram25_run32_eq : (box11439_3_gram25_run0.bind (run row11439Orientation.signs 32 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a073867261726032)) = box11439_3_gram25_run32 := by decide +kernel

private def box11439_3_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram25_run32.bind (run row11439Orientation.signs 3 0x852082a68653))).map Grid.toRows)
private def box11439_3_gram25_run64 : Option (Grid 12) := box11439_3_gram25_run64Rows.map Grid.ofRows
private theorem box11439_3_gram25_run64_eq : (box11439_3_gram25_run32.bind (run row11439Orientation.signs 3 0x852082a68653)) = box11439_3_gram25_run64 := by decide +kernel

private theorem box11439_3_gram25_run : box11439_3_gram23_right.bind (run row11439Orientation.signs 67 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a07386726172603276a1825042503250215071302130321063a45183708387538053617276a140a143212150813021306420612082a585a35183a0738073a7537053603232402130) = box11439_3_gram25_run64 :=
  run_from_eq row11439Orientation.signs 32 35 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a07386726172603276a1825042503250215071302130321063a45183708387538053617276a140a143212150813021306420612082a585a35183a0738073a7537053603232402130 box11439_3_gram25_run0_eq (run_from_eq row11439Orientation.signs 32 3 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a073867261726032 box11439_3_gram25_run32_eq (box11439_3_gram25_run64_eq))

def box11439_3_gram25 : Tree 12 := .close 67 0x852082a686536582805265a08250852060a882a6638563a48653658265326432432165a021306520321060a882a663a4867276a1432121306420321060a8a07386726172603276a1825042503250215071302130321063a45183708387538053617276a140a143212150813021306420612082a585a35183a0738073a7537053603232402130
private theorem box11439_3_gram25_checked : box11439_3_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram25_run (by decide +kernel)

def box11439_3_gram23 : Tree 12 := .split 41 0x63a4432132402130642060324250324063a440a143216420a183a0738172a7838732825042502130321040a18271823021303210a0736072215082a561a3a18351837083a052a271815087a385a3a183a753 3 5 (-82090393066412) box11439_3_gram24 box11439_3_gram25
private theorem box11439_3_gram23_checked : box11439_3_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram23_run box11439_3_gram23_left_eq box11439_3_gram23_right_eq box11439_3_gram24_checked box11439_3_gram25_checked

private def box11439_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram22_right.bind (run row11439Orientation.signs 32 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a0425021306420321021a4a04340a1a2414321425082302130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815093a887a385a3a183a073a753))).map Grid.toRows)
private def box11439_3_gram26_run0 : Option (Grid 12) := box11439_3_gram26_run0Rows.map Grid.ofRows
private theorem box11439_3_gram26_run0_eq : (box11439_3_gram22_right.bind (run row11439Orientation.signs 32 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a0425021306420321021a4a04340a1a2414321425082302130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815093a887a385a3a183a073a753)) = box11439_3_gram26_run0 := by decide +kernel

private def box11439_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram26_run0.bind (run row11439Orientation.signs 32 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a04250213064203210))).map Grid.toRows)
private def box11439_3_gram26_run32 : Option (Grid 12) := box11439_3_gram26_run32Rows.map Grid.ofRows
private theorem box11439_3_gram26_run32_eq : (box11439_3_gram26_run0.bind (run row11439Orientation.signs 32 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a04250213064203210)) = box11439_3_gram26_run32 := by decide +kernel

private def box11439_3_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram26_run32.bind (run row11439Orientation.signs 32 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a4))).map Grid.toRows)
private def box11439_3_gram26_run64 : Option (Grid 12) := box11439_3_gram26_run64Rows.map Grid.ofRows
private theorem box11439_3_gram26_run64_eq : (box11439_3_gram26_run32.bind (run row11439Orientation.signs 32 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a4)) = box11439_3_gram26_run64 := by decide +kernel

private def box11439_3_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram26_run64.bind (run row11439Orientation.signs 23 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a043))).map Grid.toRows)
private def box11439_3_gram26_run96 : Option (Grid 12) := box11439_3_gram26_run96Rows.map Grid.ofRows
private theorem box11439_3_gram26_run96_eq : (box11439_3_gram26_run64.bind (run row11439Orientation.signs 23 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a043)) = box11439_3_gram26_run96 := by decide +kernel

private theorem box11439_3_gram26_run : box11439_3_gram22_right.bind (run row11439Orientation.signs 119 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a0425021306420321021a4a04340a1a2414321425082302130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815093a887a385a3a183a073a753) = box11439_3_gram26_run96 :=
  run_from_eq row11439Orientation.signs 32 87 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a0425021306420321021a4a04340a1a2414321425082302130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815093a887a385a3a183a073a753 box11439_3_gram26_run0_eq (run_from_eq row11439Orientation.signs 32 55 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a04250213064203210 box11439_3_gram26_run32_eq (run_from_eq row11439Orientation.signs 32 23 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a4 box11439_3_gram26_run64_eq (box11439_3_gram26_run96_eq)))

def box11439_3_gram26 : Tree 12 := .close 119 0x649396439382643263a142a18231432164a061a0213063206120321060a8218792b682a6b276875380539243a0436052a142873276a1432185a065a08650825021503240213065206120a710531060a886a4805360526432432185a065a084a051a05310321063a860a886a463a421a48053a04364326032a2419241432185a084a051a0425032402140213064205310321063a421a480739143a043703240a1a241432151a0425021306420321021a4a04340a1a2414321425082302130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815093a887a385a3a183a073a753
private theorem box11439_3_gram26_checked : box11439_3_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram26_run (by decide +kernel)

def box11439_3_gram22 : Tree 12 := .split 9 0xa052a271a183705340538150215085305130 3 10 (-181710956565045) box11439_3_gram23 box11439_3_gram26
private theorem box11439_3_gram22_checked : box11439_3_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram22_run box11439_3_gram22_left_eq box11439_3_gram22_right_eq box11439_3_gram23_checked box11439_3_gram26_checked

def box11439_3_gram16 : Tree 12 := .split 2 0x85a34253 0 5 (87492275760242) box11439_3_gram17 box11439_3_gram22
private theorem box11439_3_gram16_checked : box11439_3_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram16_run box11439_3_gram16_left_eq box11439_3_gram16_right_eq box11439_3_gram17_checked box11439_3_gram22_checked

private def box11439_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram15_right.bind (run row11439Orientation.signs 10 0x2130321082302130321076a58573a75321505130))).map Grid.toRows)
private def box11439_3_gram27_run0 : Option (Grid 12) := box11439_3_gram27_run0Rows.map Grid.ofRows
private theorem box11439_3_gram27_run0_eq : (box11439_3_gram15_right.bind (run row11439Orientation.signs 10 0x2130321082302130321076a58573a75321505130)) = box11439_3_gram27_run0 := by decide +kernel

private theorem box11439_3_gram27_run : box11439_3_gram15_right.bind (run row11439Orientation.signs 10 0x2130321082302130321076a58573a75321505130) = box11439_3_gram27_run0 :=
  box11439_3_gram27_run0_eq

private def box11439_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram27_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11439_3_gram27_left : Option (Grid 12) := box11439_3_gram27_leftRows.map Grid.ofRows
private theorem box11439_3_gram27_left_eq : splitChild? row11439Orientation.signs box11439_3_gram27_run0 0 0 0 5 (87492275760242) false = box11439_3_gram27_left := by decide +kernel

private def box11439_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram27_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11439_3_gram27_right : Option (Grid 12) := box11439_3_gram27_rightRows.map Grid.ofRows
private theorem box11439_3_gram27_right_eq : splitChild? row11439Orientation.signs box11439_3_gram27_run0 0 0 0 5 (87492275760242) true = box11439_3_gram27_right := by decide +kernel

private def box11439_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_3_gram28_run0 : Option (Grid 12) := box11439_3_gram28_run0Rows.map Grid.ofRows
private theorem box11439_3_gram28_run0_eq : (box11439_3_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_3_gram28_run0 := by decide +kernel

private theorem box11439_3_gram28_run : box11439_3_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_3_gram28_run0 :=
  box11439_3_gram28_run0_eq

def box11439_3_gram28 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_3_gram28_checked : box11439_3_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram28_run (by decide +kernel)

private def box11439_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram27_right.bind (run row11439Orientation.signs 32 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a442534053a04361726452a05276a1a27192414321a183425340539143617271324321817021303210425370324031432142502130612043103210405121505130))).map Grid.toRows)
private def box11439_3_gram29_run0 : Option (Grid 12) := box11439_3_gram29_run0Rows.map Grid.ofRows
private theorem box11439_3_gram29_run0_eq : (box11439_3_gram27_right.bind (run row11439Orientation.signs 32 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a442534053a04361726452a05276a1a27192414321a183425340539143617271324321817021303210425370324031432142502130612043103210405121505130)) = box11439_3_gram29_run0 := by decide +kernel

private def box11439_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram29_run0.bind (run row11439Orientation.signs 32 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a4))).map Grid.toRows)
private def box11439_3_gram29_run32 : Option (Grid 12) := box11439_3_gram29_run32Rows.map Grid.ofRows
private theorem box11439_3_gram29_run32_eq : (box11439_3_gram29_run0.bind (run row11439Orientation.signs 32 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a4)) = box11439_3_gram29_run32 := by decide +kernel

private def box11439_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram29_run32.bind (run row11439Orientation.signs 5 0x9385936563a463949653))).map Grid.toRows)
private def box11439_3_gram29_run64 : Option (Grid 12) := box11439_3_gram29_run64Rows.map Grid.ofRows
private theorem box11439_3_gram29_run64_eq : (box11439_3_gram29_run32.bind (run row11439Orientation.signs 5 0x9385936563a463949653)) = box11439_3_gram29_run64 := by decide +kernel

private theorem box11439_3_gram29_run : box11439_3_gram27_right.bind (run row11439Orientation.signs 69 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a442534053a04361726452a05276a1a27192414321a183425340539143617271324321817021303210425370324031432142502130612043103210405121505130) = box11439_3_gram29_run64 :=
  run_from_eq row11439Orientation.signs 32 37 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a442534053a04361726452a05276a1a27192414321a183425340539143617271324321817021303210425370324031432142502130612043103210405121505130 box11439_3_gram29_run0_eq (run_from_eq row11439Orientation.signs 32 5 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a4 box11439_3_gram29_run32_eq (box11439_3_gram29_run64_eq))

def box11439_3_gram29 : Tree 12 := .close 69 0x9385936563a463949653954395826582938264328250852093a863a892b682a6b276a38586538052852082a68653823185a063a592438143a04364526532657184a05120321053a863a442534053a04361726452a05276a1a27192414321a183425340539143617271324321817021303210425370324031432142502130612043103210405121505130
private theorem box11439_3_gram29_checked : box11439_3_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram29_run (by decide +kernel)

def box11439_3_gram27 : Tree 12 := .split 10 0x2130321082302130321076a58573a75321505130 0 5 (87492275760242) box11439_3_gram28 box11439_3_gram29
private theorem box11439_3_gram27_checked : box11439_3_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram27_run box11439_3_gram27_left_eq box11439_3_gram27_right_eq box11439_3_gram28_checked box11439_3_gram29_checked

def box11439_3_gram15 : Tree 12 := .split 5 0x6072708393a887a3a753 3 5 (-60336350429822) box11439_3_gram16 box11439_3_gram27
private theorem box11439_3_gram15_checked : box11439_3_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram15_run box11439_3_gram15_left_eq box11439_3_gram15_right_eq box11439_3_gram16_checked box11439_3_gram27_checked

private theorem box11439_3_gram30_run : box11439_3_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram14_right

private def box11439_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram14_right 0 0 3 5 (-60336350429822) false).map Grid.toRows)
private def box11439_3_gram30_left : Option (Grid 12) := box11439_3_gram30_leftRows.map Grid.ofRows
private theorem box11439_3_gram30_left_eq : splitChild? row11439Orientation.signs box11439_3_gram14_right 0 0 3 5 (-60336350429822) false = box11439_3_gram30_left := by decide +kernel

private def box11439_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram14_right 0 0 3 5 (-60336350429822) true).map Grid.toRows)
private def box11439_3_gram30_right : Option (Grid 12) := box11439_3_gram30_rightRows.map Grid.ofRows
private theorem box11439_3_gram30_right_eq : splitChild? row11439Orientation.signs box11439_3_gram14_right 0 0 3 5 (-60336350429822) true = box11439_3_gram30_right := by decide +kernel

private def box11439_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253))).map Grid.toRows)
private def box11439_3_gram31_run0 : Option (Grid 12) := box11439_3_gram31_run0Rows.map Grid.ofRows
private theorem box11439_3_gram31_run0_eq : (box11439_3_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253)) = box11439_3_gram31_run0 := by decide +kernel

private theorem box11439_3_gram31_run : box11439_3_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253) = box11439_3_gram31_run0 :=
  box11439_3_gram31_run0_eq

private def box11439_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram31_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11439_3_gram31_left : Option (Grid 12) := box11439_3_gram31_leftRows.map Grid.ofRows
private theorem box11439_3_gram31_left_eq : splitChild? row11439Orientation.signs box11439_3_gram31_run0 0 0 0 5 (87492275760242) false = box11439_3_gram31_left := by decide +kernel

private def box11439_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram31_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11439_3_gram31_right : Option (Grid 12) := box11439_3_gram31_rightRows.map Grid.ofRows
private theorem box11439_3_gram31_right_eq : splitChild? row11439Orientation.signs box11439_3_gram31_run0 0 0 0 5 (87492275760242) true = box11439_3_gram31_right := by decide +kernel

private def box11439_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram31_left.bind (run row11439Orientation.signs 32 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a04340a143214250a152a05240a1a271403151203210a183a073a152a0527032a271a72143508150213051203210a183a27381502130512032102130321021505130))).map Grid.toRows)
private def box11439_3_gram32_run0 : Option (Grid 12) := box11439_3_gram32_run0Rows.map Grid.ofRows
private theorem box11439_3_gram32_run0_eq : (box11439_3_gram31_left.bind (run row11439Orientation.signs 32 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a04340a143214250a152a05240a1a271403151203210a183a073a152a0527032a271a72143508150213051203210a183a27381502130512032102130321021505130)) = box11439_3_gram32_run0 := by decide +kernel

private def box11439_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram32_run0.bind (run row11439Orientation.signs 16 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a043))).map Grid.toRows)
private def box11439_3_gram32_run32 : Option (Grid 12) := box11439_3_gram32_run32Rows.map Grid.ofRows
private theorem box11439_3_gram32_run32_eq : (box11439_3_gram32_run0.bind (run row11439Orientation.signs 16 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a043)) = box11439_3_gram32_run32 := by decide +kernel

private theorem box11439_3_gram32_run : box11439_3_gram31_left.bind (run row11439Orientation.signs 48 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a04340a143214250a152a05240a1a271403151203210a183a073a152a0527032a271a72143508150213051203210a183a27381502130512032102130321021505130) = box11439_3_gram32_run32 :=
  run_from_eq row11439Orientation.signs 32 16 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a04340a143214250a152a05240a1a271403151203210a183a073a152a0527032a271a72143508150213051203210a183a27381502130512032102130321021505130 box11439_3_gram32_run0_eq (box11439_3_gram32_run32_eq)

def box11439_3_gram32 : Tree 12 := .close 48 0xa421a450a13021304210321021a521a440a14251a03151a0a150a130a253a04340a143214250a152a05240a1a271403151203210a183a073a152a0527032a271a72143508150213051203210a183a27381502130512032102130321021505130
private theorem box11439_3_gram32_checked : box11439_3_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram32_run (by decide +kernel)

private def box11439_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram31_right.bind (run row11439Orientation.signs 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130))).map Grid.toRows)
private def box11439_3_gram33_run0 : Option (Grid 12) := box11439_3_gram33_run0Rows.map Grid.ofRows
private theorem box11439_3_gram33_run0_eq : (box11439_3_gram31_right.bind (run row11439Orientation.signs 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130)) = box11439_3_gram33_run0 := by decide +kernel

private theorem box11439_3_gram33_run : box11439_3_gram31_right.bind (run row11439Orientation.signs 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130) = box11439_3_gram33_run0 :=
  box11439_3_gram33_run0_eq

private def box11439_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram33_run0 0 0 3 10 (-134601616162645) false).map Grid.toRows)
private def box11439_3_gram33_left : Option (Grid 12) := box11439_3_gram33_leftRows.map Grid.ofRows
private theorem box11439_3_gram33_left_eq : splitChild? row11439Orientation.signs box11439_3_gram33_run0 0 0 3 10 (-134601616162645) false = box11439_3_gram33_left := by decide +kernel

private def box11439_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram33_run0 0 0 3 10 (-134601616162645) true).map Grid.toRows)
private def box11439_3_gram33_right : Option (Grid 12) := box11439_3_gram33_rightRows.map Grid.ofRows
private theorem box11439_3_gram33_right_eq : splitChild? row11439Orientation.signs box11439_3_gram33_run0 0 0 3 10 (-134601616162645) true = box11439_3_gram33_right := by decide +kernel

private def box11439_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram33_left.bind (run row11439Orientation.signs 19 0x312021a5215451a0a2505140a130a04340a14350a183a05240a1a271815085a3a183a073a753))).map Grid.toRows)
private def box11439_3_gram34_run0 : Option (Grid 12) := box11439_3_gram34_run0Rows.map Grid.ofRows
private theorem box11439_3_gram34_run0_eq : (box11439_3_gram33_left.bind (run row11439Orientation.signs 19 0x312021a5215451a0a2505140a130a04340a14350a183a05240a1a271815085a3a183a073a753)) = box11439_3_gram34_run0 := by decide +kernel

private theorem box11439_3_gram34_run : box11439_3_gram33_left.bind (run row11439Orientation.signs 19 0x312021a5215451a0a2505140a130a04340a14350a183a05240a1a271815085a3a183a073a753) = box11439_3_gram34_run0 :=
  box11439_3_gram34_run0_eq

def box11439_3_gram34 : Tree 12 := .close 19 0x312021a5215451a0a2505140a130a04340a14350a183a05240a1a271815085a3a183a073a753
private theorem box11439_3_gram34_checked : box11439_3_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram34_run (by decide +kernel)

private def box11439_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram33_right.bind (run row11439Orientation.signs 11 0xa180a170817070a887a370a3a073a753a052a271a130))).map Grid.toRows)
private def box11439_3_gram35_run0 : Option (Grid 12) := box11439_3_gram35_run0Rows.map Grid.ofRows
private theorem box11439_3_gram35_run0_eq : (box11439_3_gram33_right.bind (run row11439Orientation.signs 11 0xa180a170817070a887a370a3a073a753a052a271a130)) = box11439_3_gram35_run0 := by decide +kernel

private theorem box11439_3_gram35_run : box11439_3_gram33_right.bind (run row11439Orientation.signs 11 0xa180a170817070a887a370a3a073a753a052a271a130) = box11439_3_gram35_run0 :=
  box11439_3_gram35_run0_eq

def box11439_3_gram35 : Tree 12 := .close 11 0xa180a170817070a887a370a3a073a753a052a271a130
private theorem box11439_3_gram35_checked : box11439_3_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram35_run (by decide +kernel)

def box11439_3_gram33 : Tree 12 := .split 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130 3 10 (-134601616162645) box11439_3_gram34 box11439_3_gram35
private theorem box11439_3_gram33_checked : box11439_3_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram33_run box11439_3_gram33_left_eq box11439_3_gram33_right_eq box11439_3_gram34_checked box11439_3_gram35_checked

def box11439_3_gram31 : Tree 12 := .split 5 0x7083875385a3a7534253 0 5 (87492275760242) box11439_3_gram32 box11439_3_gram33
private theorem box11439_3_gram31_checked : box11439_3_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram31_run box11439_3_gram31_left_eq box11439_3_gram31_right_eq box11439_3_gram32_checked box11439_3_gram33_checked

private def box11439_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram30_right.bind (run row11439Orientation.signs 7 0x5120213032102130321021505130))).map Grid.toRows)
private def box11439_3_gram36_run0 : Option (Grid 12) := box11439_3_gram36_run0Rows.map Grid.ofRows
private theorem box11439_3_gram36_run0_eq : (box11439_3_gram30_right.bind (run row11439Orientation.signs 7 0x5120213032102130321021505130)) = box11439_3_gram36_run0 := by decide +kernel

private theorem box11439_3_gram36_run : box11439_3_gram30_right.bind (run row11439Orientation.signs 7 0x5120213032102130321021505130) = box11439_3_gram36_run0 :=
  box11439_3_gram36_run0_eq

private def box11439_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram36_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11439_3_gram36_left : Option (Grid 12) := box11439_3_gram36_leftRows.map Grid.ofRows
private theorem box11439_3_gram36_left_eq : splitChild? row11439Orientation.signs box11439_3_gram36_run0 0 0 0 5 (87492275760242) false = box11439_3_gram36_left := by decide +kernel

private def box11439_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram36_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11439_3_gram36_right : Option (Grid 12) := box11439_3_gram36_rightRows.map Grid.ofRows
private theorem box11439_3_gram36_right_eq : splitChild? row11439Orientation.signs box11439_3_gram36_run0 0 0 0 5 (87492275760242) true = box11439_3_gram36_right := by decide +kernel

private def box11439_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram36_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_3_gram37_run0 : Option (Grid 12) := box11439_3_gram37_run0Rows.map Grid.ofRows
private theorem box11439_3_gram37_run0_eq : (box11439_3_gram36_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_3_gram37_run0 := by decide +kernel

private theorem box11439_3_gram37_run : box11439_3_gram36_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_3_gram37_run0 :=
  box11439_3_gram37_run0_eq

def box11439_3_gram37 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_3_gram37_checked : box11439_3_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram37_run (by decide +kernel)

private def box11439_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram36_right.bind (run row11439Orientation.signs 26 0x312021a551a0a150a1305120a1838143a043a352a152a0524031432121303210a2534253a2434321425021303210405121505130))).map Grid.toRows)
private def box11439_3_gram38_run0 : Option (Grid 12) := box11439_3_gram38_run0Rows.map Grid.ofRows
private theorem box11439_3_gram38_run0_eq : (box11439_3_gram36_right.bind (run row11439Orientation.signs 26 0x312021a551a0a150a1305120a1838143a043a352a152a0524031432121303210a2534253a2434321425021303210405121505130)) = box11439_3_gram38_run0 := by decide +kernel

private theorem box11439_3_gram38_run : box11439_3_gram36_right.bind (run row11439Orientation.signs 26 0x312021a551a0a150a1305120a1838143a043a352a152a0524031432121303210a2534253a2434321425021303210405121505130) = box11439_3_gram38_run0 :=
  box11439_3_gram38_run0_eq

def box11439_3_gram38 : Tree 12 := .close 26 0x312021a551a0a150a1305120a1838143a043a352a152a0524031432121303210a2534253a2434321425021303210405121505130
private theorem box11439_3_gram38_checked : box11439_3_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram38_run (by decide +kernel)

def box11439_3_gram36 : Tree 12 := .split 7 0x5120213032102130321021505130 0 5 (87492275760242) box11439_3_gram37 box11439_3_gram38
private theorem box11439_3_gram36_checked : box11439_3_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram36_run box11439_3_gram36_left_eq box11439_3_gram36_right_eq box11439_3_gram37_checked box11439_3_gram38_checked

def box11439_3_gram30 : Tree 12 := .split 0 0x0 3 5 (-60336350429822) box11439_3_gram31 box11439_3_gram36
private theorem box11439_3_gram30_checked : box11439_3_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram30_run box11439_3_gram30_left_eq box11439_3_gram30_right_eq box11439_3_gram31_checked box11439_3_gram36_checked

def box11439_3_gram14 : Tree 12 := .split 0 0x0 3 10 (-158156286363845) box11439_3_gram15 box11439_3_gram30
private theorem box11439_3_gram14_checked : box11439_3_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram14_run box11439_3_gram14_left_eq box11439_3_gram14_right_eq box11439_3_gram15_checked box11439_3_gram30_checked

def box11439_3_gram12 : Tree 12 := .split 0 0x0 0 5 (63937605559042) box11439_3_gram13 box11439_3_gram14
theorem box11439_3_gram12_checked : box11439_3_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram12_run box11439_3_gram12_left_eq box11439_3_gram12_right_eq box11439_3_gram13_checked box11439_3_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
