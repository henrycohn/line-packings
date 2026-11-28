module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_6_gram19_run : box11439_6_gram18_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram18_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram18_left

private def box11439_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram18_left 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box11439_6_gram19_left : Option (Grid 12) := box11439_6_gram19_leftRows.map Grid.ofRows
private theorem box11439_6_gram19_left_eq : splitChild? row11439Orientation.signs box11439_6_gram18_left 0 0 3 10 (-159796477886777) false = box11439_6_gram19_left := by decide +kernel

private def box11439_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram18_left 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box11439_6_gram19_right : Option (Grid 12) := box11439_6_gram19_rightRows.map Grid.ofRows
private theorem box11439_6_gram19_right_eq : splitChild? row11439Orientation.signs box11439_6_gram18_left 0 0 3 10 (-159796477886777) true = box11439_6_gram19_right := by decide +kernel

private def box11439_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram19_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_6_gram20_run0 : Option (Grid 12) := box11439_6_gram20_run0Rows.map Grid.ofRows
private theorem box11439_6_gram20_run0_eq : (box11439_6_gram19_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_6_gram20_run0 := by decide +kernel

private theorem box11439_6_gram20_run : box11439_6_gram19_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_6_gram20_run0 :=
  box11439_6_gram20_run0_eq

private def box11439_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram20_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram20_left : Option (Grid 12) := box11439_6_gram20_leftRows.map Grid.ofRows
private theorem box11439_6_gram20_left_eq : splitChild? row11439Orientation.signs box11439_6_gram20_run0 0 0 0 5 (66565018421401) false = box11439_6_gram20_left := by decide +kernel

private def box11439_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram20_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram20_right : Option (Grid 12) := box11439_6_gram20_rightRows.map Grid.ofRows
private theorem box11439_6_gram20_right_eq : splitChild? row11439Orientation.signs box11439_6_gram20_run0 0 0 0 5 (66565018421401) true = box11439_6_gram20_right := by decide +kernel

private def box11439_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram20_left.bind (run row11439Orientation.signs 32 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a271823140314021215021304310321085a35183403140212150531085a35183425343525120531085a32130512053103210213051203210a183815021305120321082302130321021505130))).map Grid.toRows)
private def box11439_6_gram21_run0 : Option (Grid 12) := box11439_6_gram21_run0Rows.map Grid.ofRows
private theorem box11439_6_gram21_run0_eq : (box11439_6_gram20_left.bind (run row11439Orientation.signs 32 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a271823140314021215021304310321085a35183403140212150531085a35183425343525120531085a32130512053103210213051203210a183815021305120321082302130321021505130)) = box11439_6_gram21_run0 := by decide +kernel

private def box11439_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram21_run0.bind (run row11439Orientation.signs 32 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a27182314031402121502130))).map Grid.toRows)
private def box11439_6_gram21_run32 : Option (Grid 12) := box11439_6_gram21_run32Rows.map Grid.ofRows
private theorem box11439_6_gram21_run32_eq : (box11439_6_gram21_run0.bind (run row11439Orientation.signs 32 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a27182314031402121502130)) = box11439_6_gram21_run32 := by decide +kernel

private def box11439_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram21_run32.bind (run row11439Orientation.signs 32 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a2718231403143214021))).map Grid.toRows)
private def box11439_6_gram21_run64 : Option (Grid 12) := box11439_6_gram21_run64Rows.map Grid.ofRows
private theorem box11439_6_gram21_run64_eq : (box11439_6_gram21_run32.bind (run row11439Orientation.signs 32 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a2718231403143214021)) = box11439_6_gram21_run64 := by decide +kernel

private def box11439_6_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram21_run64.bind (run row11439Orientation.signs 4 0x51837032a071a031))).map Grid.toRows)
private def box11439_6_gram21_run96 : Option (Grid 12) := box11439_6_gram21_run96Rows.map Grid.ofRows
private theorem box11439_6_gram21_run96_eq : (box11439_6_gram21_run64.bind (run row11439Orientation.signs 4 0x51837032a071a031)) = box11439_6_gram21_run96 := by decide +kernel

private theorem box11439_6_gram21_run : box11439_6_gram20_left.bind (run row11439Orientation.signs 100 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a271823140314021215021304310321085a35183403140212150531085a35183425343525120531085a32130512053103210213051203210a183815021305120321082302130321021505130) = box11439_6_gram21_run96 :=
  run_from_eq row11439Orientation.signs 32 68 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a271823140314021215021304310321085a35183403140212150531085a35183425343525120531085a32130512053103210213051203210a183815021305120321082302130321021505130 box11439_6_gram21_run0_eq (run_from_eq row11439Orientation.signs 32 36 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a27182314031402121502130 box11439_6_gram21_run32_eq (run_from_eq row11439Orientation.signs 32 4 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a2718231403143214021 box11439_6_gram21_run64_eq (box11439_6_gram21_run96_eq)))

private def box11439_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram21_run96 0 0 3 10 (-183085206186910) false).map Grid.toRows)
private def box11439_6_gram21_left : Option (Grid 12) := box11439_6_gram21_leftRows.map Grid.ofRows
private theorem box11439_6_gram21_left_eq : splitChild? row11439Orientation.signs box11439_6_gram21_run96 0 0 3 10 (-183085206186910) false = box11439_6_gram21_left := by decide +kernel

private def box11439_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram21_run96 0 0 3 10 (-183085206186910) true).map Grid.toRows)
private def box11439_6_gram21_right : Option (Grid 12) := box11439_6_gram21_rightRows.map Grid.ofRows
private theorem box11439_6_gram21_right_eq : splitChild? row11439Orientation.signs box11439_6_gram21_run96 0 0 3 10 (-183085206186910) true = box11439_6_gram21_right := by decide +kernel

private def box11439_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram21_left.bind (run row11439Orientation.signs 31 0x1032327172312150713021303210508772a571a521a570a587a385a3a783a1835183a0838073875387327032a071a751823185a021502130532051203210))).map Grid.toRows)
private def box11439_6_gram22_run0 : Option (Grid 12) := box11439_6_gram22_run0Rows.map Grid.ofRows
private theorem box11439_6_gram22_run0_eq : (box11439_6_gram21_left.bind (run row11439Orientation.signs 31 0x1032327172312150713021303210508772a571a521a570a587a385a3a783a1835183a0838073875387327032a071a751823185a021502130532051203210)) = box11439_6_gram22_run0 := by decide +kernel

private theorem box11439_6_gram22_run : box11439_6_gram21_left.bind (run row11439Orientation.signs 31 0x1032327172312150713021303210508772a571a521a570a587a385a3a783a1835183a0838073875387327032a071a751823185a021502130532051203210) = box11439_6_gram22_run0 :=
  box11439_6_gram22_run0_eq

def box11439_6_gram22 : Tree 12 := .close 31 0x1032327172312150713021303210508772a571a521a570a587a385a3a783a1835183a0838073875387327032a071a751823185a021502130532051203210
private theorem box11439_6_gram22_checked : box11439_6_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram22_run (by decide +kernel)

private def box11439_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram21_right.bind (run row11439Orientation.signs 4 0x52a1a2515120a183))).map Grid.toRows)
private def box11439_6_gram23_run0 : Option (Grid 12) := box11439_6_gram23_run0Rows.map Grid.ofRows
private theorem box11439_6_gram23_run0_eq : (box11439_6_gram21_right.bind (run row11439Orientation.signs 4 0x52a1a2515120a183)) = box11439_6_gram23_run0 := by decide +kernel

private theorem box11439_6_gram23_run : box11439_6_gram21_right.bind (run row11439Orientation.signs 4 0x52a1a2515120a183) = box11439_6_gram23_run0 :=
  box11439_6_gram23_run0_eq

def box11439_6_gram23 : Tree 12 := .close 4 0x52a1a2515120a183
private theorem box11439_6_gram23_checked : box11439_6_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram23_run (by decide +kernel)

def box11439_6_gram21 : Tree 12 := .split 100 0x51837032a071a03185a02150213032105183a083a1527132a071a25181502150213051205310321085a3a7835183708380738753a043a152873271327032a271823140314321402121502130512053104210321085a35183a073425340314321215021305320512043103210a783518370838753a152873271327032a271823140314021215021304310321085a35183403140212150531085a35183425343525120531085a32130512053103210213051203210a183815021305120321082302130321021505130 3 10 (-183085206186910) box11439_6_gram22 box11439_6_gram23
private theorem box11439_6_gram21_checked : box11439_6_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram21_run box11439_6_gram21_left_eq box11439_6_gram21_right_eq box11439_6_gram22_checked box11439_6_gram23_checked

private theorem box11439_6_gram24_run : box11439_6_gram20_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram20_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram20_right

private def box11439_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram20_right 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box11439_6_gram24_left : Option (Grid 12) := box11439_6_gram24_leftRows.map Grid.ofRows
private theorem box11439_6_gram24_left_eq : splitChild? row11439Orientation.signs box11439_6_gram20_right 0 0 3 5 (-89930292986378) false = box11439_6_gram24_left := by decide +kernel

private def box11439_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram20_right 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box11439_6_gram24_right : Option (Grid 12) := box11439_6_gram24_rightRows.map Grid.ofRows
private theorem box11439_6_gram24_right_eq : splitChild? row11439Orientation.signs box11439_6_gram20_right 0 0 3 5 (-89930292986378) true = box11439_6_gram24_right := by decide +kernel

private def box11439_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram24_left.bind (run row11439Orientation.signs 5 0xa583853053a885a38530))).map Grid.toRows)
private def box11439_6_gram25_run0 : Option (Grid 12) := box11439_6_gram25_run0Rows.map Grid.ofRows
private theorem box11439_6_gram25_run0_eq : (box11439_6_gram24_left.bind (run row11439Orientation.signs 5 0xa583853053a885a38530)) = box11439_6_gram25_run0 := by decide +kernel

private theorem box11439_6_gram25_run : box11439_6_gram24_left.bind (run row11439Orientation.signs 5 0xa583853053a885a38530) = box11439_6_gram25_run0 :=
  box11439_6_gram25_run0_eq

def box11439_6_gram25 : Tree 12 := .close 5 0xa583853053a885a38530
private theorem box11439_6_gram25_checked : box11439_6_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram25_run (by decide +kernel)

private theorem box11439_6_gram26_run : box11439_6_gram24_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram24_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram24_right

private def box11439_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram24_right 0 0 3 10 (-183085206186910) false).map Grid.toRows)
private def box11439_6_gram26_left : Option (Grid 12) := box11439_6_gram26_leftRows.map Grid.ofRows
private theorem box11439_6_gram26_left_eq : splitChild? row11439Orientation.signs box11439_6_gram24_right 0 0 3 10 (-183085206186910) false = box11439_6_gram26_left := by decide +kernel

private def box11439_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram24_right 0 0 3 10 (-183085206186910) true).map Grid.toRows)
private def box11439_6_gram26_right : Option (Grid 12) := box11439_6_gram26_rightRows.map Grid.ofRows
private theorem box11439_6_gram26_right_eq : splitChild? row11439Orientation.signs box11439_6_gram24_right 0 0 3 10 (-183085206186910) true = box11439_6_gram26_right := by decide +kernel

private def box11439_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram26_left.bind (run row11439Orientation.signs 27 0x5183817221502130321051838172213032102150518381728230213032102150518360728150518370838753805363a582a585a3a753))).map Grid.toRows)
private def box11439_6_gram27_run0 : Option (Grid 12) := box11439_6_gram27_run0Rows.map Grid.ofRows
private theorem box11439_6_gram27_run0_eq : (box11439_6_gram26_left.bind (run row11439Orientation.signs 27 0x5183817221502130321051838172213032102150518381728230213032102150518360728150518370838753805363a582a585a3a753)) = box11439_6_gram27_run0 := by decide +kernel

private theorem box11439_6_gram27_run : box11439_6_gram26_left.bind (run row11439Orientation.signs 27 0x5183817221502130321051838172213032102150518381728230213032102150518360728150518370838753805363a582a585a3a753) = box11439_6_gram27_run0 :=
  box11439_6_gram27_run0_eq

private def box11439_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram27_run0 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box11439_6_gram27_left : Option (Grid 12) := box11439_6_gram27_leftRows.map Grid.ofRows
private theorem box11439_6_gram27_left_eq : splitChild? row11439Orientation.signs box11439_6_gram27_run0 0 0 0 5 (89815473589112) false = box11439_6_gram27_left := by decide +kernel

private def box11439_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram27_run0 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box11439_6_gram27_right : Option (Grid 12) := box11439_6_gram27_rightRows.map Grid.ofRows
private theorem box11439_6_gram27_right_eq : splitChild? row11439Orientation.signs box11439_6_gram27_run0 0 0 0 5 (89815473589112) true = box11439_6_gram27_right := by decide +kernel

private def box11439_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram27_left.bind (run row11439Orientation.signs 32 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670215071302130612051203210a783518382536072873281327032603276a163a182312150213061203210a1835183705361726032325081502150213051203210))).map Grid.toRows)
private def box11439_6_gram28_run0 : Option (Grid 12) := box11439_6_gram28_run0Rows.map Grid.ofRows
private theorem box11439_6_gram28_run0_eq : (box11439_6_gram27_left.bind (run row11439Orientation.signs 32 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670215071302130612051203210a783518382536072873281327032603276a163a182312150213061203210a1835183705361726032325081502150213051203210)) = box11439_6_gram28_run0 := by decide +kernel

private def box11439_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram28_run0.bind (run row11439Orientation.signs 32 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670))).map Grid.toRows)
private def box11439_6_gram28_run32 : Option (Grid 12) := box11439_6_gram28_run32Rows.map Grid.ofRows
private theorem box11439_6_gram28_run32_eq : (box11439_6_gram28_run0.bind (run row11439Orientation.signs 32 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670)) = box11439_6_gram28_run32 := by decide +kernel

private def box11439_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram28_run32.bind (run row11439Orientation.signs 1 0x8231))).map Grid.toRows)
private def box11439_6_gram28_run64 : Option (Grid 12) := box11439_6_gram28_run64Rows.map Grid.ofRows
private theorem box11439_6_gram28_run64_eq : (box11439_6_gram28_run32.bind (run row11439Orientation.signs 1 0x8231)) = box11439_6_gram28_run64 := by decide +kernel

private theorem box11439_6_gram28_run : box11439_6_gram27_left.bind (run row11439Orientation.signs 65 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670215071302130612051203210a783518382536072873281327032603276a163a182312150213061203210a1835183705361726032325081502150213051203210) = box11439_6_gram28_run64 :=
  run_from_eq row11439Orientation.signs 32 33 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670215071302130612051203210a783518382536072873281327032603276a163a182312150213061203210a1835183705361726032325081502150213051203210 box11439_6_gram28_run0_eq (run_from_eq row11439Orientation.signs 32 1 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670 box11439_6_gram28_run32_eq (box11439_6_gram28_run64_eq))

def box11439_6_gram28 : Tree 12 := .close 65 0x82312130321082a62183863282312130321082a663a48653658265326432823143212130321082a663a54253658286726452653276a163a16571a271425182318670215071302130612051203210a783518382536072873281327032603276a163a182312150213061203210a1835183705361726032325081502150213051203210
private theorem box11439_6_gram28_checked : box11439_6_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram28_run (by decide +kernel)

private def box11439_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram27_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_6_gram29_run0 : Option (Grid 12) := box11439_6_gram29_run0Rows.map Grid.ofRows
private theorem box11439_6_gram29_run0_eq : (box11439_6_gram27_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_6_gram29_run0 := by decide +kernel

private theorem box11439_6_gram29_run : box11439_6_gram27_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_6_gram29_run0 :=
  box11439_6_gram29_run0_eq

def box11439_6_gram29 : Tree 12 := .close 2 0xa3858530
private theorem box11439_6_gram29_checked : box11439_6_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram29_run (by decide +kernel)

def box11439_6_gram27 : Tree 12 := .split 27 0x5183817221502130321051838172213032102150518381728230213032102150518360728150518370838753805363a582a585a3a753 0 5 (89815473589112) box11439_6_gram28 box11439_6_gram29
private theorem box11439_6_gram27_checked : box11439_6_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram27_run box11439_6_gram27_left_eq box11439_6_gram27_right_eq box11439_6_gram28_checked box11439_6_gram29_checked

private def box11439_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram26_right.bind (run row11439Orientation.signs 23 0x21502130518340a18130321072a5a183a0736072a052a27181502150a1835183708381738753805393a885a3a753))).map Grid.toRows)
private def box11439_6_gram30_run0 : Option (Grid 12) := box11439_6_gram30_run0Rows.map Grid.ofRows
private theorem box11439_6_gram30_run0_eq : (box11439_6_gram26_right.bind (run row11439Orientation.signs 23 0x21502130518340a18130321072a5a183a0736072a052a27181502150a1835183708381738753805393a885a3a753)) = box11439_6_gram30_run0 := by decide +kernel

private theorem box11439_6_gram30_run : box11439_6_gram26_right.bind (run row11439Orientation.signs 23 0x21502130518340a18130321072a5a183a0736072a052a27181502150a1835183708381738753805393a885a3a753) = box11439_6_gram30_run0 :=
  box11439_6_gram30_run0_eq

private def box11439_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram30_run0 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box11439_6_gram30_left : Option (Grid 12) := box11439_6_gram30_leftRows.map Grid.ofRows
private theorem box11439_6_gram30_left_eq : splitChild? row11439Orientation.signs box11439_6_gram30_run0 0 0 0 5 (89815473589112) false = box11439_6_gram30_left := by decide +kernel

private def box11439_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram30_run0 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box11439_6_gram30_right : Option (Grid 12) := box11439_6_gram30_rightRows.map Grid.ofRows
private theorem box11439_6_gram30_right_eq : splitChild? row11439Orientation.signs box11439_6_gram30_run0 0 0 0 5 (89815473589112) true = box11439_6_gram30_right := by decide +kernel

private def box11439_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram30_left.bind (run row11439Orientation.signs 32 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a2719241432140214250213064203210a475807374534253914365a261726072a152743271325132703276a140a14321213061203210a25382536172a05242503250215021303210))).map Grid.toRows)
private def box11439_6_gram31_run0 : Option (Grid 12) := box11439_6_gram31_run0Rows.map Grid.ofRows
private theorem box11439_6_gram31_run0_eq : (box11439_6_gram30_left.bind (run row11439Orientation.signs 32 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a2719241432140214250213064203210a475807374534253914365a261726072a152743271325132703276a140a14321213061203210a25382536172a05242503250215021303210)) = box11439_6_gram31_run0 := by decide +kernel

private def box11439_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram31_run0.bind (run row11439Orientation.signs 32 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a271924143214021))).map Grid.toRows)
private def box11439_6_gram31_run32 : Option (Grid 12) := box11439_6_gram31_run32Rows.map Grid.ofRows
private theorem box11439_6_gram31_run32_eq : (box11439_6_gram31_run0.bind (run row11439Orientation.signs 32 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a271924143214021)) = box11439_6_gram31_run32 := by decide +kernel

private def box11439_6_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram31_run32.bind (run row11439Orientation.signs 24 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532))).map Grid.toRows)
private def box11439_6_gram31_run64 : Option (Grid 12) := box11439_6_gram31_run64Rows.map Grid.ofRows
private theorem box11439_6_gram31_run64_eq : (box11439_6_gram31_run32.bind (run row11439Orientation.signs 24 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532)) = box11439_6_gram31_run64 := by decide +kernel

private theorem box11439_6_gram31_run : box11439_6_gram30_left.bind (run row11439Orientation.signs 88 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a2719241432140214250213064203210a475807374534253914365a261726072a152743271325132703276a140a14321213061203210a25382536172a05242503250215021303210) = box11439_6_gram31_run64 :=
  run_from_eq row11439Orientation.signs 32 56 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a2719241432140214250213064203210a475807374534253914365a261726072a152743271325132703276a140a14321213061203210a25382536172a05242503250215021303210 box11439_6_gram31_run0_eq (run_from_eq row11439Orientation.signs 32 24 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a271924143214021 box11439_6_gram31_run32_eq (box11439_6_gram31_run64_eq))

def box11439_6_gram31 : Tree 12 := .close 88 0x926396439243938242a182314321215021306320321060a892b682a6b276a47563a45183807387538653924365826532743264328132703276a142a1a0518231432185a08650213051204210321082a6608563a4a0436172a152653264327132603276a163a140a1a2719241432140214250213064203210a475807374534253914365a261726072a152743271325132703276a140a14321213061203210a25382536172a05242503250215021303210
private theorem box11439_6_gram31_checked : box11439_6_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram31_run (by decide +kernel)

private def box11439_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram30_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_6_gram32_run0 : Option (Grid 12) := box11439_6_gram32_run0Rows.map Grid.ofRows
private theorem box11439_6_gram32_run0_eq : (box11439_6_gram30_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_6_gram32_run0 := by decide +kernel

private theorem box11439_6_gram32_run : box11439_6_gram30_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_6_gram32_run0 :=
  box11439_6_gram32_run0_eq

def box11439_6_gram32 : Tree 12 := .close 2 0x53a88530
private theorem box11439_6_gram32_checked : box11439_6_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram32_run (by decide +kernel)

def box11439_6_gram30 : Tree 12 := .split 23 0x21502130518340a18130321072a5a183a0736072a052a27181502150a1835183708381738753805393a885a3a753 0 5 (89815473589112) box11439_6_gram31 box11439_6_gram32
private theorem box11439_6_gram30_checked : box11439_6_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram30_run box11439_6_gram30_left_eq box11439_6_gram30_right_eq box11439_6_gram31_checked box11439_6_gram32_checked

def box11439_6_gram26 : Tree 12 := .split 0 0x0 3 10 (-183085206186910) box11439_6_gram27 box11439_6_gram30
private theorem box11439_6_gram26_checked : box11439_6_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram26_run box11439_6_gram26_left_eq box11439_6_gram26_right_eq box11439_6_gram27_checked box11439_6_gram30_checked

def box11439_6_gram24 : Tree 12 := .split 0 0x0 3 5 (-89930292986378) box11439_6_gram25 box11439_6_gram26
private theorem box11439_6_gram24_checked : box11439_6_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram24_run box11439_6_gram24_left_eq box11439_6_gram24_right_eq box11439_6_gram25_checked box11439_6_gram26_checked

def box11439_6_gram20 : Tree 12 := .split 1 0x85a3 0 5 (66565018421401) box11439_6_gram21 box11439_6_gram24
private theorem box11439_6_gram20_checked : box11439_6_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram20_run box11439_6_gram20_left_eq box11439_6_gram20_right_eq box11439_6_gram21_checked box11439_6_gram24_checked

private def box11439_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram19_right.bind (run row11439Orientation.signs 2 0x85a3a753))).map Grid.toRows)
private def box11439_6_gram33_run0 : Option (Grid 12) := box11439_6_gram33_run0Rows.map Grid.ofRows
private theorem box11439_6_gram33_run0_eq : (box11439_6_gram19_right.bind (run row11439Orientation.signs 2 0x85a3a753)) = box11439_6_gram33_run0 := by decide +kernel

private theorem box11439_6_gram33_run : box11439_6_gram19_right.bind (run row11439Orientation.signs 2 0x85a3a753) = box11439_6_gram33_run0 :=
  box11439_6_gram33_run0_eq

private def box11439_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram33_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram33_left : Option (Grid 12) := box11439_6_gram33_leftRows.map Grid.ofRows
private theorem box11439_6_gram33_left_eq : splitChild? row11439Orientation.signs box11439_6_gram33_run0 0 0 0 5 (66565018421401) false = box11439_6_gram33_left := by decide +kernel

private def box11439_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram33_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram33_right : Option (Grid 12) := box11439_6_gram33_rightRows.map Grid.ofRows
private theorem box11439_6_gram33_right_eq : splitChild? row11439Orientation.signs box11439_6_gram33_run0 0 0 0 5 (66565018421401) true = box11439_6_gram33_right := by decide +kernel

private def box11439_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram33_left.bind (run row11439Orientation.signs 21 0xa183a352a152a251a23121305320321021a5a152a2715120a18381502130512032102130321021505130))).map Grid.toRows)
private def box11439_6_gram34_run0 : Option (Grid 12) := box11439_6_gram34_run0Rows.map Grid.ofRows
private theorem box11439_6_gram34_run0_eq : (box11439_6_gram33_left.bind (run row11439Orientation.signs 21 0xa183a352a152a251a23121305320321021a5a152a2715120a18381502130512032102130321021505130)) = box11439_6_gram34_run0 := by decide +kernel

private theorem box11439_6_gram34_run : box11439_6_gram33_left.bind (run row11439Orientation.signs 21 0xa183a352a152a251a23121305320321021a5a152a2715120a18381502130512032102130321021505130) = box11439_6_gram34_run0 :=
  box11439_6_gram34_run0_eq

def box11439_6_gram34 : Tree 12 := .close 21 0xa183a352a152a251a23121305320321021a5a152a2715120a18381502130512032102130321021505130
private theorem box11439_6_gram34_checked : box11439_6_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram34_run (by decide +kernel)

private theorem box11439_6_gram35_run : box11439_6_gram33_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram33_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram33_right

private def box11439_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram33_right 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box11439_6_gram35_left : Option (Grid 12) := box11439_6_gram35_leftRows.map Grid.ofRows
private theorem box11439_6_gram35_left_eq : splitChild? row11439Orientation.signs box11439_6_gram33_right 0 0 3 5 (-89930292986378) false = box11439_6_gram35_left := by decide +kernel

private def box11439_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram33_right 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box11439_6_gram35_right : Option (Grid 12) := box11439_6_gram35_rightRows.map Grid.ofRows
private theorem box11439_6_gram35_right_eq : splitChild? row11439Orientation.signs box11439_6_gram33_right 0 0 3 5 (-89930292986378) true = box11439_6_gram35_right := by decide +kernel

private def box11439_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram35_left.bind (run row11439Orientation.signs 20 0x50a880a5a0838073a052a27187a085a0a78070a5a073a052a271a1837083a7538753815085305130))).map Grid.toRows)
private def box11439_6_gram36_run0 : Option (Grid 12) := box11439_6_gram36_run0Rows.map Grid.ofRows
private theorem box11439_6_gram36_run0_eq : (box11439_6_gram35_left.bind (run row11439Orientation.signs 20 0x50a880a5a0838073a052a27187a085a0a78070a5a073a052a271a1837083a7538753815085305130)) = box11439_6_gram36_run0 := by decide +kernel

private theorem box11439_6_gram36_run : box11439_6_gram35_left.bind (run row11439Orientation.signs 20 0x50a880a5a0838073a052a27187a085a0a78070a5a073a052a271a1837083a7538753815085305130) = box11439_6_gram36_run0 :=
  box11439_6_gram36_run0_eq

def box11439_6_gram36 : Tree 12 := .close 20 0x50a880a5a0838073a052a27187a085a0a78070a5a073a052a271a1837083a7538753815085305130
private theorem box11439_6_gram36_checked : box11439_6_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram36_run (by decide +kernel)

private def box11439_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram35_right.bind (run row11439Orientation.signs 3 0x708381738753))).map Grid.toRows)
private def box11439_6_gram37_run0 : Option (Grid 12) := box11439_6_gram37_run0Rows.map Grid.ofRows
private theorem box11439_6_gram37_run0_eq : (box11439_6_gram35_right.bind (run row11439Orientation.signs 3 0x708381738753)) = box11439_6_gram37_run0 := by decide +kernel

private theorem box11439_6_gram37_run : box11439_6_gram35_right.bind (run row11439Orientation.signs 3 0x708381738753) = box11439_6_gram37_run0 :=
  box11439_6_gram37_run0_eq

private def box11439_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram37_run0 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box11439_6_gram37_left : Option (Grid 12) := box11439_6_gram37_leftRows.map Grid.ofRows
private theorem box11439_6_gram37_left_eq : splitChild? row11439Orientation.signs box11439_6_gram37_run0 0 0 3 10 (-136507749586644) false = box11439_6_gram37_left := by decide +kernel

private def box11439_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram37_run0 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box11439_6_gram37_right : Option (Grid 12) := box11439_6_gram37_rightRows.map Grid.ofRows
private theorem box11439_6_gram37_right_eq : splitChild? row11439Orientation.signs box11439_6_gram37_run0 0 0 3 10 (-136507749586644) true = box11439_6_gram37_right := by decide +kernel

private def box11439_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram37_left.bind (run row11439Orientation.signs 32 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130321021a772a5a1834253817240a1a27151a082302130321072a532a5a183a073a052a2718150215070a5a18351837083817387538053a05282a585a3a073a753))).map Grid.toRows)
private def box11439_6_gram38_run0 : Option (Grid 12) := box11439_6_gram38_run0Rows.map Grid.ofRows
private theorem box11439_6_gram38_run0_eq : (box11439_6_gram37_left.bind (run row11439Orientation.signs 32 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130321021a772a5a1834253817240a1a27151a082302130321072a532a5a183a073a052a2718150215070a5a18351837083817387538053a05282a585a3a073a753)) = box11439_6_gram38_run0 := by decide +kernel

private def box11439_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram38_run0.bind (run row11439Orientation.signs 32 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130))).map Grid.toRows)
private def box11439_6_gram38_run32 : Option (Grid 12) := box11439_6_gram38_run32Rows.map Grid.ofRows
private theorem box11439_6_gram38_run32_eq : (box11439_6_gram38_run0.bind (run row11439Orientation.signs 32 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130)) = box11439_6_gram38_run32 := by decide +kernel

private def box11439_6_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram38_run32.bind (run row11439Orientation.signs 3 0x7452743272a1))).map Grid.toRows)
private def box11439_6_gram38_run64 : Option (Grid 12) := box11439_6_gram38_run64Rows.map Grid.ofRows
private theorem box11439_6_gram38_run64_eq : (box11439_6_gram38_run32.bind (run row11439Orientation.signs 3 0x7452743272a1)) = box11439_6_gram38_run64 := by decide +kernel

private theorem box11439_6_gram38_run : box11439_6_gram37_left.bind (run row11439Orientation.signs 67 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130321021a772a5a1834253817240a1a27151a082302130321072a532a5a183a073a052a2718150215070a5a18351837083817387538053a05282a585a3a073a753) = box11439_6_gram38_run64 :=
  run_from_eq row11439Orientation.signs 32 35 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130321021a772a5a1834253817240a1a27151a082302130321072a532a5a183a073a052a2718150215070a5a18351837083817387538053a05282a585a3a073a753 box11439_6_gram38_run0_eq (run_from_eq row11439Orientation.signs 32 3 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130 box11439_6_gram38_run32_eq (box11439_6_gram38_run64_eq))

def box11439_6_gram38 : Tree 12 := .close 67 0x7452743272a142a121303210a47521a471a2a172713272a1a271a72121304210321072a5a4757453a1727432a271a72121402130432042103210a17240a1a271a15021402130321021a772a5a1834253817240a1a27151a082302130321072a532a5a183a073a052a2718150215070a5a18351837083817387538053a05282a585a3a073a753
private theorem box11439_6_gram38_checked : box11439_6_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram38_run (by decide +kernel)

private def box11439_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram37_right.bind (run row11439Orientation.signs 9 0x723032a570838753a27185a3a183a173a753))).map Grid.toRows)
private def box11439_6_gram39_run0 : Option (Grid 12) := box11439_6_gram39_run0Rows.map Grid.ofRows
private theorem box11439_6_gram39_run0_eq : (box11439_6_gram37_right.bind (run row11439Orientation.signs 9 0x723032a570838753a27185a3a183a173a753)) = box11439_6_gram39_run0 := by decide +kernel

private theorem box11439_6_gram39_run : box11439_6_gram37_right.bind (run row11439Orientation.signs 9 0x723032a570838753a27185a3a183a173a753) = box11439_6_gram39_run0 :=
  box11439_6_gram39_run0_eq

def box11439_6_gram39 : Tree 12 := .close 9 0x723032a570838753a27185a3a183a173a753
private theorem box11439_6_gram39_checked : box11439_6_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram39_run (by decide +kernel)

def box11439_6_gram37 : Tree 12 := .split 3 0x708381738753 3 10 (-136507749586644) box11439_6_gram38 box11439_6_gram39
private theorem box11439_6_gram37_checked : box11439_6_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram37_run box11439_6_gram37_left_eq box11439_6_gram37_right_eq box11439_6_gram38_checked box11439_6_gram39_checked

def box11439_6_gram35 : Tree 12 := .split 0 0x0 3 5 (-89930292986378) box11439_6_gram36 box11439_6_gram37
private theorem box11439_6_gram35_checked : box11439_6_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram35_run box11439_6_gram35_left_eq box11439_6_gram35_right_eq box11439_6_gram36_checked box11439_6_gram37_checked

def box11439_6_gram33 : Tree 12 := .split 2 0x85a3a753 0 5 (66565018421401) box11439_6_gram34 box11439_6_gram35
private theorem box11439_6_gram33_checked : box11439_6_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram33_run box11439_6_gram33_left_eq box11439_6_gram33_right_eq box11439_6_gram34_checked box11439_6_gram35_checked

def box11439_6_gram19 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box11439_6_gram20 box11439_6_gram33
theorem box11439_6_gram19_checked : box11439_6_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram19_run box11439_6_gram19_left_eq box11439_6_gram19_right_eq box11439_6_gram20_checked box11439_6_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
