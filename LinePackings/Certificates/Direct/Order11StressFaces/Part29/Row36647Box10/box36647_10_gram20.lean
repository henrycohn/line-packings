module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram19_left.bind (run row36647Orientation.signs 8 0x2165615221a661949154615221a6a26595646152))).map Grid.toRows)
private def box36647_10_gram20_run0 : Option (Grid 11) := box36647_10_gram20_run0Rows.map Grid.ofRows
private theorem box36647_10_gram20_run0_eq : (box36647_10_gram19_left.bind (run row36647Orientation.signs 8 0x2165615221a661949154615221a6a26595646152)) = box36647_10_gram20_run0 := by decide +kernel

private def box36647_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram20_run0.bind (run row36647Orientation.signs 2 0x21656152))).map Grid.toRows)
private def box36647_10_gram20_run8 : Option (Grid 11) := box36647_10_gram20_run8Rows.map Grid.ofRows
private theorem box36647_10_gram20_run8_eq : (box36647_10_gram20_run0.bind (run row36647Orientation.signs 2 0x21656152)) = box36647_10_gram20_run8 := by decide +kernel

private theorem box36647_10_gram20_run : box36647_10_gram19_left.bind (run row36647Orientation.signs 10 0x2165615221a661949154615221a6a26595646152) = box36647_10_gram20_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2165615221a661949154615221a6a26595646152 box36647_10_gram20_run0_eq (box36647_10_gram20_run8_eq)

private def box36647_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram20_run8 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram20_left : Option (Grid 11) := box36647_10_gram20_leftRows.map Grid.ofRows
private theorem box36647_10_gram20_left_eq : splitChild? row36647Orientation.signs box36647_10_gram20_run8 0 0 4 5 (23591716447107) false = box36647_10_gram20_left := by decide +kernel

private def box36647_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram20_run8 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram20_right : Option (Grid 11) := box36647_10_gram20_rightRows.map Grid.ofRows
private theorem box36647_10_gram20_right_eq : splitChild? row36647Orientation.signs box36647_10_gram20_run8 0 0 4 5 (23591716447107) true = box36647_10_gram20_right := by decide +kernel

private def box36647_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram20_left.bind (run row36647Orientation.signs 5 0x9154a452426542519541))).map Grid.toRows)
private def box36647_10_gram21_run0 : Option (Grid 11) := box36647_10_gram21_run0Rows.map Grid.ofRows
private theorem box36647_10_gram21_run0_eq : (box36647_10_gram20_left.bind (run row36647Orientation.signs 5 0x9154a452426542519541)) = box36647_10_gram21_run0 := by decide +kernel

private theorem box36647_10_gram21_run : box36647_10_gram20_left.bind (run row36647Orientation.signs 5 0x9154a452426542519541) = box36647_10_gram21_run0 :=
  box36647_10_gram21_run0_eq

private def box36647_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram21_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram21_left : Option (Grid 11) := box36647_10_gram21_leftRows.map Grid.ofRows
private theorem box36647_10_gram21_left_eq : splitChild? row36647Orientation.signs box36647_10_gram21_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram21_left := by decide +kernel

private def box36647_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram21_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram21_right : Option (Grid 11) := box36647_10_gram21_rightRows.map Grid.ofRows
private theorem box36647_10_gram21_right_eq : splitChild? row36647Orientation.signs box36647_10_gram21_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram21_right := by decide +kernel

private def box36647_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram21_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a45021a465216586946194))).map Grid.toRows)
private def box36647_10_gram22_run0 : Option (Grid 11) := box36647_10_gram22_run0Rows.map Grid.ofRows
private theorem box36647_10_gram22_run0_eq : (box36647_10_gram21_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a45021a465216586946194)) = box36647_10_gram22_run0 := by decide +kernel

private def box36647_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram22_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_10_gram22_run8 : Option (Grid 11) := box36647_10_gram22_run8Rows.map Grid.ofRows
private theorem box36647_10_gram22_run8_eq : (box36647_10_gram22_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_10_gram22_run8 := by decide +kernel

private theorem box36647_10_gram22_run : box36647_10_gram21_left.bind (run row36647Orientation.signs 9 0x85a6865485a686a45021a465216586946194) = box36647_10_gram22_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a6865485a686a45021a465216586946194 box36647_10_gram22_run0_eq (box36647_10_gram22_run8_eq)

private def box36647_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram22_run8 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram22_left : Option (Grid 11) := box36647_10_gram22_leftRows.map Grid.ofRows
private theorem box36647_10_gram22_left_eq : splitChild? row36647Orientation.signs box36647_10_gram22_run8 0 0 4 5 (11066392646450) false = box36647_10_gram22_left := by decide +kernel

private def box36647_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram22_run8 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram22_right : Option (Grid 11) := box36647_10_gram22_rightRows.map Grid.ofRows
private theorem box36647_10_gram22_right_eq : splitChild? row36647Orientation.signs box36647_10_gram22_run8 0 0 4 5 (11066392646450) true = box36647_10_gram22_right := by decide +kernel

private def box36647_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram22_left.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a674957195a465426595648654715440519541))).map Grid.toRows)
private def box36647_10_gram23_run0 : Option (Grid 11) := box36647_10_gram23_run0Rows.map Grid.ofRows
private theorem box36647_10_gram23_run0_eq : (box36647_10_gram22_left.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a674957195a465426595648654715440519541)) = box36647_10_gram23_run0 := by decide +kernel

private def box36647_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram23_run0.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a67495))).map Grid.toRows)
private def box36647_10_gram23_run8 : Option (Grid 11) := box36647_10_gram23_run8Rows.map Grid.ofRows
private theorem box36647_10_gram23_run8_eq : (box36647_10_gram23_run0.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a67495)) = box36647_10_gram23_run8 := by decide +kernel

private def box36647_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram23_run8.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a964))).map Grid.toRows)
private def box36647_10_gram23_run16 : Option (Grid 11) := box36647_10_gram23_run16Rows.map Grid.ofRows
private theorem box36647_10_gram23_run16_eq : (box36647_10_gram23_run8.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a964)) = box36647_10_gram23_run16 := by decide +kernel

private def box36647_10_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram23_run16.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a686547254708382738792749280924051))).map Grid.toRows)
private def box36647_10_gram23_run24 : Option (Grid 11) := box36647_10_gram23_run24Rows.map Grid.ofRows
private theorem box36647_10_gram23_run24_eq : (box36647_10_gram23_run16.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a686547254708382738792749280924051)) = box36647_10_gram23_run24 := by decide +kernel

private def box36647_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram23_run24.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a6))).map Grid.toRows)
private def box36647_10_gram23_run32 : Option (Grid 11) := box36647_10_gram23_run32Rows.map Grid.ofRows
private theorem box36647_10_gram23_run32_eq : (box36647_10_gram23_run24.bind (run row36647Orientation.signs 8 0x60526051509770838073809290728742904182a6)) = box36647_10_gram23_run32 := by decide +kernel

private def box36647_10_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram23_run32.bind (run row36647Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36647_10_gram23_run40 : Option (Grid 11) := box36647_10_gram23_run40Rows.map Grid.ofRows
private theorem box36647_10_gram23_run40_eq : (box36647_10_gram23_run32.bind (run row36647Orientation.signs 2 0x60526051)) = box36647_10_gram23_run40 := by decide +kernel

private theorem box36647_10_gram23_run : box36647_10_gram22_left.bind (run row36647Orientation.signs 42 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a674957195a465426595648654715440519541) = box36647_10_gram23_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a674957195a465426595648654715440519541 box36647_10_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a67495 box36647_10_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a964 box36647_10_gram23_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x60526051509770838073809290728742904182a686547254708382738792749280924051 box36647_10_gram23_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x60526051509770838073809290728742904182a6 box36647_10_gram23_run32_eq (box36647_10_gram23_run40_eq)))))

def box36647_10_gram23 : Tree 11 := .close 42 0x60526051509770838073809290728742904182a68654725470838273879274928092405190415021327085a692a682a6a984a96498648654725491542154704185a674957195a465426595648654715440519541
private theorem box36647_10_gram23_checked : box36647_10_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram23_run (by decide +kernel)

private def box36647_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram22_right.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_10_gram24_run0 : Option (Grid 11) := box36647_10_gram24_run0Rows.map Grid.ofRows
private theorem box36647_10_gram24_run0_eq : (box36647_10_gram22_right.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_10_gram24_run0 := by decide +kernel

private theorem box36647_10_gram24_run : box36647_10_gram22_right.bind (run row36647Orientation.signs 2 0x85a68654) = box36647_10_gram24_run0 :=
  box36647_10_gram24_run0_eq

private def box36647_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram24_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram24_left : Option (Grid 11) := box36647_10_gram24_leftRows.map Grid.ofRows
private theorem box36647_10_gram24_left_eq : splitChild? row36647Orientation.signs box36647_10_gram24_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram24_left := by decide +kernel

private def box36647_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram24_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram24_right : Option (Grid 11) := box36647_10_gram24_rightRows.map Grid.ofRows
private theorem box36647_10_gram24_right_eq : splitChild? row36647Orientation.signs box36647_10_gram24_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram24_right := by decide +kernel

private def box36647_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram24_left.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564))).map Grid.toRows)
private def box36647_10_gram25_run0 : Option (Grid 11) := box36647_10_gram25_run0Rows.map Grid.ofRows
private theorem box36647_10_gram25_run0_eq : (box36647_10_gram24_left.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564)) = box36647_10_gram25_run0 := by decide +kernel

private def box36647_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram25_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a9868265a9849864856486547254915440515021))).map Grid.toRows)
private def box36647_10_gram25_run8 : Option (Grid 11) := box36647_10_gram25_run8Rows.map Grid.ofRows
private theorem box36647_10_gram25_run8_eq : (box36647_10_gram25_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a9868265a9849864856486547254915440515021)) = box36647_10_gram25_run8 := by decide +kernel

private def box36647_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram25_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a9868265))).map Grid.toRows)
private def box36647_10_gram25_run16 : Option (Grid 11) := box36647_10_gram25_run16Rows.map Grid.ofRows
private theorem box36647_10_gram25_run16_eq : (box36647_10_gram25_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a9868265)) = box36647_10_gram25_run16 := by decide +kernel

private def box36647_10_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram25_run16.bind (run row36647Orientation.signs 4 0x7210725471547083))).map Grid.toRows)
private def box36647_10_gram25_run24 : Option (Grid 11) := box36647_10_gram25_run24Rows.map Grid.ofRows
private theorem box36647_10_gram25_run24_eq : (box36647_10_gram25_run16.bind (run row36647Orientation.signs 4 0x7210725471547083)) = box36647_10_gram25_run24 := by decide +kernel

private theorem box36647_10_gram25_run : box36647_10_gram24_left.bind (run row36647Orientation.signs 28 0x7210725471547083879274928092904192a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564) = box36647_10_gram25_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7210725471547083879274928092904192a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564 box36647_10_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7210725471547083879274928092904192a682a6a9868265a9849864856486547254915440515021 box36647_10_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x7210725471547083879274928092904192a682a6a9868265 box36647_10_gram25_run16_eq (box36647_10_gram25_run24_eq)))

def box36647_10_gram25 : Tree 11 := .close 28 0x7210725471547083879274928092904192a682a6a9868265a984986485648654725491544051502185a67495a46542652165869461949564
private theorem box36647_10_gram25_checked : box36647_10_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram25_run (by decide +kernel)

private def box36647_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram24_right.bind (run row36647Orientation.signs 8 0x946565949574749274517120725471547083879274928092904182a68265986486549254725491544051502185a67495426521656194956485648654))).map Grid.toRows)
private def box36647_10_gram26_run0 : Option (Grid 11) := box36647_10_gram26_run0Rows.map Grid.ofRows
private theorem box36647_10_gram26_run0_eq : (box36647_10_gram24_right.bind (run row36647Orientation.signs 8 0x946565949574749274517120725471547083879274928092904182a68265986486549254725491544051502185a67495426521656194956485648654)) = box36647_10_gram26_run0 := by decide +kernel

private def box36647_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram26_run0.bind (run row36647Orientation.signs 8 0x946565949574749274517120725471547083879274928092904182a682659864865492547254915440515021))).map Grid.toRows)
private def box36647_10_gram26_run8 : Option (Grid 11) := box36647_10_gram26_run8Rows.map Grid.ofRows
private theorem box36647_10_gram26_run8_eq : (box36647_10_gram26_run0.bind (run row36647Orientation.signs 8 0x946565949574749274517120725471547083879274928092904182a682659864865492547254915440515021)) = box36647_10_gram26_run8 := by decide +kernel

private def box36647_10_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram26_run8.bind (run row36647Orientation.signs 8 0x946565949574749274517120725471547083879274928092904182a6))).map Grid.toRows)
private def box36647_10_gram26_run16 : Option (Grid 11) := box36647_10_gram26_run16Rows.map Grid.ofRows
private theorem box36647_10_gram26_run16_eq : (box36647_10_gram26_run8.bind (run row36647Orientation.signs 8 0x946565949574749274517120725471547083879274928092904182a6)) = box36647_10_gram26_run16 := by decide +kernel

private def box36647_10_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram26_run16.bind (run row36647Orientation.signs 6 0x946565949574749274517120))).map Grid.toRows)
private def box36647_10_gram26_run24 : Option (Grid 11) := box36647_10_gram26_run24Rows.map Grid.ofRows
private theorem box36647_10_gram26_run24_eq : (box36647_10_gram26_run16.bind (run row36647Orientation.signs 6 0x946565949574749274517120)) = box36647_10_gram26_run24 := by decide +kernel

private theorem box36647_10_gram26_run : box36647_10_gram24_right.bind (run row36647Orientation.signs 30 0x946565949574749274517120725471547083879274928092904182a68265986486549254725491544051502185a67495426521656194956485648654) = box36647_10_gram26_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x946565949574749274517120725471547083879274928092904182a68265986486549254725491544051502185a67495426521656194956485648654 box36647_10_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x946565949574749274517120725471547083879274928092904182a682659864865492547254915440515021 box36647_10_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x946565949574749274517120725471547083879274928092904182a6 box36647_10_gram26_run16_eq (box36647_10_gram26_run24_eq)))

def box36647_10_gram26 : Tree 11 := .close 30 0x946565949574749274517120725471547083879274928092904182a68265986486549254725491544051502185a67495426521656194956485648654
private theorem box36647_10_gram26_checked : box36647_10_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram26_run (by decide +kernel)

def box36647_10_gram24 : Tree 11 := .split 2 0x85a68654 4 6 (-186420925855644) box36647_10_gram25 box36647_10_gram26
private theorem box36647_10_gram24_checked : box36647_10_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram24_run box36647_10_gram24_left_eq box36647_10_gram24_right_eq box36647_10_gram25_checked box36647_10_gram26_checked

def box36647_10_gram22 : Tree 11 := .split 9 0x85a6865485a686a45021a465216586946194 4 5 (11066392646450) box36647_10_gram23 box36647_10_gram24
private theorem box36647_10_gram22_checked : box36647_10_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram22_run box36647_10_gram22_left_eq box36647_10_gram22_right_eq box36647_10_gram23_checked box36647_10_gram24_checked

private def box36647_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram21_right.bind (run row36647Orientation.signs 8 0x321031203210312032103120502121656194))).map Grid.toRows)
private def box36647_10_gram27_run0 : Option (Grid 11) := box36647_10_gram27_run0Rows.map Grid.ofRows
private theorem box36647_10_gram27_run0_eq : (box36647_10_gram21_right.bind (run row36647Orientation.signs 8 0x321031203210312032103120502121656194)) = box36647_10_gram27_run0 := by decide +kernel

private def box36647_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram27_run0.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_10_gram27_run8 : Option (Grid 11) := box36647_10_gram27_run8Rows.map Grid.ofRows
private theorem box36647_10_gram27_run8_eq : (box36647_10_gram27_run0.bind (run row36647Orientation.signs 1 0x3210)) = box36647_10_gram27_run8 := by decide +kernel

private theorem box36647_10_gram27_run : box36647_10_gram21_right.bind (run row36647Orientation.signs 9 0x321031203210312032103120502121656194) = box36647_10_gram27_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x321031203210312032103120502121656194 box36647_10_gram27_run0_eq (box36647_10_gram27_run8_eq)

private def box36647_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram27_run8 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram27_left : Option (Grid 11) := box36647_10_gram27_leftRows.map Grid.ofRows
private theorem box36647_10_gram27_left_eq : splitChild? row36647Orientation.signs box36647_10_gram27_run8 0 0 4 5 (11066392646450) false = box36647_10_gram27_left := by decide +kernel

private def box36647_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram27_run8 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram27_right : Option (Grid 11) := box36647_10_gram27_rightRows.map Grid.ofRows
private theorem box36647_10_gram27_right_eq : splitChild? row36647Orientation.signs box36647_10_gram27_run8 0 0 4 5 (11066392646450) true = box36647_10_gram27_right := by decide +kernel

private def box36647_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram27_left.bind (run row36647Orientation.signs 8 0x86a181949864827387427254915482a57495a4654265956485646154a052405195415041))).map Grid.toRows)
private def box36647_10_gram28_run0 : Option (Grid 11) := box36647_10_gram28_run0Rows.map Grid.ofRows
private theorem box36647_10_gram28_run0_eq : (box36647_10_gram27_left.bind (run row36647Orientation.signs 8 0x86a181949864827387427254915482a57495a4654265956485646154a052405195415041)) = box36647_10_gram28_run0 := by decide +kernel

private def box36647_10_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram28_run0.bind (run row36647Orientation.signs 8 0x86a181949864827387427254915482a57495a465))).map Grid.toRows)
private def box36647_10_gram28_run8 : Option (Grid 11) := box36647_10_gram28_run8Rows.map Grid.ofRows
private theorem box36647_10_gram28_run8_eq : (box36647_10_gram28_run0.bind (run row36647Orientation.signs 8 0x86a181949864827387427254915482a57495a465)) = box36647_10_gram28_run8 := by decide +kernel

private def box36647_10_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram28_run8.bind (run row36647Orientation.signs 2 0x86a18194))).map Grid.toRows)
private def box36647_10_gram28_run16 : Option (Grid 11) := box36647_10_gram28_run16Rows.map Grid.ofRows
private theorem box36647_10_gram28_run16_eq : (box36647_10_gram28_run8.bind (run row36647Orientation.signs 2 0x86a18194)) = box36647_10_gram28_run16 := by decide +kernel

private theorem box36647_10_gram28_run : box36647_10_gram27_left.bind (run row36647Orientation.signs 18 0x86a181949864827387427254915482a57495a4654265956485646154a052405195415041) = box36647_10_gram28_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x86a181949864827387427254915482a57495a4654265956485646154a052405195415041 box36647_10_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x86a181949864827387427254915482a57495a465 box36647_10_gram28_run8_eq (box36647_10_gram28_run16_eq))

private def box36647_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram28_run16 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram28_left : Option (Grid 11) := box36647_10_gram28_leftRows.map Grid.ofRows
private theorem box36647_10_gram28_left_eq : splitChild? row36647Orientation.signs box36647_10_gram28_run16 0 0 4 6 (-161370278254331) false = box36647_10_gram28_left := by decide +kernel

private def box36647_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram28_run16 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram28_right : Option (Grid 11) := box36647_10_gram28_rightRows.map Grid.ofRows
private theorem box36647_10_gram28_right_eq : splitChild? row36647Orientation.signs box36647_10_gram28_run16 0 0 4 6 (-161370278254331) true = box36647_10_gram28_right := by decide +kernel

private def box36647_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram28_left.bind (run row36647Orientation.signs 8 0x5210509770838073874280a982a674954265216586a486946194a964986495649041))).map Grid.toRows)
private def box36647_10_gram29_run0 : Option (Grid 11) := box36647_10_gram29_run0Rows.map Grid.ofRows
private theorem box36647_10_gram29_run0_eq : (box36647_10_gram28_left.bind (run row36647Orientation.signs 8 0x5210509770838073874280a982a674954265216586a486946194a964986495649041)) = box36647_10_gram29_run0 := by decide +kernel

private def box36647_10_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram29_run0.bind (run row36647Orientation.signs 8 0x5210509770838073874280a982a674954265))).map Grid.toRows)
private def box36647_10_gram29_run8 : Option (Grid 11) := box36647_10_gram29_run8Rows.map Grid.ofRows
private theorem box36647_10_gram29_run8_eq : (box36647_10_gram29_run0.bind (run row36647Orientation.signs 8 0x5210509770838073874280a982a674954265)) = box36647_10_gram29_run8 := by decide +kernel

private def box36647_10_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram29_run8.bind (run row36647Orientation.signs 1 0x5210))).map Grid.toRows)
private def box36647_10_gram29_run16 : Option (Grid 11) := box36647_10_gram29_run16Rows.map Grid.ofRows
private theorem box36647_10_gram29_run16_eq : (box36647_10_gram29_run8.bind (run row36647Orientation.signs 1 0x5210)) = box36647_10_gram29_run16 := by decide +kernel

private theorem box36647_10_gram29_run : box36647_10_gram28_left.bind (run row36647Orientation.signs 17 0x5210509770838073874280a982a674954265216586a486946194a964986495649041) = box36647_10_gram29_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x5210509770838073874280a982a674954265216586a486946194a964986495649041 box36647_10_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x5210509770838073874280a982a674954265 box36647_10_gram29_run8_eq (box36647_10_gram29_run16_eq))

def box36647_10_gram29 : Tree 11 := .close 17 0x5210509770838073874280a982a674954265216586a486946194a964986495649041
private theorem box36647_10_gram29_checked : box36647_10_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram29_run (by decide +kernel)

private def box36647_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram28_right.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6749521656194a96498649564))).map Grid.toRows)
private def box36647_10_gram30_run0 : Option (Grid 11) := box36647_10_gram30_run0Rows.map Grid.ofRows
private theorem box36647_10_gram30_run0_eq : (box36647_10_gram28_right.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6749521656194a96498649564)) = box36647_10_gram30_run0 := by decide +kernel

private def box36647_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram30_run0.bind (run row36647Orientation.signs 7 0x5210509770838073809287429041))).map Grid.toRows)
private def box36647_10_gram30_run8 : Option (Grid 11) := box36647_10_gram30_run8Rows.map Grid.ofRows
private theorem box36647_10_gram30_run8_eq : (box36647_10_gram30_run0.bind (run row36647Orientation.signs 7 0x5210509770838073809287429041)) = box36647_10_gram30_run8 := by decide +kernel

private theorem box36647_10_gram30_run : box36647_10_gram28_right.bind (run row36647Orientation.signs 15 0x521050977083807380928742904182a992a6749521656194a96498649564) = box36647_10_gram30_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x521050977083807380928742904182a992a6749521656194a96498649564 box36647_10_gram30_run0_eq (box36647_10_gram30_run8_eq)

def box36647_10_gram30 : Tree 11 := .close 15 0x521050977083807380928742904182a992a6749521656194a96498649564
private theorem box36647_10_gram30_checked : box36647_10_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram30_run (by decide +kernel)

def box36647_10_gram28 : Tree 11 := .split 18 0x86a181949864827387427254915482a57495a4654265956485646154a052405195415041 4 6 (-161370278254331) box36647_10_gram29 box36647_10_gram30
private theorem box36647_10_gram28_checked : box36647_10_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram28_run box36647_10_gram28_left_eq box36647_10_gram28_right_eq box36647_10_gram29_checked box36647_10_gram30_checked

private def box36647_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram27_right.bind (run row36647Orientation.signs 8 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547692749676547254749676547692749286a49254a465426595644251))).map Grid.toRows)
private def box36647_10_gram31_run0 : Option (Grid 11) := box36647_10_gram31_run0Rows.map Grid.ofRows
private theorem box36647_10_gram31_run0_eq : (box36647_10_gram27_right.bind (run row36647Orientation.signs 8 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547692749676547254749676547692749286a49254a465426595644251)) = box36647_10_gram31_run0 := by decide +kernel

private def box36647_10_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_run0.bind (run row36647Orientation.signs 8 0x74967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254769274967654725474967654769274967654725474967654))).map Grid.toRows)
private def box36647_10_gram31_run8 : Option (Grid 11) := box36647_10_gram31_run8Rows.map Grid.ofRows
private theorem box36647_10_gram31_run8_eq : (box36647_10_gram31_run0.bind (run row36647Orientation.signs 8 0x74967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254769274967654725474967654769274967654725474967654)) = box36647_10_gram31_run8 := by decide +kernel

private def box36647_10_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_run8.bind (run row36647Orientation.signs 8 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254))).map Grid.toRows)
private def box36647_10_gram31_run16 : Option (Grid 11) := box36647_10_gram31_run16Rows.map Grid.ofRows
private theorem box36647_10_gram31_run16_eq : (box36647_10_gram31_run8.bind (run row36647Orientation.signs 8 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254)) = box36647_10_gram31_run16 := by decide +kernel

private def box36647_10_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_run16.bind (run row36647Orientation.signs 8 0x7496765472547692749676547254769274967654725476927496765472547692749676547254))).map Grid.toRows)
private def box36647_10_gram31_run24 : Option (Grid 11) := box36647_10_gram31_run24Rows.map Grid.ofRows
private theorem box36647_10_gram31_run24_eq : (box36647_10_gram31_run16.bind (run row36647Orientation.signs 8 0x7496765472547692749676547254769274967654725476927496765472547692749676547254)) = box36647_10_gram31_run24 := by decide +kernel

private def box36647_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_run24.bind (run row36647Orientation.signs 8 0x74967654725476927496765472547692749676547254))).map Grid.toRows)
private def box36647_10_gram31_run32 : Option (Grid 11) := box36647_10_gram31_run32Rows.map Grid.ofRows
private theorem box36647_10_gram31_run32_eq : (box36647_10_gram31_run24.bind (run row36647Orientation.signs 8 0x74967654725476927496765472547692749676547254)) = box36647_10_gram31_run32 := by decide +kernel

private def box36647_10_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_run32.bind (run row36647Orientation.signs 3 0x749676547254))).map Grid.toRows)
private def box36647_10_gram31_run40 : Option (Grid 11) := box36647_10_gram31_run40Rows.map Grid.ofRows
private theorem box36647_10_gram31_run40_eq : (box36647_10_gram31_run32.bind (run row36647Orientation.signs 3 0x749676547254)) = box36647_10_gram31_run40 := by decide +kernel

private theorem box36647_10_gram31_run : box36647_10_gram27_right.bind (run row36647Orientation.signs 43 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547692749676547254749676547692749286a49254a465426595644251) = box36647_10_gram31_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547692749676547254749676547692749286a49254a465426595644251 box36647_10_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x74967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254769274967654725474967654769274967654725474967654 box36647_10_gram31_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254 box36647_10_gram31_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7496765472547692749676547254769274967654725476927496765472547692749676547254 box36647_10_gram31_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x74967654725476927496765472547692749676547254 box36647_10_gram31_run32_eq (box36647_10_gram31_run40_eq)))))

private def box36647_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram31_run40 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram31_left : Option (Grid 11) := box36647_10_gram31_leftRows.map Grid.ofRows
private theorem box36647_10_gram31_left_eq : splitChild? row36647Orientation.signs box36647_10_gram31_run40 0 0 4 6 (-161370278254331) false = box36647_10_gram31_left := by decide +kernel

private def box36647_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram31_run40 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram31_right : Option (Grid 11) := box36647_10_gram31_rightRows.map Grid.ofRows
private theorem box36647_10_gram31_right_eq : splitChild? row36647Orientation.signs box36647_10_gram31_run40 0 0 4 6 (-161370278254331) true = box36647_10_gram31_right := by decide +kernel

private def box36647_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_left.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5a4654265216586a48694619495648564))).map Grid.toRows)
private def box36647_10_gram32_run0 : Option (Grid 11) := box36647_10_gram32_run0Rows.map Grid.ofRows
private theorem box36647_10_gram32_run0_eq : (box36647_10_gram31_left.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5a4654265216586a48694619495648564)) = box36647_10_gram32_run0 := by decide +kernel

private def box36647_10_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram32_run0.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5))).map Grid.toRows)
private def box36647_10_gram32_run8 : Option (Grid 11) := box36647_10_gram32_run8Rows.map Grid.ofRows
private theorem box36647_10_gram32_run8_eq : (box36647_10_gram32_run0.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5)) = box36647_10_gram32_run8 := by decide +kernel

private def box36647_10_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram32_run8.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a9649864765492547254))).map Grid.toRows)
private def box36647_10_gram32_run16 : Option (Grid 11) := box36647_10_gram32_run16Rows.map Grid.ofRows
private theorem box36647_10_gram32_run16_eq : (box36647_10_gram32_run8.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a9649864765492547254)) = box36647_10_gram32_run16 := by decide +kernel

private def box36647_10_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram32_run16.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a9))).map Grid.toRows)
private def box36647_10_gram32_run24 : Option (Grid 11) := box36647_10_gram32_run24Rows.map Grid.ofRows
private theorem box36647_10_gram32_run24_eq : (box36647_10_gram32_run16.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254715470838273749280928742904182a9)) = box36647_10_gram32_run24 := by decide +kernel

private def box36647_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram32_run24.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254))).map Grid.toRows)
private def box36647_10_gram32_run32 : Option (Grid 11) := box36647_10_gram32_run32Rows.map Grid.ofRows
private theorem box36647_10_gram32_run32_eq : (box36647_10_gram32_run24.bind (run row36647Orientation.signs 8 0x8073809290728742745190517051712050977254)) = box36647_10_gram32_run32 := by decide +kernel

private def box36647_10_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram32_run32.bind (run row36647Orientation.signs 2 0x80738092))).map Grid.toRows)
private def box36647_10_gram32_run40 : Option (Grid 11) := box36647_10_gram32_run40Rows.map Grid.ofRows
private theorem box36647_10_gram32_run40_eq : (box36647_10_gram32_run32.bind (run row36647Orientation.signs 2 0x80738092)) = box36647_10_gram32_run40 := by decide +kernel

private theorem box36647_10_gram32_run : box36647_10_gram31_left.bind (run row36647Orientation.signs 42 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5a4654265216586a48694619495648564) = box36647_10_gram32_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5a4654265216586a48694619495648564 box36647_10_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5 box36647_10_gram32_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a9649864765492547254 box36647_10_gram32_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x8073809290728742745190517051712050977254715470838273749280928742904182a9 box36647_10_gram32_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x8073809290728742745190517051712050977254 box36647_10_gram32_run32_eq (box36647_10_gram32_run40_eq)))))

def box36647_10_gram32 : Tree 11 := .close 42 0x8073809290728742745190517051712050977254715470838273749280928742904182a97496a9849574a96498647654925472549154827387424051502182a6749682a5a4654265216586a48694619495648564
private theorem box36647_10_gram32_checked : box36647_10_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram32_run (by decide +kernel)

private def box36647_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram31_right.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194a9649864956485649164765472547692))).map Grid.toRows)
private def box36647_10_gram33_run0 : Option (Grid 11) := box36647_10_gram33_run0Rows.map Grid.ofRows
private theorem box36647_10_gram33_run0_eq : (box36647_10_gram31_right.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194a9649864956485649164765472547692)) = box36647_10_gram33_run0 := by decide +kernel

private def box36647_10_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram33_run0.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194))).map Grid.toRows)
private def box36647_10_gram33_run8 : Option (Grid 11) := box36647_10_gram33_run8Rows.map Grid.ofRows
private theorem box36647_10_gram33_run8_eq : (box36647_10_gram33_run0.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194)) = box36647_10_gram33_run8 := by decide +kernel

private def box36647_10_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram33_run8.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a140515021))).map Grid.toRows)
private def box36647_10_gram33_run16 : Option (Grid 11) := box36647_10_gram33_run16Rows.map Grid.ofRows
private theorem box36647_10_gram33_run16_eq : (box36647_10_gram33_run8.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a140515021)) = box36647_10_gram33_run16 := by decide +kernel

private def box36647_10_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram33_run16.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a96498647654))).map Grid.toRows)
private def box36647_10_gram33_run24 : Option (Grid 11) := box36647_10_gram33_run24Rows.map Grid.ofRows
private theorem box36647_10_gram33_run24_eq : (box36647_10_gram33_run16.bind (run row36647Orientation.signs 8 0x5120521050977083807380928742904182a97496a96498647654)) = box36647_10_gram33_run24 := by decide +kernel

private def box36647_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram33_run24.bind (run row36647Orientation.signs 5 0x51205210509770838073))).map Grid.toRows)
private def box36647_10_gram33_run32 : Option (Grid 11) := box36647_10_gram33_run32Rows.map Grid.ofRows
private theorem box36647_10_gram33_run32_eq : (box36647_10_gram33_run24.bind (run row36647Orientation.signs 5 0x51205210509770838073)) = box36647_10_gram33_run32 := by decide +kernel

private theorem box36647_10_gram33_run : box36647_10_gram31_right.bind (run row36647Orientation.signs 37 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194a9649864956485649164765472547692) = box36647_10_gram33_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194a9649864956485649164765472547692 box36647_10_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194 box36647_10_gram33_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a140515021 box36647_10_gram33_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x5120521050977083807380928742904182a97496a96498647654 box36647_10_gram33_run24_eq (box36647_10_gram33_run32_eq))))

def box36647_10_gram33 : Tree 11 := .close 37 0x5120521050977083807380928742904182a97496a964986476549254725491548273874286a14051502182a9749682a5a4654265216581946194a9649864956485649164765472547692
private theorem box36647_10_gram33_checked : box36647_10_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram33_run (by decide +kernel)

def box36647_10_gram31 : Tree 11 := .split 43 0x749676547254769274967654725476927496765472547692749676547254769274967654725476927496765472547692749676547254749676547692749676547254749676547692749286a49254a465426595644251 4 6 (-161370278254331) box36647_10_gram32 box36647_10_gram33
private theorem box36647_10_gram31_checked : box36647_10_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram31_run box36647_10_gram31_left_eq box36647_10_gram31_right_eq box36647_10_gram32_checked box36647_10_gram33_checked

def box36647_10_gram27 : Tree 11 := .split 9 0x321031203210312032103120502121656194 4 5 (11066392646450) box36647_10_gram28 box36647_10_gram31
private theorem box36647_10_gram27_checked : box36647_10_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram27_run box36647_10_gram27_left_eq box36647_10_gram27_right_eq box36647_10_gram28_checked box36647_10_gram31_checked

def box36647_10_gram21 : Tree 11 := .split 5 0x9154a452426542519541 4 6 (-173895602054987) box36647_10_gram22 box36647_10_gram27
private theorem box36647_10_gram21_checked : box36647_10_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram21_run box36647_10_gram21_left_eq box36647_10_gram21_right_eq box36647_10_gram22_checked box36647_10_gram27_checked

private def box36647_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram20_right.bind (run row36647Orientation.signs 5 0x42512165619491549564))).map Grid.toRows)
private def box36647_10_gram34_run0 : Option (Grid 11) := box36647_10_gram34_run0Rows.map Grid.ofRows
private theorem box36647_10_gram34_run0_eq : (box36647_10_gram20_right.bind (run row36647Orientation.signs 5 0x42512165619491549564)) = box36647_10_gram34_run0 := by decide +kernel

private theorem box36647_10_gram34_run : box36647_10_gram20_right.bind (run row36647Orientation.signs 5 0x42512165619491549564) = box36647_10_gram34_run0 :=
  box36647_10_gram34_run0_eq

private def box36647_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram34_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram34_left : Option (Grid 11) := box36647_10_gram34_leftRows.map Grid.ofRows
private theorem box36647_10_gram34_left_eq : splitChild? row36647Orientation.signs box36647_10_gram34_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram34_left := by decide +kernel

private def box36647_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram34_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram34_right : Option (Grid 11) := box36647_10_gram34_rightRows.map Grid.ofRows
private theorem box36647_10_gram34_right_eq : splitChild? row36647Orientation.signs box36647_10_gram34_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram34_right := by decide +kernel

private def box36647_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram34_left.bind (run row36647Orientation.signs 5 0x43a8a465a45242658694))).map Grid.toRows)
private def box36647_10_gram35_run0 : Option (Grid 11) := box36647_10_gram35_run0Rows.map Grid.ofRows
private theorem box36647_10_gram35_run0_eq : (box36647_10_gram34_left.bind (run row36647Orientation.signs 5 0x43a8a465a45242658694)) = box36647_10_gram35_run0 := by decide +kernel

private theorem box36647_10_gram35_run : box36647_10_gram34_left.bind (run row36647Orientation.signs 5 0x43a8a465a45242658694) = box36647_10_gram35_run0 :=
  box36647_10_gram35_run0_eq

private def box36647_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram35_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram35_left : Option (Grid 11) := box36647_10_gram35_leftRows.map Grid.ofRows
private theorem box36647_10_gram35_left_eq : splitChild? row36647Orientation.signs box36647_10_gram35_run0 0 0 4 5 (36117040247763) false = box36647_10_gram35_left := by decide +kernel

private def box36647_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram35_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram35_right : Option (Grid 11) := box36647_10_gram35_rightRows.map Grid.ofRows
private theorem box36647_10_gram35_right_eq : splitChild? row36647Orientation.signs box36647_10_gram35_run0 0 0 4 5 (36117040247763) true = box36647_10_gram35_right := by decide +kernel

private def box36647_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram35_left.bind (run row36647Orientation.signs 3 0x86a4a4654251))).map Grid.toRows)
private def box36647_10_gram36_run0 : Option (Grid 11) := box36647_10_gram36_run0Rows.map Grid.ofRows
private theorem box36647_10_gram36_run0_eq : (box36647_10_gram35_left.bind (run row36647Orientation.signs 3 0x86a4a4654251)) = box36647_10_gram36_run0 := by decide +kernel

private theorem box36647_10_gram36_run : box36647_10_gram35_left.bind (run row36647Orientation.signs 3 0x86a4a4654251) = box36647_10_gram36_run0 :=
  box36647_10_gram36_run0_eq

private def box36647_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram36_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram36_left : Option (Grid 11) := box36647_10_gram36_leftRows.map Grid.ofRows
private theorem box36647_10_gram36_left_eq : splitChild? row36647Orientation.signs box36647_10_gram36_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram36_left := by decide +kernel

private def box36647_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram36_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram36_right : Option (Grid 11) := box36647_10_gram36_rightRows.map Grid.ofRows
private theorem box36647_10_gram36_right_eq : splitChild? row36647Orientation.signs box36647_10_gram36_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram36_right := by decide +kernel

private def box36647_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram36_left.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254215485a642a67495a465426586949564))).map Grid.toRows)
private def box36647_10_gram37_run0 : Option (Grid 11) := box36647_10_gram37_run0Rows.map Grid.ofRows
private theorem box36647_10_gram37_run0_eq : (box36647_10_gram36_left.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254215485a642a67495a465426586949564)) = box36647_10_gram37_run0 := by decide +kernel

private def box36647_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram37_run0.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254))).map Grid.toRows)
private def box36647_10_gram37_run8 : Option (Grid 11) := box36647_10_gram37_run8Rows.map Grid.ofRows
private theorem box36647_10_gram37_run8_eq : (box36647_10_gram37_run0.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254)) = box36647_10_gram37_run8 := by decide +kernel

private def box36647_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram37_run8.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6))).map Grid.toRows)
private def box36647_10_gram37_run16 : Option (Grid 11) := box36647_10_gram37_run16Rows.map Grid.ofRows
private theorem box36647_10_gram37_run16_eq : (box36647_10_gram37_run8.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6)) = box36647_10_gram37_run16 := by decide +kernel

private def box36647_10_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram37_run16.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a6))).map Grid.toRows)
private def box36647_10_gram37_run24 : Option (Grid 11) := box36647_10_gram37_run24Rows.map Grid.ofRows
private theorem box36647_10_gram37_run24_eq : (box36647_10_gram37_run16.bind (run row36647Orientation.signs 8 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a6)) = box36647_10_gram37_run24 := by decide +kernel

private def box36647_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram37_run24.bind (run row36647Orientation.signs 8 0x547374924351534131205397438593547254325453425397))).map Grid.toRows)
private def box36647_10_gram37_run32 : Option (Grid 11) := box36647_10_gram37_run32Rows.map Grid.ofRows
private theorem box36647_10_gram37_run32_eq : (box36647_10_gram37_run24.bind (run row36647Orientation.signs 8 0x547374924351534131205397438593547254325453425397)) = box36647_10_gram37_run32 := by decide +kernel

private def box36647_10_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram37_run32.bind (run row36647Orientation.signs 4 0x5473749243515341))).map Grid.toRows)
private def box36647_10_gram37_run40 : Option (Grid 11) := box36647_10_gram37_run40Rows.map Grid.ofRows
private theorem box36647_10_gram37_run40_eq : (box36647_10_gram37_run32.bind (run row36647Orientation.signs 4 0x5473749243515341)) = box36647_10_gram37_run40 := by decide +kernel

private theorem box36647_10_gram37_run : box36647_10_gram36_left.bind (run row36647Orientation.signs 44 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254215485a642a67495a465426586949564) = box36647_10_gram37_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254215485a642a67495a465426586949564 box36647_10_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254 box36647_10_gram37_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6 box36647_10_gram37_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a6 box36647_10_gram37_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x547374924351534131205397438593547254325453425397 box36647_10_gram37_run32_eq (box36647_10_gram37_run40_eq)))))

def box36647_10_gram37 : Tree 11 := .close 44 0x54737492435153413120539743859354725432545342539743859574749293824372539785a682a682659864865472547492938285a682a6986486547254749285a6856486549254215485a642a67495a465426586949564
private theorem box36647_10_gram37_checked : box36647_10_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram37_run (by decide +kernel)

private def box36647_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram36_right.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6a964925491542154a465426595648564))).map Grid.toRows)
private def box36647_10_gram38_run0 : Option (Grid 11) := box36647_10_gram38_run0Rows.map Grid.ofRows
private theorem box36647_10_gram38_run0_eq : (box36647_10_gram36_right.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6a964925491542154a465426595648564)) = box36647_10_gram38_run0 := by decide +kernel

private def box36647_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram38_run0.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6))).map Grid.toRows)
private def box36647_10_gram38_run8 : Option (Grid 11) := box36647_10_gram38_run8Rows.map Grid.ofRows
private theorem box36647_10_gram38_run8_eq : (box36647_10_gram38_run0.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6)) = box36647_10_gram38_run8 := by decide +kernel

private def box36647_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram38_run8.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a6))).map Grid.toRows)
private def box36647_10_gram38_run16 : Option (Grid 11) := box36647_10_gram38_run16Rows.map Grid.ofRows
private theorem box36647_10_gram38_run16_eq : (box36647_10_gram38_run8.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a6)) = box36647_10_gram38_run16 := by decide +kernel

private def box36647_10_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram38_run16.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492))).map Grid.toRows)
private def box36647_10_gram38_run24 : Option (Grid 11) := box36647_10_gram38_run24Rows.map Grid.ofRows
private theorem box36647_10_gram38_run24_eq : (box36647_10_gram38_run16.bind (run row36647Orientation.signs 8 0x72107154708380727083827380738092874282a998648654725482737492)) = box36647_10_gram38_run24 := by decide +kernel

private def box36647_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram38_run24.bind (run row36647Orientation.signs 7 0x7210715470838072708382738073))).map Grid.toRows)
private def box36647_10_gram38_run32 : Option (Grid 11) := box36647_10_gram38_run32Rows.map Grid.ofRows
private theorem box36647_10_gram38_run32_eq : (box36647_10_gram38_run24.bind (run row36647Orientation.signs 7 0x7210715470838072708382738073)) = box36647_10_gram38_run32 := by decide +kernel

private theorem box36647_10_gram38_run : box36647_10_gram36_right.bind (run row36647Orientation.signs 39 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6a964925491542154a465426595648564) = box36647_10_gram38_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6a964925491542154a465426595648564 box36647_10_gram38_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6 box36647_10_gram38_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a6 box36647_10_gram38_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x72107154708380727083827380738092874282a998648654725482737492 box36647_10_gram38_run24_eq (box36647_10_gram38_run32_eq))))

def box36647_10_gram38 : Tree 11 := .close 39 0x72107154708380727083827380738092874282a998648654725482737492874272548273749287429041321085a682a586547254749240515021312085a6a964925491542154a465426595648564
private theorem box36647_10_gram38_checked : box36647_10_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram38_run (by decide +kernel)

def box36647_10_gram36 : Tree 11 := .split 3 0x86a4a4654251 4 6 (-186420925855644) box36647_10_gram37 box36647_10_gram38
private theorem box36647_10_gram36_checked : box36647_10_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram36_run box36647_10_gram36_left_eq box36647_10_gram36_right_eq box36647_10_gram37_checked box36647_10_gram38_checked

private def box36647_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram35_right.bind (run row36647Orientation.signs 8 0x32103120321031204265216561544251))).map Grid.toRows)
private def box36647_10_gram39_run0 : Option (Grid 11) := box36647_10_gram39_run0Rows.map Grid.ofRows
private theorem box36647_10_gram39_run0_eq : (box36647_10_gram35_right.bind (run row36647Orientation.signs 8 0x32103120321031204265216561544251)) = box36647_10_gram39_run0 := by decide +kernel

private theorem box36647_10_gram39_run : box36647_10_gram35_right.bind (run row36647Orientation.signs 8 0x32103120321031204265216561544251) = box36647_10_gram39_run0 :=
  box36647_10_gram39_run0_eq

private def box36647_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram39_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram39_left : Option (Grid 11) := box36647_10_gram39_leftRows.map Grid.ofRows
private theorem box36647_10_gram39_left_eq : splitChild? row36647Orientation.signs box36647_10_gram39_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram39_left := by decide +kernel

private def box36647_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram39_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram39_right : Option (Grid 11) := box36647_10_gram39_rightRows.map Grid.ofRows
private theorem box36647_10_gram39_right_eq : splitChild? row36647Orientation.signs box36647_10_gram39_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram39_right := by decide +kernel

private def box36647_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram39_left.bind (run row36647Orientation.signs 7 0x8564925485a6749586a486949564))).map Grid.toRows)
private def box36647_10_gram40_run0 : Option (Grid 11) := box36647_10_gram40_run0Rows.map Grid.ofRows
private theorem box36647_10_gram40_run0_eq : (box36647_10_gram39_left.bind (run row36647Orientation.signs 7 0x8564925485a6749586a486949564)) = box36647_10_gram40_run0 := by decide +kernel

private theorem box36647_10_gram40_run : box36647_10_gram39_left.bind (run row36647Orientation.signs 7 0x8564925485a6749586a486949564) = box36647_10_gram40_run0 :=
  box36647_10_gram40_run0_eq

private def box36647_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram40_run0 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram40_left : Option (Grid 11) := box36647_10_gram40_leftRows.map Grid.ofRows
private theorem box36647_10_gram40_left_eq : splitChild? row36647Orientation.signs box36647_10_gram40_run0 0 0 5 6 (61167687849076) false = box36647_10_gram40_left := by decide +kernel

private def box36647_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram40_run0 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram40_right : Option (Grid 11) := box36647_10_gram40_rightRows.map Grid.ofRows
private theorem box36647_10_gram40_right_eq : splitChild? row36647Orientation.signs box36647_10_gram40_run0 0 0 5 6 (61167687849076) true = box36647_10_gram40_right := by decide +kernel

private def box36647_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram40_left.bind (run row36647Orientation.signs 8 0x721072547154708387927492804182a6986486549254725481544051502185a681a6a2654265216595648564865461547492))).map Grid.toRows)
private def box36647_10_gram41_run0 : Option (Grid 11) := box36647_10_gram41_run0Rows.map Grid.ofRows
private theorem box36647_10_gram41_run0_eq : (box36647_10_gram40_left.bind (run row36647Orientation.signs 8 0x721072547154708387927492804182a6986486549254725481544051502185a681a6a2654265216595648564865461547492)) = box36647_10_gram41_run0 := by decide +kernel

private def box36647_10_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram41_run0.bind (run row36647Orientation.signs 8 0x721072547154708387927492804182a6986486549254725481544051502185a681a6))).map Grid.toRows)
private def box36647_10_gram41_run8 : Option (Grid 11) := box36647_10_gram41_run8Rows.map Grid.ofRows
private theorem box36647_10_gram41_run8_eq : (box36647_10_gram41_run0.bind (run row36647Orientation.signs 8 0x721072547154708387927492804182a6986486549254725481544051502185a681a6)) = box36647_10_gram41_run8 := by decide +kernel

private def box36647_10_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram41_run8.bind (run row36647Orientation.signs 8 0x721072547154708387927492804182a69864))).map Grid.toRows)
private def box36647_10_gram41_run16 : Option (Grid 11) := box36647_10_gram41_run16Rows.map Grid.ofRows
private theorem box36647_10_gram41_run16_eq : (box36647_10_gram41_run8.bind (run row36647Orientation.signs 8 0x721072547154708387927492804182a69864)) = box36647_10_gram41_run16 := by decide +kernel

private def box36647_10_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram41_run16.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_10_gram41_run24 : Option (Grid 11) := box36647_10_gram41_run24Rows.map Grid.ofRows
private theorem box36647_10_gram41_run24_eq : (box36647_10_gram41_run16.bind (run row36647Orientation.signs 1 0x7210)) = box36647_10_gram41_run24 := by decide +kernel

private theorem box36647_10_gram41_run : box36647_10_gram40_left.bind (run row36647Orientation.signs 25 0x721072547154708387927492804182a6986486549254725481544051502185a681a6a2654265216595648564865461547492) = box36647_10_gram41_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x721072547154708387927492804182a6986486549254725481544051502185a681a6a2654265216595648564865461547492 box36647_10_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x721072547154708387927492804182a6986486549254725481544051502185a681a6 box36647_10_gram41_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x721072547154708387927492804182a69864 box36647_10_gram41_run16_eq (box36647_10_gram41_run24_eq)))

def box36647_10_gram41 : Tree 11 := .close 25 0x721072547154708387927492804182a6986486549254725481544051502185a681a6a2654265216595648564865461547492
private theorem box36647_10_gram41_checked : box36647_10_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram41_run (by decide +kernel)

private def box36647_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram40_right.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a692547254815474924051502185a681a6426521658654725461547492))).map Grid.toRows)
private def box36647_10_gram42_run0 : Option (Grid 11) := box36647_10_gram42_run0Rows.map Grid.ofRows
private theorem box36647_10_gram42_run0_eq : (box36647_10_gram40_right.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a692547254815474924051502185a681a6426521658654725461547492)) = box36647_10_gram42_run0 := by decide +kernel

private def box36647_10_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram42_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a6925472548154749240515021))).map Grid.toRows)
private def box36647_10_gram42_run8 : Option (Grid 11) := box36647_10_gram42_run8Rows.map Grid.ofRows
private theorem box36647_10_gram42_run8_eq : (box36647_10_gram42_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a6925472548154749240515021)) = box36647_10_gram42_run8 := by decide +kernel

private def box36647_10_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram42_run8.bind (run row36647Orientation.signs 5 0x72107154708374928742))).map Grid.toRows)
private def box36647_10_gram42_run16 : Option (Grid 11) := box36647_10_gram42_run16Rows.map Grid.ofRows
private theorem box36647_10_gram42_run16_eq : (box36647_10_gram42_run8.bind (run row36647Orientation.signs 5 0x72107154708374928742)) = box36647_10_gram42_run16 := by decide +kernel

private theorem box36647_10_gram42_run : box36647_10_gram40_right.bind (run row36647Orientation.signs 21 0x72107154708374928742804182a692547254815474924051502185a681a6426521658654725461547492) = box36647_10_gram42_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72107154708374928742804182a692547254815474924051502185a681a6426521658654725461547492 box36647_10_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72107154708374928742804182a6925472548154749240515021 box36647_10_gram42_run8_eq (box36647_10_gram42_run16_eq))

def box36647_10_gram42 : Tree 11 := .close 21 0x72107154708374928742804182a692547254815474924051502185a681a6426521658654725461547492
private theorem box36647_10_gram42_checked : box36647_10_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram42_run (by decide +kernel)

def box36647_10_gram40 : Tree 11 := .split 7 0x8564925485a6749586a486949564 5 6 (61167687849076) box36647_10_gram41 box36647_10_gram42
private theorem box36647_10_gram40_checked : box36647_10_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram40_run box36647_10_gram40_left_eq box36647_10_gram40_right_eq box36647_10_gram41_checked box36647_10_gram42_checked

private def box36647_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram39_right.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a9649254725421547495a465426595646154))).map Grid.toRows)
private def box36647_10_gram43_run0 : Option (Grid 11) := box36647_10_gram43_run0Rows.map Grid.ofRows
private theorem box36647_10_gram43_run0_eq : (box36647_10_gram39_right.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a9649254725421547495a465426595646154)) = box36647_10_gram43_run0 := by decide +kernel

private def box36647_10_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run0.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a964))).map Grid.toRows)
private def box36647_10_gram43_run8 : Option (Grid 11) := box36647_10_gram43_run8Rows.map Grid.ofRows
private theorem box36647_10_gram43_run8_eq : (box36647_10_gram43_run0.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a964)) = box36647_10_gram43_run8 := by decide +kernel

private def box36647_10_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run8.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a384725471548273749243728742))).map Grid.toRows)
private def box36647_10_gram43_run16 : Option (Grid 11) := box36647_10_gram43_run16Rows.map Grid.ofRows
private theorem box36647_10_gram43_run16_eq : (box36647_10_gram43_run8.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a384725471548273749243728742)) = box36647_10_gram43_run16 := by decide +kernel

private def box36647_10_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run16.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a38432847254708382737492437287427021))).map Grid.toRows)
private def box36647_10_gram43_run24 : Option (Grid 11) := box36647_10_gram43_run24Rows.map Grid.ofRows
private theorem box36647_10_gram43_run24_eq : (box36647_10_gram43_run16.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a38432847254708382737492437287427021)) = box36647_10_gram43_run24 := by decide +kernel

private def box36647_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run24.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a384))).map Grid.toRows)
private def box36647_10_gram43_run32 : Option (Grid 11) := box36647_10_gram43_run32Rows.map Grid.ofRows
private theorem box36647_10_gram43_run32_eq : (box36647_10_gram43_run24.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a384)) = box36647_10_gram43_run32 := by decide +kernel

private def box36647_10_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run32.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a532848273))).map Grid.toRows)
private def box36647_10_gram43_run40 : Option (Grid 11) := box36647_10_gram43_run40Rows.map Grid.ofRows
private theorem box36647_10_gram43_run40_eq : (box36647_10_gram43_run32.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a532848273)) = box36647_10_gram43_run40 := by decide +kernel

private def box36647_10_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run40.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a53284318472544372))).map Grid.toRows)
private def box36647_10_gram43_run48 : Option (Grid 11) := box36647_10_gram43_run48Rows.map Grid.ofRows
private theorem box36647_10_gram43_run48_eq : (box36647_10_gram43_run40.bind (run row36647Orientation.signs 8 0x321032843184438243723120321081a686a582a53284318472544372)) = box36647_10_gram43_run48 := by decide +kernel

private def box36647_10_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram43_run48.bind (run row36647Orientation.signs 6 0x321032843184438243723120))).map Grid.toRows)
private def box36647_10_gram43_run56 : Option (Grid 11) := box36647_10_gram43_run56Rows.map Grid.ofRows
private theorem box36647_10_gram43_run56_eq : (box36647_10_gram43_run48.bind (run row36647Orientation.signs 6 0x321032843184438243723120)) = box36647_10_gram43_run56 := by decide +kernel

private theorem box36647_10_gram43_run : box36647_10_gram39_right.bind (run row36647Orientation.signs 62 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a9649254725421547495a465426595646154) = box36647_10_gram43_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a9649254725421547495a465426595646154 box36647_10_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a964 box36647_10_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a384725471548273749243728742 box36647_10_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a38432847254708382737492437287427021 box36647_10_gram43_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a384 box36647_10_gram43_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a532848273 box36647_10_gram43_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x321032843184438243723120321081a686a582a53284318472544372 box36647_10_gram43_run48_eq (box36647_10_gram43_run56_eq)))))))

def box36647_10_gram43 : Tree 11 := .close 62 0x321032843184438243723120321081a686a582a5328431847254437285423120321085a681a686a53284827374924372874285423270312043a8a3843284725470838273749243728742702143a8a38472547154827374924372874282a998647254749285a682a686a4a9649254725421547495a465426595646154
private theorem box36647_10_gram43_checked : box36647_10_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram43_run (by decide +kernel)

def box36647_10_gram39 : Tree 11 := .split 8 0x32103120321031204265216561544251 4 6 (-186420925855644) box36647_10_gram40 box36647_10_gram43
private theorem box36647_10_gram39_checked : box36647_10_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram39_run box36647_10_gram39_left_eq box36647_10_gram39_right_eq box36647_10_gram40_checked box36647_10_gram43_checked

def box36647_10_gram35 : Tree 11 := .split 5 0x43a8a465a45242658694 4 5 (36117040247763) box36647_10_gram36 box36647_10_gram39
private theorem box36647_10_gram35_checked : box36647_10_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram35_run box36647_10_gram35_left_eq box36647_10_gram35_right_eq box36647_10_gram36_checked box36647_10_gram39_checked

private def box36647_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram34_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021656154))).map Grid.toRows)
private def box36647_10_gram44_run0 : Option (Grid 11) := box36647_10_gram44_run0Rows.map Grid.ofRows
private theorem box36647_10_gram44_run0_eq : (box36647_10_gram34_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021656154)) = box36647_10_gram44_run0 := by decide +kernel

private theorem box36647_10_gram44_run : box36647_10_gram34_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021656154) = box36647_10_gram44_run0 :=
  box36647_10_gram44_run0_eq

private def box36647_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram44_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram44_left : Option (Grid 11) := box36647_10_gram44_leftRows.map Grid.ofRows
private theorem box36647_10_gram44_left_eq : splitChild? row36647Orientation.signs box36647_10_gram44_run0 0 0 4 5 (36117040247763) false = box36647_10_gram44_left := by decide +kernel

private def box36647_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram44_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram44_right : Option (Grid 11) := box36647_10_gram44_rightRows.map Grid.ofRows
private theorem box36647_10_gram44_right_eq : splitChild? row36647Orientation.signs box36647_10_gram44_run0 0 0 4 5 (36117040247763) true = box36647_10_gram44_right := by decide +kernel

private def box36647_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram44_left.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a686a492542154a46542659564a4524251))).map Grid.toRows)
private def box36647_10_gram45_run0 : Option (Grid 11) := box36647_10_gram45_run0Rows.map Grid.ofRows
private theorem box36647_10_gram45_run0_eq : (box36647_10_gram44_left.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a686a492542154a46542659564a4524251)) = box36647_10_gram45_run0 := by decide +kernel

private def box36647_10_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram45_run0.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a6))).map Grid.toRows)
private def box36647_10_gram45_run8 : Option (Grid 11) := box36647_10_gram45_run8Rows.map Grid.ofRows
private theorem box36647_10_gram45_run8_eq : (box36647_10_gram45_run0.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a6)) = box36647_10_gram45_run8 := by decide +kernel

private def box36647_10_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram45_run8.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254827374927254749287427254))).map Grid.toRows)
private def box36647_10_gram45_run16 : Option (Grid 11) := box36647_10_gram45_run16Rows.map Grid.ofRows
private theorem box36647_10_gram45_run16_eq : (box36647_10_gram45_run8.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254827374927254749287427254)) = box36647_10_gram45_run16 := by decide +kernel

private def box36647_10_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram45_run16.bind (run row36647Orientation.signs 7 0x7254827374928742725482737492))).map Grid.toRows)
private def box36647_10_gram45_run24 : Option (Grid 11) := box36647_10_gram45_run24Rows.map Grid.ofRows
private theorem box36647_10_gram45_run24_eq : (box36647_10_gram45_run16.bind (run row36647Orientation.signs 7 0x7254827374928742725482737492)) = box36647_10_gram45_run24 := by decide +kernel

private theorem box36647_10_gram45_run : box36647_10_gram44_left.bind (run row36647Orientation.signs 31 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a686a492542154a46542659564a4524251) = box36647_10_gram45_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a686a492542154a46542659564a4524251 box36647_10_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a6 box36647_10_gram45_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x725482737492874272548273749287427254827374927254749287427254 box36647_10_gram45_run16_eq (box36647_10_gram45_run24_eq)))

private def box36647_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram45_run24 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram45_left : Option (Grid 11) := box36647_10_gram45_leftRows.map Grid.ofRows
private theorem box36647_10_gram45_left_eq : splitChild? row36647Orientation.signs box36647_10_gram45_run24 0 0 4 6 (-161370278254331) false = box36647_10_gram45_left := by decide +kernel

private def box36647_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram45_run24 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram45_right : Option (Grid 11) := box36647_10_gram45_rightRows.map Grid.ofRows
private theorem box36647_10_gram45_right_eq : splitChild? row36647Orientation.signs box36647_10_gram45_run24 0 0 4 6 (-161370278254331) true = box36647_10_gram45_right := by decide +kernel

private def box36647_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram45_left.bind (run row36647Orientation.signs 8 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a46586a48694a96498649564827374928742))).map Grid.toRows)
private def box36647_10_gram46_run0 : Option (Grid 11) := box36647_10_gram46_run0Rows.map Grid.ofRows
private theorem box36647_10_gram46_run0_eq : (box36647_10_gram45_left.bind (run row36647Orientation.signs 8 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a46586a48694a96498649564827374928742)) = box36647_10_gram46_run0 := by decide +kernel

private def box36647_10_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram46_run0.bind (run row36647Orientation.signs 8 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a465))).map Grid.toRows)
private def box36647_10_gram46_run8 : Option (Grid 11) := box36647_10_gram46_run8Rows.map Grid.ofRows
private theorem box36647_10_gram46_run8_eq : (box36647_10_gram46_run0.bind (run row36647Orientation.signs 8 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a465)) = box36647_10_gram46_run8 := by decide +kernel

private def box36647_10_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram46_run8.bind (run row36647Orientation.signs 8 0x95747492745171207254715470837492809298428742904182a9))).map Grid.toRows)
private def box36647_10_gram46_run16 : Option (Grid 11) := box36647_10_gram46_run16Rows.map Grid.ofRows
private theorem box36647_10_gram46_run16_eq : (box36647_10_gram46_run8.bind (run row36647Orientation.signs 8 0x95747492745171207254715470837492809298428742904182a9)) = box36647_10_gram46_run16 := by decide +kernel

private def box36647_10_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram46_run16.bind (run row36647Orientation.signs 5 0x95747492745171207254))).map Grid.toRows)
private def box36647_10_gram46_run24 : Option (Grid 11) := box36647_10_gram46_run24Rows.map Grid.ofRows
private theorem box36647_10_gram46_run24_eq : (box36647_10_gram46_run16.bind (run row36647Orientation.signs 5 0x95747492745171207254)) = box36647_10_gram46_run24 := by decide +kernel

private theorem box36647_10_gram46_run : box36647_10_gram45_left.bind (run row36647Orientation.signs 29 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a46586a48694a96498649564827374928742) = box36647_10_gram46_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a46586a48694a96498649564827374928742 box36647_10_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a465 box36647_10_gram46_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x95747492745171207254715470837492809298428742904182a9 box36647_10_gram46_run16_eq (box36647_10_gram46_run24_eq)))

def box36647_10_gram46 : Tree 11 := .close 29 0x95747492745171207254715470837492809298428742904182a9a9649864925491548273874282a9a46586a48694a96498649564827374928742
private theorem box36647_10_gram46_checked : box36647_10_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram46_run (by decide +kernel)

private def box36647_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram45_right.bind (run row36647Orientation.signs 8 0x7210715470837492809298428742904182a9a964986492649164))).map Grid.toRows)
private def box36647_10_gram47_run0 : Option (Grid 11) := box36647_10_gram47_run0Rows.map Grid.ofRows
private theorem box36647_10_gram47_run0_eq : (box36647_10_gram45_right.bind (run row36647Orientation.signs 8 0x7210715470837492809298428742904182a9a964986492649164)) = box36647_10_gram47_run0 := by decide +kernel

private def box36647_10_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram47_run0.bind (run row36647Orientation.signs 5 0x72107154708374928092))).map Grid.toRows)
private def box36647_10_gram47_run8 : Option (Grid 11) := box36647_10_gram47_run8Rows.map Grid.ofRows
private theorem box36647_10_gram47_run8_eq : (box36647_10_gram47_run0.bind (run row36647Orientation.signs 5 0x72107154708374928092)) = box36647_10_gram47_run8 := by decide +kernel

private theorem box36647_10_gram47_run : box36647_10_gram45_right.bind (run row36647Orientation.signs 13 0x7210715470837492809298428742904182a9a964986492649164) = box36647_10_gram47_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x7210715470837492809298428742904182a9a964986492649164 box36647_10_gram47_run0_eq (box36647_10_gram47_run8_eq)

def box36647_10_gram47 : Tree 11 := .close 13 0x7210715470837492809298428742904182a9a964986492649164
private theorem box36647_10_gram47_checked : box36647_10_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram47_run (by decide +kernel)

def box36647_10_gram45 : Tree 11 := .split 31 0x725482737492874272548273749287427254827374927254749287427254749272547492725474924051502182a686a492542154a46542659564a4524251 4 6 (-161370278254331) box36647_10_gram46 box36647_10_gram47
private theorem box36647_10_gram45_checked : box36647_10_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram45_run box36647_10_gram45_left_eq box36647_10_gram45_right_eq box36647_10_gram46_checked box36647_10_gram47_checked

private def box36647_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram44_right.bind (run row36647Orientation.signs 8 0x72547492725474924051502186a492542154a452426595644251))).map Grid.toRows)
private def box36647_10_gram48_run0 : Option (Grid 11) := box36647_10_gram48_run0Rows.map Grid.ofRows
private theorem box36647_10_gram48_run0_eq : (box36647_10_gram44_right.bind (run row36647Orientation.signs 8 0x72547492725474924051502186a492542154a452426595644251)) = box36647_10_gram48_run0 := by decide +kernel

private def box36647_10_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram48_run0.bind (run row36647Orientation.signs 5 0x72547492725474924051))).map Grid.toRows)
private def box36647_10_gram48_run8 : Option (Grid 11) := box36647_10_gram48_run8Rows.map Grid.ofRows
private theorem box36647_10_gram48_run8_eq : (box36647_10_gram48_run0.bind (run row36647Orientation.signs 5 0x72547492725474924051)) = box36647_10_gram48_run8 := by decide +kernel

private theorem box36647_10_gram48_run : box36647_10_gram44_right.bind (run row36647Orientation.signs 13 0x72547492725474924051502186a492542154a452426595644251) = box36647_10_gram48_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x72547492725474924051502186a492542154a452426595644251 box36647_10_gram48_run0_eq (box36647_10_gram48_run8_eq)

private def box36647_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram48_run8 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram48_left : Option (Grid 11) := box36647_10_gram48_leftRows.map Grid.ofRows
private theorem box36647_10_gram48_left_eq : splitChild? row36647Orientation.signs box36647_10_gram48_run8 0 0 4 6 (-161370278254331) false = box36647_10_gram48_left := by decide +kernel

private def box36647_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram48_run8 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram48_right : Option (Grid 11) := box36647_10_gram48_rightRows.map Grid.ofRows
private theorem box36647_10_gram48_right_eq : splitChild? row36647Orientation.signs box36647_10_gram48_run8 0 0 4 6 (-161370278254331) true = box36647_10_gram48_right := by decide +kernel

private def box36647_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram48_left.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a982a6a9649864926491647492))).map Grid.toRows)
private def box36647_10_gram49_run0 : Option (Grid 11) := box36647_10_gram49_run0Rows.map Grid.ofRows
private theorem box36647_10_gram49_run0_eq : (box36647_10_gram48_left.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a982a6a9649864926491647492)) = box36647_10_gram49_run0 := by decide +kernel

private def box36647_10_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram49_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742))).map Grid.toRows)
private def box36647_10_gram49_run8 : Option (Grid 11) := box36647_10_gram49_run8Rows.map Grid.ofRows
private theorem box36647_10_gram49_run8_eq : (box36647_10_gram49_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742)) = box36647_10_gram49_run8 := by decide +kernel

private theorem box36647_10_gram49_run : box36647_10_gram48_left.bind (run row36647Orientation.signs 16 0x72107254715470837492809298428742904182a982a6a9649864926491647492) = box36647_10_gram49_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x72107254715470837492809298428742904182a982a6a9649864926491647492 box36647_10_gram49_run0_eq (box36647_10_gram49_run8_eq)

def box36647_10_gram49 : Tree 11 := .close 16 0x72107254715470837492809298428742904182a982a6a9649864926491647492
private theorem box36647_10_gram49_checked : box36647_10_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram49_run (by decide +kernel)

private def box36647_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram48_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a52165a964986485649264916461546542))).map Grid.toRows)
private def box36647_10_gram50_run0 : Option (Grid 11) := box36647_10_gram50_run0Rows.map Grid.ofRows
private theorem box36647_10_gram50_run0_eq : (box36647_10_gram48_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a52165a964986485649264916461546542)) = box36647_10_gram50_run0 := by decide +kernel

private def box36647_10_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram50_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a5))).map Grid.toRows)
private def box36647_10_gram50_run8 : Option (Grid 11) := box36647_10_gram50_run8Rows.map Grid.ofRows
private theorem box36647_10_gram50_run8_eq : (box36647_10_gram50_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a5)) = box36647_10_gram50_run8 := by decide +kernel

private def box36647_10_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram50_run8.bind (run row36647Orientation.signs 3 0x705470838792))).map Grid.toRows)
private def box36647_10_gram50_run16 : Option (Grid 11) := box36647_10_gram50_run16Rows.map Grid.ofRows
private theorem box36647_10_gram50_run16_eq : (box36647_10_gram50_run8.bind (run row36647Orientation.signs 3 0x705470838792)) = box36647_10_gram50_run16 := by decide +kernel

private theorem box36647_10_gram50_run : box36647_10_gram48_right.bind (run row36647Orientation.signs 19 0x70547083879274928092984240519041502182a982a52165a964986485649264916461546542) = box36647_10_gram50_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x70547083879274928092984240519041502182a982a52165a964986485649264916461546542 box36647_10_gram50_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083879274928092984240519041502182a982a5 box36647_10_gram50_run8_eq (box36647_10_gram50_run16_eq))

def box36647_10_gram50 : Tree 11 := .close 19 0x70547083879274928092984240519041502182a982a52165a964986485649264916461546542
private theorem box36647_10_gram50_checked : box36647_10_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram50_run (by decide +kernel)

def box36647_10_gram48 : Tree 11 := .split 13 0x72547492725474924051502186a492542154a452426595644251 4 6 (-161370278254331) box36647_10_gram49 box36647_10_gram50
private theorem box36647_10_gram48_checked : box36647_10_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram48_run box36647_10_gram48_left_eq box36647_10_gram48_right_eq box36647_10_gram49_checked box36647_10_gram50_checked

def box36647_10_gram44 : Tree 11 := .split 8 0x32103120321031203210312021656154 4 5 (36117040247763) box36647_10_gram45 box36647_10_gram48
private theorem box36647_10_gram44_checked : box36647_10_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram44_run box36647_10_gram44_left_eq box36647_10_gram44_right_eq box36647_10_gram45_checked box36647_10_gram48_checked

def box36647_10_gram34 : Tree 11 := .split 5 0x42512165619491549564 4 6 (-173895602054987) box36647_10_gram35 box36647_10_gram44
private theorem box36647_10_gram34_checked : box36647_10_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram34_run box36647_10_gram34_left_eq box36647_10_gram34_right_eq box36647_10_gram35_checked box36647_10_gram44_checked

def box36647_10_gram20 : Tree 11 := .split 10 0x2165615221a661949154615221a6a26595646152 4 5 (23591716447107) box36647_10_gram21 box36647_10_gram34
theorem box36647_10_gram20_checked : box36647_10_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram20_run box36647_10_gram20_left_eq box36647_10_gram20_right_eq box36647_10_gram21_checked box36647_10_gram34_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
