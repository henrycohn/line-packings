module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram15_left.bind (run row36647Orientation.signs 2 0x91549541))).map Grid.toRows)
private def box36647_8_gram16_run0 : Option (Grid 11) := box36647_8_gram16_run0Rows.map Grid.ofRows
private theorem box36647_8_gram16_run0_eq : (box36647_8_gram15_left.bind (run row36647Orientation.signs 2 0x91549541)) = box36647_8_gram16_run0 := by decide +kernel

private theorem box36647_8_gram16_run : box36647_8_gram15_left.bind (run row36647Orientation.signs 2 0x91549541) = box36647_8_gram16_run0 :=
  box36647_8_gram16_run0_eq

private def box36647_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram16_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram16_left : Option (Grid 11) := box36647_8_gram16_leftRows.map Grid.ofRows
private theorem box36647_8_gram16_left_eq : splitChild? row36647Orientation.signs box36647_8_gram16_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram16_left := by decide +kernel

private def box36647_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram16_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram16_right : Option (Grid 11) := box36647_8_gram16_rightRows.map Grid.ofRows
private theorem box36647_8_gram16_right_eq : splitChild? row36647Orientation.signs box36647_8_gram16_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram16_right := by decide +kernel

private def box36647_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram16_left.bind (run row36647Orientation.signs 8 0xa45242a68564a45242a621a6a496426586946194))).map Grid.toRows)
private def box36647_8_gram17_run0 : Option (Grid 11) := box36647_8_gram17_run0Rows.map Grid.ofRows
private theorem box36647_8_gram17_run0_eq : (box36647_8_gram16_left.bind (run row36647Orientation.signs 8 0xa45242a68564a45242a621a6a496426586946194)) = box36647_8_gram17_run0 := by decide +kernel

private def box36647_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram17_run0.bind (run row36647Orientation.signs 2 0xa45242a6))).map Grid.toRows)
private def box36647_8_gram17_run8 : Option (Grid 11) := box36647_8_gram17_run8Rows.map Grid.ofRows
private theorem box36647_8_gram17_run8_eq : (box36647_8_gram17_run0.bind (run row36647Orientation.signs 2 0xa45242a6)) = box36647_8_gram17_run8 := by decide +kernel

private theorem box36647_8_gram17_run : box36647_8_gram16_left.bind (run row36647Orientation.signs 10 0xa45242a68564a45242a621a6a496426586946194) = box36647_8_gram17_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa45242a68564a45242a621a6a496426586946194 box36647_8_gram17_run0_eq (box36647_8_gram17_run8_eq)

private def box36647_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram17_run8 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram17_left : Option (Grid 11) := box36647_8_gram17_leftRows.map Grid.ofRows
private theorem box36647_8_gram17_left_eq : splitChild? row36647Orientation.signs box36647_8_gram17_run8 0 0 5 6 (71858036567557) false = box36647_8_gram17_left := by decide +kernel

private def box36647_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram17_run8 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram17_right : Option (Grid 11) := box36647_8_gram17_rightRows.map Grid.ofRows
private theorem box36647_8_gram17_right_eq : splitChild? row36647Orientation.signs box36647_8_gram17_run8 0 0 5 6 (71858036567557) true = box36647_8_gram17_right := by decide +kernel

private def box36647_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram17_left.bind (run row36647Orientation.signs 8 0x321085a692a6a984a96486545021312085a686a57495a465a2654265216595648564))).map Grid.toRows)
private def box36647_8_gram18_run0 : Option (Grid 11) := box36647_8_gram18_run0Rows.map Grid.ofRows
private theorem box36647_8_gram18_run0_eq : (box36647_8_gram17_left.bind (run row36647Orientation.signs 8 0x321085a692a6a984a96486545021312085a686a57495a465a2654265216595648564)) = box36647_8_gram18_run0 := by decide +kernel

private def box36647_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram18_run0.bind (run row36647Orientation.signs 8 0x321085a692a6a984a96486545021312085a6))).map Grid.toRows)
private def box36647_8_gram18_run8 : Option (Grid 11) := box36647_8_gram18_run8Rows.map Grid.ofRows
private theorem box36647_8_gram18_run8_eq : (box36647_8_gram18_run0.bind (run row36647Orientation.signs 8 0x321085a692a6a984a96486545021312085a6)) = box36647_8_gram18_run8 := by decide +kernel

private def box36647_8_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram18_run8.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_8_gram18_run16 : Option (Grid 11) := box36647_8_gram18_run16Rows.map Grid.ofRows
private theorem box36647_8_gram18_run16_eq : (box36647_8_gram18_run8.bind (run row36647Orientation.signs 1 0x3210)) = box36647_8_gram18_run16 := by decide +kernel

private theorem box36647_8_gram18_run : box36647_8_gram17_left.bind (run row36647Orientation.signs 17 0x321085a692a6a984a96486545021312085a686a57495a465a2654265216595648564) = box36647_8_gram18_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x321085a692a6a984a96486545021312085a686a57495a465a2654265216595648564 box36647_8_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x321085a692a6a984a96486545021312085a6 box36647_8_gram18_run8_eq (box36647_8_gram18_run16_eq))

private def box36647_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram18_run16 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram18_left : Option (Grid 11) := box36647_8_gram18_leftRows.map Grid.ofRows
private theorem box36647_8_gram18_left_eq : splitChild? row36647Orientation.signs box36647_8_gram18_run16 0 0 4 5 (8743795089181) false = box36647_8_gram18_left := by decide +kernel

private def box36647_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram18_run16 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram18_right : Option (Grid 11) := box36647_8_gram18_rightRows.map Grid.ofRows
private theorem box36647_8_gram18_right_eq : splitChild? row36647Orientation.signs box36647_8_gram18_run16 0 0 4 5 (8743795089181) true = box36647_8_gram18_right := by decide +kernel

private def box36647_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram18_left.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a4658265426598649564856486549154615440519541))).map Grid.toRows)
private def box36647_8_gram19_run0 : Option (Grid 11) := box36647_8_gram19_run0Rows.map Grid.ofRows
private theorem box36647_8_gram19_run0_eq : (box36647_8_gram18_left.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a4658265426598649564856486549154615440519541)) = box36647_8_gram19_run0 := by decide +kernel

private def box36647_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram19_run0.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a46582654265))).map Grid.toRows)
private def box36647_8_gram19_run8 : Option (Grid 11) := box36647_8_gram19_run8Rows.map Grid.ofRows
private theorem box36647_8_gram19_run8_eq : (box36647_8_gram19_run0.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a46582654265)) = box36647_8_gram19_run8 := by decide +kernel

private def box36647_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram19_run8.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041))).map Grid.toRows)
private def box36647_8_gram19_run16 : Option (Grid 11) := box36647_8_gram19_run16Rows.map Grid.ofRows
private theorem box36647_8_gram19_run16_eq : (box36647_8_gram19_run8.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041)) = box36647_8_gram19_run16 := by decide +kernel

private def box36647_8_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram19_run16.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a984))).map Grid.toRows)
private def box36647_8_gram19_run24 : Option (Grid 11) := box36647_8_gram19_run24Rows.map Grid.ofRows
private theorem box36647_8_gram19_run24_eq : (box36647_8_gram19_run16.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492809270929072904185a692a682a6a984)) = box36647_8_gram19_run24 := by decide +kernel

private def box36647_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram19_run24.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492))).map Grid.toRows)
private def box36647_8_gram19_run32 : Option (Grid 11) := box36647_8_gram19_run32Rows.map Grid.ofRows
private theorem box36647_8_gram19_run32_eq : (box36647_8_gram19_run24.bind (run row36647Orientation.signs 8 0x209792868654725470838273807387927492)) = box36647_8_gram19_run32 := by decide +kernel

private def box36647_8_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram19_run32.bind (run row36647Orientation.signs 1 0x2097))).map Grid.toRows)
private def box36647_8_gram19_run40 : Option (Grid 11) := box36647_8_gram19_run40Rows.map Grid.ofRows
private theorem box36647_8_gram19_run40_eq : (box36647_8_gram19_run32.bind (run row36647Orientation.signs 1 0x2097)) = box36647_8_gram19_run40 := by decide +kernel

private theorem box36647_8_gram19_run : box36647_8_gram18_left.bind (run row36647Orientation.signs 41 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a4658265426598649564856486549154615440519541) = box36647_8_gram19_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a4658265426598649564856486549154615440519541 box36647_8_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a46582654265 box36647_8_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041 box36647_8_gram19_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x209792868654725470838273807387927492809270929072904185a692a682a6a984 box36647_8_gram19_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x209792868654725470838273807387927492 box36647_8_gram19_run32_eq (box36647_8_gram19_run40_eq)))))

def box36647_8_gram19 : Tree 11 := .close 41 0x209792868654725470838273807387927492809270929072904185a692a682a6a98498548654725491547083809287429041804185a682a681a67495a4658265426598649564856486549154615440519541
private theorem box36647_8_gram19_checked : box36647_8_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram19_run (by decide +kernel)

private def box36647_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram18_right.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a984865472549154749285a6a465426595648654725474924051))).map Grid.toRows)
private def box36647_8_gram20_run0 : Option (Grid 11) := box36647_8_gram20_run0Rows.map Grid.ofRows
private theorem box36647_8_gram20_run0_eq : (box36647_8_gram18_right.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a984865472549154749285a6a465426595648654725474924051)) = box36647_8_gram20_run0 := by decide +kernel

private def box36647_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram20_run0.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a9848654725491547492))).map Grid.toRows)
private def box36647_8_gram20_run8 : Option (Grid 11) := box36647_8_gram20_run8Rows.map Grid.ofRows
private theorem box36647_8_gram20_run8_eq : (box36647_8_gram20_run0.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a9848654725491547492)) = box36647_8_gram20_run8 := by decide +kernel

private def box36647_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram20_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a692869864865472548273874285a68273749287428654725474929041))).map Grid.toRows)
private def box36647_8_gram20_run16 : Option (Grid 11) := box36647_8_gram20_run16Rows.map Grid.ofRows
private theorem box36647_8_gram20_run16_eq : (box36647_8_gram20_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a692869864865472548273874285a68273749287428654725474929041)) = box36647_8_gram20_run16 := by decide +kernel

private def box36647_8_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram20_run16.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a6928698648654725482738742))).map Grid.toRows)
private def box36647_8_gram20_run24 : Option (Grid 11) := box36647_8_gram20_run24Rows.map Grid.ofRows
private theorem box36647_8_gram20_run24_eq : (box36647_8_gram20_run16.bind (run row36647Orientation.signs 8 0x7210715470838073749280929842874282a6928698648654725482738742)) = box36647_8_gram20_run24 := by decide +kernel

private def box36647_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram20_run24.bind (run row36647Orientation.signs 7 0x7210715470838073749280929842))).map Grid.toRows)
private def box36647_8_gram20_run32 : Option (Grid 11) := box36647_8_gram20_run32Rows.map Grid.ofRows
private theorem box36647_8_gram20_run32_eq : (box36647_8_gram20_run24.bind (run row36647Orientation.signs 7 0x7210715470838073749280929842)) = box36647_8_gram20_run32 := by decide +kernel

private theorem box36647_8_gram20_run : box36647_8_gram18_right.bind (run row36647Orientation.signs 39 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a984865472549154749285a6a465426595648654725474924051) = box36647_8_gram20_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a984865472549154749285a6a465426595648654725474924051 box36647_8_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a9848654725491547492 box36647_8_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x7210715470838073749280929842874282a692869864865472548273874285a68273749287428654725474929041 box36647_8_gram20_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x7210715470838073749280929842874282a6928698648654725482738742 box36647_8_gram20_run24_eq (box36647_8_gram20_run32_eq))))

def box36647_8_gram20 : Tree 11 := .close 39 0x7210715470838073749280929842874282a692869864865472548273874285a6827374928742865472547492904185a692a682a6a984865472549154749285a6a465426595648654725474924051
private theorem box36647_8_gram20_checked : box36647_8_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram20_run (by decide +kernel)

def box36647_8_gram18 : Tree 11 := .split 17 0x321085a692a6a984a96486545021312085a686a57495a465a2654265216595648564 4 5 (8743795089181) box36647_8_gram19 box36647_8_gram20
private theorem box36647_8_gram18_checked : box36647_8_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram18_run box36647_8_gram18_left_eq box36647_8_gram18_right_eq box36647_8_gram19_checked box36647_8_gram20_checked

private def box36647_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram17_right.bind (run row36647Orientation.signs 4 0x85a6865485a686a5))).map Grid.toRows)
private def box36647_8_gram21_run0 : Option (Grid 11) := box36647_8_gram21_run0Rows.map Grid.ofRows
private theorem box36647_8_gram21_run0_eq : (box36647_8_gram17_right.bind (run row36647Orientation.signs 4 0x85a6865485a686a5)) = box36647_8_gram21_run0 := by decide +kernel

private theorem box36647_8_gram21_run : box36647_8_gram17_right.bind (run row36647Orientation.signs 4 0x85a6865485a686a5) = box36647_8_gram21_run0 :=
  box36647_8_gram21_run0_eq

private def box36647_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram21_run0 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram21_left : Option (Grid 11) := box36647_8_gram21_leftRows.map Grid.ofRows
private theorem box36647_8_gram21_left_eq : splitChild? row36647Orientation.signs box36647_8_gram21_run0 0 0 5 6 (84480884863232) false = box36647_8_gram21_left := by decide +kernel

private def box36647_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram21_run0 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram21_right : Option (Grid 11) := box36647_8_gram21_rightRows.map Grid.ofRows
private theorem box36647_8_gram21_right_eq : splitChild? row36647Orientation.signs box36647_8_gram21_run0 0 0 5 6 (84480884863232) true = box36647_8_gram21_right := by decide +kernel

private def box36647_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram21_left.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021312085a642a69586a465a26521659864))).map Grid.toRows)
private def box36647_8_gram22_run0 : Option (Grid 11) := box36647_8_gram22_run0Rows.map Grid.ofRows
private theorem box36647_8_gram22_run0_eq : (box36647_8_gram21_left.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021312085a642a69586a465a26521659864)) = box36647_8_gram22_run0 := by decide +kernel

private def box36647_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram22_run0.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021))).map Grid.toRows)
private def box36647_8_gram22_run8 : Option (Grid 11) := box36647_8_gram22_run8Rows.map Grid.ofRows
private theorem box36647_8_gram22_run8_eq : (box36647_8_gram22_run0.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021)) = box36647_8_gram22_run8 := by decide +kernel

private def box36647_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram22_run8.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6))).map Grid.toRows)
private def box36647_8_gram22_run16 : Option (Grid 11) := box36647_8_gram22_run16Rows.map Grid.ofRows
private theorem box36647_8_gram22_run16_eq : (box36647_8_gram22_run8.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6)) = box36647_8_gram22_run16 := by decide +kernel

private def box36647_8_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram22_run16.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a6958698648654725474928092))).map Grid.toRows)
private def box36647_8_gram22_run24 : Option (Grid 11) := box36647_8_gram22_run24Rows.map Grid.ofRows
private theorem box36647_8_gram22_run24_eq : (box36647_8_gram22_run16.bind (run row36647Orientation.signs 8 0x8742873232518230312032105397329782a6958698648654725474928092)) = box36647_8_gram22_run24 := by decide +kernel

private def box36647_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram22_run24.bind (run row36647Orientation.signs 7 0x8742873232518230312032105397))).map Grid.toRows)
private def box36647_8_gram22_run32 : Option (Grid 11) := box36647_8_gram22_run32Rows.map Grid.ofRows
private theorem box36647_8_gram22_run32_eq : (box36647_8_gram22_run24.bind (run row36647Orientation.signs 7 0x8742873232518230312032105397)) = box36647_8_gram22_run32 := by decide +kernel

private theorem box36647_8_gram22_run : box36647_8_gram21_left.bind (run row36647Orientation.signs 39 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021312085a642a69586a465a26521659864) = box36647_8_gram22_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021312085a642a69586a465a26521659864 box36647_8_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021 box36647_8_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6 box36647_8_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x8742873232518230312032105397329782a6958698648654725474928092 box36647_8_gram22_run24_eq (box36647_8_gram22_run32_eq))))

def box36647_8_gram22 : Tree 11 := .close 39 0x8742873232518230312032105397329782a69586986486547254749280929382904180413120321085a692a682a6a9868165a98498648654915440515021312085a642a69586a465a26521659864
private theorem box36647_8_gram22_checked : box36647_8_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram22_run (by decide +kernel)

private def box36647_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram21_right.bind (run row36647Orientation.signs 8 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021312085a642a6a465a265426521658654))).map Grid.toRows)
private def box36647_8_gram23_run0 : Option (Grid 11) := box36647_8_gram23_run0Rows.map Grid.ofRows
private theorem box36647_8_gram23_run0_eq : (box36647_8_gram21_right.bind (run row36647Orientation.signs 8 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021312085a642a6a465a265426521658654)) = box36647_8_gram23_run0 := by decide +kernel

private def box36647_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram23_run0.bind (run row36647Orientation.signs 8 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021))).map Grid.toRows)
private def box36647_8_gram23_run8 : Option (Grid 11) := box36647_8_gram23_run8Rows.map Grid.ofRows
private theorem box36647_8_gram23_run8_eq : (box36647_8_gram23_run0.bind (run row36647Orientation.signs 8 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021)) = box36647_8_gram23_run8 := by decide +kernel

private def box36647_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram23_run8.bind (run row36647Orientation.signs 8 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a6))).map Grid.toRows)
private def box36647_8_gram23_run16 : Option (Grid 11) := box36647_8_gram23_run16Rows.map Grid.ofRows
private theorem box36647_8_gram23_run16_eq : (box36647_8_gram23_run8.bind (run row36647Orientation.signs 8 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a6)) = box36647_8_gram23_run16 := by decide +kernel

private def box36647_8_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram23_run16.bind (run row36647Orientation.signs 8 0x827387437492438243728742438182303120321032978165819486547254))).map Grid.toRows)
private def box36647_8_gram23_run24 : Option (Grid 11) := box36647_8_gram23_run24Rows.map Grid.ofRows
private theorem box36647_8_gram23_run24_eq : (box36647_8_gram23_run16.bind (run row36647Orientation.signs 8 0x827387437492438243728742438182303120321032978165819486547254)) = box36647_8_gram23_run24 := by decide +kernel

private def box36647_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram23_run24.bind (run row36647Orientation.signs 7 0x8273874374924382437287424381))).map Grid.toRows)
private def box36647_8_gram23_run32 : Option (Grid 11) := box36647_8_gram23_run32Rows.map Grid.ofRows
private theorem box36647_8_gram23_run32_eq : (box36647_8_gram23_run24.bind (run row36647Orientation.signs 7 0x8273874374924382437287424381)) = box36647_8_gram23_run32 := by decide +kernel

private theorem box36647_8_gram23_run : box36647_8_gram21_right.bind (run row36647Orientation.signs 39 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021312085a642a6a465a265426521658654) = box36647_8_gram23_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021312085a642a6a465a265426521658654 box36647_8_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021 box36647_8_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a6 box36647_8_gram23_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x827387437492438243728742438182303120321032978165819486547254 box36647_8_gram23_run24_eq (box36647_8_gram23_run32_eq))))

def box36647_8_gram23 : Tree 11 := .close 39 0x82738743749243824372874243818230312032103297816581948654725491547492938280413120321085a692a682a695868165a9849864865440515021312085a642a6a465a265426521658654
private theorem box36647_8_gram23_checked : box36647_8_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram23_run (by decide +kernel)

def box36647_8_gram21 : Tree 11 := .split 4 0x85a6865485a686a5 5 6 (84480884863232) box36647_8_gram22 box36647_8_gram23
private theorem box36647_8_gram21_checked : box36647_8_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram21_run box36647_8_gram21_left_eq box36647_8_gram21_right_eq box36647_8_gram22_checked box36647_8_gram23_checked

def box36647_8_gram17 : Tree 11 := .split 10 0xa45242a68564a45242a621a6a496426586946194 5 6 (71858036567557) box36647_8_gram18 box36647_8_gram21
private theorem box36647_8_gram17_checked : box36647_8_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram17_run box36647_8_gram17_left_eq box36647_8_gram17_right_eq box36647_8_gram18_checked box36647_8_gram21_checked

private def box36647_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram16_right.bind (run row36647Orientation.signs 7 0x43a8a465a45242a621a642656194))).map Grid.toRows)
private def box36647_8_gram24_run0 : Option (Grid 11) := box36647_8_gram24_run0Rows.map Grid.ofRows
private theorem box36647_8_gram24_run0_eq : (box36647_8_gram16_right.bind (run row36647Orientation.signs 7 0x43a8a465a45242a621a642656194)) = box36647_8_gram24_run0 := by decide +kernel

private theorem box36647_8_gram24_run : box36647_8_gram16_right.bind (run row36647Orientation.signs 7 0x43a8a465a45242a621a642656194) = box36647_8_gram24_run0 :=
  box36647_8_gram24_run0_eq

private def box36647_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram24_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram24_left : Option (Grid 11) := box36647_8_gram24_leftRows.map Grid.ofRows
private theorem box36647_8_gram24_left_eq : splitChild? row36647Orientation.signs box36647_8_gram24_run0 0 0 5 6 (71858036567557) false = box36647_8_gram24_left := by decide +kernel

private def box36647_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram24_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram24_right : Option (Grid 11) := box36647_8_gram24_rightRows.map Grid.ofRows
private theorem box36647_8_gram24_right_eq : splitChild? row36647Orientation.signs box36647_8_gram24_run0 0 0 5 6 (71858036567557) true = box36647_8_gram24_right := by decide +kernel

private def box36647_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram24_left.bind (run row36647Orientation.signs 8 0x7496765474967654321074967654312032107496765431207496765474967692765492547495a465a2654265216595646152))).map Grid.toRows)
private def box36647_8_gram25_run0 : Option (Grid 11) := box36647_8_gram25_run0Rows.map Grid.ofRows
private theorem box36647_8_gram25_run0_eq : (box36647_8_gram24_left.bind (run row36647Orientation.signs 8 0x7496765474967654321074967654312032107496765431207496765474967692765492547495a465a2654265216595646152)) = box36647_8_gram25_run0 := by decide +kernel

private def box36647_8_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram25_run0.bind (run row36647Orientation.signs 8 0x74967654749676543210749676543120321074967654312074967654749676927654))).map Grid.toRows)
private def box36647_8_gram25_run8 : Option (Grid 11) := box36647_8_gram25_run8Rows.map Grid.ofRows
private theorem box36647_8_gram25_run8_eq : (box36647_8_gram25_run0.bind (run row36647Orientation.signs 8 0x74967654749676543210749676543120321074967654312074967654749676927654)) = box36647_8_gram25_run8 := by decide +kernel

private def box36647_8_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram25_run8.bind (run row36647Orientation.signs 8 0x749676547496765432107496765431203210))).map Grid.toRows)
private def box36647_8_gram25_run16 : Option (Grid 11) := box36647_8_gram25_run16Rows.map Grid.ofRows
private theorem box36647_8_gram25_run16_eq : (box36647_8_gram25_run8.bind (run row36647Orientation.signs 8 0x749676547496765432107496765431203210)) = box36647_8_gram25_run16 := by decide +kernel

private def box36647_8_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram25_run16.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_8_gram25_run24 : Option (Grid 11) := box36647_8_gram25_run24Rows.map Grid.ofRows
private theorem box36647_8_gram25_run24_eq : (box36647_8_gram25_run16.bind (run row36647Orientation.signs 1 0x7496)) = box36647_8_gram25_run24 := by decide +kernel

private theorem box36647_8_gram25_run : box36647_8_gram24_left.bind (run row36647Orientation.signs 25 0x7496765474967654321074967654312032107496765431207496765474967692765492547495a465a2654265216595646152) = box36647_8_gram25_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x7496765474967654321074967654312032107496765431207496765474967692765492547495a465a2654265216595646152 box36647_8_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x74967654749676543210749676543120321074967654312074967654749676927654 box36647_8_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x749676547496765432107496765431203210 box36647_8_gram25_run16_eq (box36647_8_gram25_run24_eq)))

private def box36647_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram25_run24 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram25_left : Option (Grid 11) := box36647_8_gram25_leftRows.map Grid.ofRows
private theorem box36647_8_gram25_left_eq : splitChild? row36647Orientation.signs box36647_8_gram25_run24 0 0 4 6 (-160217974637285) false = box36647_8_gram25_left := by decide +kernel

private def box36647_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram25_run24 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram25_right : Option (Grid 11) := box36647_8_gram25_rightRows.map Grid.ofRows
private theorem box36647_8_gram25_right_eq : splitChild? row36647Orientation.signs box36647_8_gram25_run24 0 0 4 6 (-160217974637285) true = box36647_8_gram25_right := by decide +kernel

private def box36647_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram25_left.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265216586a4869476946194956491647654))).map Grid.toRows)
private def box36647_8_gram26_run0 : Option (Grid 11) := box36647_8_gram26_run0Rows.map Grid.ofRows
private theorem box36647_8_gram26_run0_eq : (box36647_8_gram25_left.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265216586a4869476946194956491647654)) = box36647_8_gram26_run0 := by decide +kernel

private def box36647_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram26_run0.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265))).map Grid.toRows)
private def box36647_8_gram26_run8 : Option (Grid 11) := box36647_8_gram26_run8Rows.map Grid.ofRows
private theorem box36647_8_gram26_run8_eq : (box36647_8_gram26_run0.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265)) = box36647_8_gram26_run8 := by decide +kernel

private def box36647_8_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram26_run8.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654))).map Grid.toRows)
private def box36647_8_gram26_run16 : Option (Grid 11) := box36647_8_gram26_run16Rows.map Grid.ofRows
private theorem box36647_8_gram26_run16_eq : (box36647_8_gram26_run8.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654)) = box36647_8_gram26_run16 := by decide +kernel

private def box36647_8_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram26_run16.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a67496))).map Grid.toRows)
private def box36647_8_gram26_run24 : Option (Grid 11) := box36647_8_gram26_run24Rows.map Grid.ofRows
private theorem box36647_8_gram26_run24_eq : (box36647_8_gram26_run16.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a67496)) = box36647_8_gram26_run24 := by decide +kernel

private def box36647_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram26_run24.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a9749698647654725470838273))).map Grid.toRows)
private def box36647_8_gram26_run32 : Option (Grid 11) := box36647_8_gram26_run32Rows.map Grid.ofRows
private theorem box36647_8_gram26_run32_eq : (box36647_8_gram26_run24.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a9749698647654725470838273)) = box36647_8_gram26_run32 := by decide +kernel

private def box36647_8_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram26_run32.bind (run row36647Orientation.signs 6 0x521050977083807380929072))).map Grid.toRows)
private def box36647_8_gram26_run40 : Option (Grid 11) := box36647_8_gram26_run40Rows.map Grid.ofRows
private theorem box36647_8_gram26_run40_eq : (box36647_8_gram26_run32.bind (run row36647Orientation.signs 6 0x521050977083807380929072)) = box36647_8_gram26_run40 := by decide +kernel

private theorem box36647_8_gram26_run : box36647_8_gram25_left.bind (run row36647Orientation.signs 46 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265216586a4869476946194956491647654) = box36647_8_gram26_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265216586a4869476946194956491647654 box36647_8_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265 box36647_8_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654 box36647_8_gram26_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a67496 box36647_8_gram26_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x521050977083807380929072874282a9749698647654725470838273 box36647_8_gram26_run32_eq (box36647_8_gram26_run40_eq)))))

def box36647_8_gram26 : Tree 11 := .close 46 0x521050977083807380929072874282a97496986476547254708382737692749280928742904182a992a6749682a586a47694a984a964986485647654725491544051502185a67496a4654265216586a4869476946194956491647654
private theorem box36647_8_gram26_checked : box36647_8_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram26_run (by decide +kernel)

private def box36647_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram25_right.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654))).map Grid.toRows)
private def box36647_8_gram27_run0 : Option (Grid 11) := box36647_8_gram27_run0Rows.map Grid.ofRows
private theorem box36647_8_gram27_run0_eq : (box36647_8_gram25_right.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654)) = box36647_8_gram27_run0 := by decide +kernel

private def box36647_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram27_run0.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a4))).map Grid.toRows)
private def box36647_8_gram27_run8 : Option (Grid 11) := box36647_8_gram27_run8Rows.map Grid.ofRows
private theorem box36647_8_gram27_run8_eq : (box36647_8_gram27_run0.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a4)) = box36647_8_gram27_run8 := by decide +kernel

private def box36647_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram27_run8.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496a9649864765492547254769286a14051))).map Grid.toRows)
private def box36647_8_gram27_run16 : Option (Grid 11) := box36647_8_gram27_run16Rows.map Grid.ofRows
private theorem box36647_8_gram27_run16_eq : (box36647_8_gram27_run8.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496a9649864765492547254769286a14051)) = box36647_8_gram27_run16 := by decide +kernel

private def box36647_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram27_run16.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496))).map Grid.toRows)
private def box36647_8_gram27_run24 : Option (Grid 11) := box36647_8_gram27_run24Rows.map Grid.ofRows
private theorem box36647_8_gram27_run24_eq : (box36647_8_gram27_run16.bind (run row36647Orientation.signs 8 0x605260515097708380928742904182a97496)) = box36647_8_gram27_run24 := by decide +kernel

private def box36647_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram27_run24.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_8_gram27_run32 : Option (Grid 11) := box36647_8_gram27_run32Rows.map Grid.ofRows
private theorem box36647_8_gram27_run32_eq : (box36647_8_gram27_run24.bind (run row36647Orientation.signs 1 0x6052)) = box36647_8_gram27_run32 := by decide +kernel

private theorem box36647_8_gram27_run : box36647_8_gram25_right.bind (run row36647Orientation.signs 33 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654) = box36647_8_gram27_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654 box36647_8_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a4 box36647_8_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x605260515097708380928742904182a97496a9649864765492547254769286a14051 box36647_8_gram27_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x605260515097708380928742904182a97496 box36647_8_gram27_run24_eq (box36647_8_gram27_run32_eq))))

def box36647_8_gram27 : Tree 11 := .close 33 0x605260515097708380928742904182a97496a9649864765492547254769286a14051502192a6749682a5a4654265216586a481946194a96498649564856491647654
private theorem box36647_8_gram27_checked : box36647_8_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram27_run (by decide +kernel)

def box36647_8_gram25 : Tree 11 := .split 25 0x7496765474967654321074967654312032107496765431207496765474967692765492547495a465a2654265216595646152 4 6 (-160217974637285) box36647_8_gram26 box36647_8_gram27
private theorem box36647_8_gram25_checked : box36647_8_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram25_run box36647_8_gram25_left_eq box36647_8_gram25_right_eq box36647_8_gram26_checked box36647_8_gram27_checked

private def box36647_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram24_right.bind (run row36647Orientation.signs 4 0x3210312021656152))).map Grid.toRows)
private def box36647_8_gram28_run0 : Option (Grid 11) := box36647_8_gram28_run0Rows.map Grid.ofRows
private theorem box36647_8_gram28_run0_eq : (box36647_8_gram24_right.bind (run row36647Orientation.signs 4 0x3210312021656152)) = box36647_8_gram28_run0 := by decide +kernel

private theorem box36647_8_gram28_run : box36647_8_gram24_right.bind (run row36647Orientation.signs 4 0x3210312021656152) = box36647_8_gram28_run0 :=
  box36647_8_gram28_run0_eq

private def box36647_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram28_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram28_left : Option (Grid 11) := box36647_8_gram28_leftRows.map Grid.ofRows
private theorem box36647_8_gram28_left_eq : splitChild? row36647Orientation.signs box36647_8_gram28_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram28_left := by decide +kernel

private def box36647_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram28_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram28_right : Option (Grid 11) := box36647_8_gram28_rightRows.map Grid.ofRows
private theorem box36647_8_gram28_right_eq : splitChild? row36647Orientation.signs box36647_8_gram28_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram28_right := by decide +kernel

private def box36647_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram28_left.bind (run row36647Orientation.signs 8 0x85a686a4a9848564605240515021a465216586946194a964))).map Grid.toRows)
private def box36647_8_gram29_run0 : Option (Grid 11) := box36647_8_gram29_run0Rows.map Grid.ofRows
private theorem box36647_8_gram29_run0_eq : (box36647_8_gram28_left.bind (run row36647Orientation.signs 8 0x85a686a4a9848564605240515021a465216586946194a964)) = box36647_8_gram29_run0 := by decide +kernel

private def box36647_8_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram29_run0.bind (run row36647Orientation.signs 4 0x85a686a4a9848564))).map Grid.toRows)
private def box36647_8_gram29_run8 : Option (Grid 11) := box36647_8_gram29_run8Rows.map Grid.ofRows
private theorem box36647_8_gram29_run8_eq : (box36647_8_gram29_run0.bind (run row36647Orientation.signs 4 0x85a686a4a9848564)) = box36647_8_gram29_run8 := by decide +kernel

private theorem box36647_8_gram29_run : box36647_8_gram28_left.bind (run row36647Orientation.signs 12 0x85a686a4a9848564605240515021a465216586946194a964) = box36647_8_gram29_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a686a4a9848564605240515021a465216586946194a964 box36647_8_gram29_run0_eq (box36647_8_gram29_run8_eq)

private def box36647_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram29_run8 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram29_left : Option (Grid 11) := box36647_8_gram29_leftRows.map Grid.ofRows
private theorem box36647_8_gram29_left_eq : splitChild? row36647Orientation.signs box36647_8_gram29_run8 0 0 5 6 (84480884863232) false = box36647_8_gram29_left := by decide +kernel

private def box36647_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram29_run8 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram29_right : Option (Grid 11) := box36647_8_gram29_rightRows.map Grid.ofRows
private theorem box36647_8_gram29_right_eq : splitChild? row36647Orientation.signs box36647_8_gram29_run8 0 0 5 6 (84480884863232) true = box36647_8_gram29_right := by decide +kernel

private def box36647_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram29_left.bind (run row36647Orientation.signs 8 0x215050977083879280929041502192a682a5a2652165986495648564916486546152))).map Grid.toRows)
private def box36647_8_gram30_run0 : Option (Grid 11) := box36647_8_gram30_run0Rows.map Grid.ofRows
private theorem box36647_8_gram30_run0_eq : (box36647_8_gram29_left.bind (run row36647Orientation.signs 8 0x215050977083879280929041502192a682a5a2652165986495648564916486546152)) = box36647_8_gram30_run0 := by decide +kernel

private def box36647_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram30_run0.bind (run row36647Orientation.signs 8 0x215050977083879280929041502192a682a5))).map Grid.toRows)
private def box36647_8_gram30_run8 : Option (Grid 11) := box36647_8_gram30_run8Rows.map Grid.ofRows
private theorem box36647_8_gram30_run8_eq : (box36647_8_gram30_run0.bind (run row36647Orientation.signs 8 0x215050977083879280929041502192a682a5)) = box36647_8_gram30_run8 := by decide +kernel

private def box36647_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram30_run8.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_8_gram30_run16 : Option (Grid 11) := box36647_8_gram30_run16Rows.map Grid.ofRows
private theorem box36647_8_gram30_run16_eq : (box36647_8_gram30_run8.bind (run row36647Orientation.signs 1 0x2150)) = box36647_8_gram30_run16 := by decide +kernel

private theorem box36647_8_gram30_run : box36647_8_gram29_left.bind (run row36647Orientation.signs 17 0x215050977083879280929041502192a682a5a2652165986495648564916486546152) = box36647_8_gram30_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x215050977083879280929041502192a682a5a2652165986495648564916486546152 box36647_8_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x215050977083879280929041502192a682a5 box36647_8_gram30_run8_eq (box36647_8_gram30_run16_eq))

def box36647_8_gram30 : Tree 11 := .close 17 0x215050977083879280929041502192a682a5a2652165986495648564916486546152
private theorem box36647_8_gram30_checked : box36647_8_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram30_run (by decide +kernel)

private def box36647_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram29_right.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a1652165806581949864956491646152a05260525061))).map Grid.toRows)
private def box36647_8_gram31_run0 : Option (Grid 11) := box36647_8_gram31_run0Rows.map Grid.ofRows
private theorem box36647_8_gram31_run0_eq : (box36647_8_gram29_right.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a1652165806581949864956491646152a05260525061)) = box36647_8_gram31_run0 := by decide +kernel

private def box36647_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram31_run0.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a16521658065))).map Grid.toRows)
private def box36647_8_gram31_run8 : Option (Grid 11) := box36647_8_gram31_run8Rows.map Grid.ofRows
private theorem box36647_8_gram31_run8_eq : (box36647_8_gram31_run0.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a16521658065)) = box36647_8_gram31_run8 := by decide +kernel

private def box36647_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram31_run8.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a6))).map Grid.toRows)
private def box36647_8_gram31_run16 : Option (Grid 11) := box36647_8_gram31_run16Rows.map Grid.ofRows
private theorem box36647_8_gram31_run16_eq : (box36647_8_gram31_run8.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a6)) = box36647_8_gram31_run16 := by decide +kernel

private def box36647_8_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram31_run16.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a9649864865493824382))).map Grid.toRows)
private def box36647_8_gram31_run24 : Option (Grid 11) := box36647_8_gram31_run24Rows.map Grid.ofRows
private theorem box36647_8_gram31_run24_eq : (box36647_8_gram31_run16.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a9539792a68065a984a9649864865493824382)) = box36647_8_gram31_run24 := by decide +kernel

private def box36647_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram31_run24.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a95397))).map Grid.toRows)
private def box36647_8_gram31_run32 : Option (Grid 11) := box36647_8_gram31_run32Rows.map Grid.ofRows
private theorem box36647_8_gram31_run32_eq : (box36647_8_gram31_run24.bind (run row36647Orientation.signs 8 0x725472838753879274925342829082a95397)) = box36647_8_gram31_run32 := by decide +kernel

private def box36647_8_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram31_run32.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_8_gram31_run40 : Option (Grid 11) := box36647_8_gram31_run40Rows.map Grid.ofRows
private theorem box36647_8_gram31_run40_eq : (box36647_8_gram31_run32.bind (run row36647Orientation.signs 1 0x7254)) = box36647_8_gram31_run40 := by decide +kernel

private theorem box36647_8_gram31_run : box36647_8_gram29_right.bind (run row36647Orientation.signs 41 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a1652165806581949864956491646152a05260525061) = box36647_8_gram31_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a1652165806581949864956491646152a05260525061 box36647_8_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a16521658065 box36647_8_gram31_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a6 box36647_8_gram31_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x725472838753879274925342829082a9539792a68065a984a9649864865493824382 box36647_8_gram31_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x725472838753879274925342829082a95397 box36647_8_gram31_run32_eq (box36647_8_gram31_run40_eq)))))

def box36647_8_gram31 : Tree 11 := .close 41 0x725472838753879274925342829082a9539792a68065a984a964986486549382438290a19041a021821085a692a682a642a681a686a5a465a2654265a1652165806581949864956491646152a05260525061
private theorem box36647_8_gram31_checked : box36647_8_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram31_run (by decide +kernel)

def box36647_8_gram29 : Tree 11 := .split 12 0x85a686a4a9848564605240515021a465216586946194a964 5 6 (84480884863232) box36647_8_gram30 box36647_8_gram31
private theorem box36647_8_gram29_checked : box36647_8_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram29_run box36647_8_gram29_left_eq box36647_8_gram29_right_eq box36647_8_gram30_checked box36647_8_gram31_checked

private def box36647_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram28_right.bind (run row36647Orientation.signs 8 0x85a686a18194986486a1a964816440515021a465216586a48194619485649164))).map Grid.toRows)
private def box36647_8_gram32_run0 : Option (Grid 11) := box36647_8_gram32_run0Rows.map Grid.ofRows
private theorem box36647_8_gram32_run0_eq : (box36647_8_gram28_right.bind (run row36647Orientation.signs 8 0x85a686a18194986486a1a964816440515021a465216586a48194619485649164)) = box36647_8_gram32_run0 := by decide +kernel

private def box36647_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram32_run0.bind (run row36647Orientation.signs 8 0x85a686a18194986486a1a96481644051))).map Grid.toRows)
private def box36647_8_gram32_run8 : Option (Grid 11) := box36647_8_gram32_run8Rows.map Grid.ofRows
private theorem box36647_8_gram32_run8_eq : (box36647_8_gram32_run0.bind (run row36647Orientation.signs 8 0x85a686a18194986486a1a96481644051)) = box36647_8_gram32_run8 := by decide +kernel

private theorem box36647_8_gram32_run : box36647_8_gram28_right.bind (run row36647Orientation.signs 16 0x85a686a18194986486a1a964816440515021a465216586a48194619485649164) = box36647_8_gram32_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a686a18194986486a1a964816440515021a465216586a48194619485649164 box36647_8_gram32_run0_eq (box36647_8_gram32_run8_eq)

private def box36647_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram32_run8 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram32_left : Option (Grid 11) := box36647_8_gram32_leftRows.map Grid.ofRows
private theorem box36647_8_gram32_left_eq : splitChild? row36647Orientation.signs box36647_8_gram32_run8 0 0 5 6 (84480884863232) false = box36647_8_gram32_left := by decide +kernel

private def box36647_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram32_run8 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram32_right : Option (Grid 11) := box36647_8_gram32_rightRows.map Grid.ofRows
private theorem box36647_8_gram32_right_eq : splitChild? row36647Orientation.signs box36647_8_gram32_run8 0 0 5 6 (84480884863232) true = box36647_8_gram32_right := by decide +kernel

private def box36647_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram32_left.bind (run row36647Orientation.signs 8 0x52105097708380928742904182a992a682a57495a2654265216595648564))).map Grid.toRows)
private def box36647_8_gram33_run0 : Option (Grid 11) := box36647_8_gram33_run0Rows.map Grid.ofRows
private theorem box36647_8_gram33_run0_eq : (box36647_8_gram32_left.bind (run row36647Orientation.signs 8 0x52105097708380928742904182a992a682a57495a2654265216595648564)) = box36647_8_gram33_run0 := by decide +kernel

private def box36647_8_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram33_run0.bind (run row36647Orientation.signs 7 0x52105097708380928742904182a9))).map Grid.toRows)
private def box36647_8_gram33_run8 : Option (Grid 11) := box36647_8_gram33_run8Rows.map Grid.ofRows
private theorem box36647_8_gram33_run8_eq : (box36647_8_gram33_run0.bind (run row36647Orientation.signs 7 0x52105097708380928742904182a9)) = box36647_8_gram33_run8 := by decide +kernel

private theorem box36647_8_gram33_run : box36647_8_gram32_left.bind (run row36647Orientation.signs 15 0x52105097708380928742904182a992a682a57495a2654265216595648564) = box36647_8_gram33_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x52105097708380928742904182a992a682a57495a2654265216595648564 box36647_8_gram33_run0_eq (box36647_8_gram33_run8_eq)

def box36647_8_gram33 : Tree 11 := .close 15 0x52105097708380928742904182a992a682a57495a2654265216595648564
private theorem box36647_8_gram33_checked : box36647_8_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram33_run (by decide +kernel)

private def box36647_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram32_right.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a16580658194956491646152a05260525061))).map Grid.toRows)
private def box36647_8_gram34_run0 : Option (Grid 11) := box36647_8_gram34_run0Rows.map Grid.ofRows
private theorem box36647_8_gram34_run0_eq : (box36647_8_gram32_right.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a16580658194956491646152a05260525061)) = box36647_8_gram34_run0 := by decide +kernel

private def box36647_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram34_run0.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a165))).map Grid.toRows)
private def box36647_8_gram34_run8 : Option (Grid 11) := box36647_8_gram34_run8Rows.map Grid.ofRows
private theorem box36647_8_gram34_run8_eq : (box36647_8_gram34_run0.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a165)) = box36647_8_gram34_run8 := by decide +kernel

private def box36647_8_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram34_run8.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a6))).map Grid.toRows)
private def box36647_8_gram34_run16 : Option (Grid 11) := box36647_8_gram34_run16Rows.map Grid.ofRows
private theorem box36647_8_gram34_run16_eq : (box36647_8_gram34_run8.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a6)) = box36647_8_gram34_run16 := by decide +kernel

private def box36647_8_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram34_run16.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a9649864708380928742))).map Grid.toRows)
private def box36647_8_gram34_run24 : Option (Grid 11) := box36647_8_gram34_run24Rows.map Grid.ofRows
private theorem box36647_8_gram34_run24_eq : (box36647_8_gram34_run16.bind (run row36647Orientation.signs 8 0xa062605260a1a09850979075a9649864708380928742)) = box36647_8_gram34_run24 := by decide +kernel

private def box36647_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram34_run24.bind (run row36647Orientation.signs 3 0xa062605260a1))).map Grid.toRows)
private def box36647_8_gram34_run32 : Option (Grid 11) := box36647_8_gram34_run32Rows.map Grid.ofRows
private theorem box36647_8_gram34_run32_eq : (box36647_8_gram34_run24.bind (run row36647Orientation.signs 3 0xa062605260a1)) = box36647_8_gram34_run32 := by decide +kernel

private theorem box36647_8_gram34_run : box36647_8_gram32_right.bind (run row36647Orientation.signs 35 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a16580658194956491646152a05260525061) = box36647_8_gram34_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a16580658194956491646152a05260525061 box36647_8_gram34_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a165 box36647_8_gram34_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a6 box36647_8_gram34_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa062605260a1a09850979075a9649864708380928742 box36647_8_gram34_run24_eq (box36647_8_gram34_run32_eq))))

def box36647_8_gram34 : Tree 11 := .close 35 0xa062605260a1a09850979075a964986470838092874286a190a1a0619041a021502182a992a642a621a682a57495a465a2654265a16580658194956491646152a05260525061
private theorem box36647_8_gram34_checked : box36647_8_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram34_run (by decide +kernel)

def box36647_8_gram32 : Tree 11 := .split 16 0x85a686a18194986486a1a964816440515021a465216586a48194619485649164 5 6 (84480884863232) box36647_8_gram33 box36647_8_gram34
private theorem box36647_8_gram32_checked : box36647_8_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram32_run box36647_8_gram32_left_eq box36647_8_gram32_right_eq box36647_8_gram33_checked box36647_8_gram34_checked

def box36647_8_gram28 : Tree 11 := .split 4 0x3210312021656152 4 6 (-160217974637285) box36647_8_gram29 box36647_8_gram32
private theorem box36647_8_gram28_checked : box36647_8_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram28_run box36647_8_gram28_left_eq box36647_8_gram28_right_eq box36647_8_gram29_checked box36647_8_gram32_checked

def box36647_8_gram24 : Tree 11 := .split 7 0x43a8a465a45242a621a642656194 5 6 (71858036567557) box36647_8_gram25 box36647_8_gram28
private theorem box36647_8_gram24_checked : box36647_8_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram24_run box36647_8_gram24_left_eq box36647_8_gram24_right_eq box36647_8_gram25_checked box36647_8_gram28_checked

def box36647_8_gram16 : Tree 11 := .split 2 0x91549541 4 6 (-172840822932960) box36647_8_gram17 box36647_8_gram24
theorem box36647_8_gram16_checked : box36647_8_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram16_run box36647_8_gram16_left_eq box36647_8_gram16_right_eq box36647_8_gram17_checked box36647_8_gram24_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
