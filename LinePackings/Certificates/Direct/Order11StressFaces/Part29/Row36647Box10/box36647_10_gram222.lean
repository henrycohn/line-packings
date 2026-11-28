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
private def box36647_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram202_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564))).map Grid.toRows)
private def box36647_10_gram222_run0 : Option (Grid 11) := box36647_10_gram222_run0Rows.map Grid.ofRows
private theorem box36647_10_gram222_run0_eq : (box36647_10_gram202_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564)) = box36647_10_gram222_run0 := by decide +kernel

private theorem box36647_10_gram222_run : box36647_10_gram202_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564) = box36647_10_gram222_run0 :=
  box36647_10_gram222_run0_eq

private def box36647_10_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram222_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram222_left : Option (Grid 11) := box36647_10_gram222_leftRows.map Grid.ofRows
private theorem box36647_10_gram222_left_eq : splitChild? row36647Orientation.signs box36647_10_gram222_run0 0 0 5 6 (123794306852360) false = box36647_10_gram222_left := by decide +kernel

private def box36647_10_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram222_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram222_right : Option (Grid 11) := box36647_10_gram222_rightRows.map Grid.ofRows
private theorem box36647_10_gram222_right_eq : splitChild? row36647Orientation.signs box36647_10_gram222_run0 0 0 5 6 (123794306852360) true = box36647_10_gram222_right := by decide +kernel

private def box36647_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram222_left.bind (run row36647Orientation.signs 5 0x43a8a465a26521656152))).map Grid.toRows)
private def box36647_10_gram223_run0 : Option (Grid 11) := box36647_10_gram223_run0Rows.map Grid.ofRows
private theorem box36647_10_gram223_run0_eq : (box36647_10_gram222_left.bind (run row36647Orientation.signs 5 0x43a8a465a26521656152)) = box36647_10_gram223_run0 := by decide +kernel

private theorem box36647_10_gram223_run : box36647_10_gram222_left.bind (run row36647Orientation.signs 5 0x43a8a465a26521656152) = box36647_10_gram223_run0 :=
  box36647_10_gram223_run0_eq

private def box36647_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram223_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram223_left : Option (Grid 11) := box36647_10_gram223_leftRows.map Grid.ofRows
private theorem box36647_10_gram223_left_eq : splitChild? row36647Orientation.signs box36647_10_gram223_run0 0 0 4 5 (11066392646450) false = box36647_10_gram223_left := by decide +kernel

private def box36647_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram223_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram223_right : Option (Grid 11) := box36647_10_gram223_rightRows.map Grid.ofRows
private theorem box36647_10_gram223_right_eq : splitChild? row36647Orientation.signs box36647_10_gram223_run0 0 0 4 5 (11066392646450) true = box36647_10_gram223_right := by decide +kernel

private def box36647_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram223_left.bind (run row36647Orientation.signs 4 0x82a6a46560525041))).map Grid.toRows)
private def box36647_10_gram224_run0 : Option (Grid 11) := box36647_10_gram224_run0Rows.map Grid.ofRows
private theorem box36647_10_gram224_run0_eq : (box36647_10_gram223_left.bind (run row36647Orientation.signs 4 0x82a6a46560525041)) = box36647_10_gram224_run0 := by decide +kernel

private theorem box36647_10_gram224_run : box36647_10_gram223_left.bind (run row36647Orientation.signs 4 0x82a6a46560525041) = box36647_10_gram224_run0 :=
  box36647_10_gram224_run0_eq

private def box36647_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram224_run0 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram224_left : Option (Grid 11) := box36647_10_gram224_leftRows.map Grid.ofRows
private theorem box36647_10_gram224_left_eq : splitChild? row36647Orientation.signs box36647_10_gram224_run0 0 0 4 6 (-161370278254331) false = box36647_10_gram224_left := by decide +kernel

private def box36647_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram224_run0 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram224_right : Option (Grid 11) := box36647_10_gram224_rightRows.map Grid.ofRows
private theorem box36647_10_gram224_right_eq : splitChild? row36647Orientation.signs box36647_10_gram224_run0 0 0 4 6 (-161370278254331) true = box36647_10_gram224_right := by decide +kernel

private def box36647_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram224_left.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a64265216586a486946194986495649164))).map Grid.toRows)
private def box36647_10_gram225_run0 : Option (Grid 11) := box36647_10_gram225_run0Rows.map Grid.ofRows
private theorem box36647_10_gram225_run0_eq : (box36647_10_gram224_left.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a64265216586a486946194986495649164)) = box36647_10_gram225_run0 := by decide +kernel

private def box36647_10_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram225_run0.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a6))).map Grid.toRows)
private def box36647_10_gram225_run8 : Option (Grid 11) := box36647_10_gram225_run8Rows.map Grid.ofRows
private theorem box36647_10_gram225_run8_eq : (box36647_10_gram225_run0.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a6)) = box36647_10_gram225_run8 := by decide +kernel

private def box36647_10_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram225_run8.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a6))).map Grid.toRows)
private def box36647_10_gram225_run16 : Option (Grid 11) := box36647_10_gram225_run16Rows.map Grid.ofRows
private theorem box36647_10_gram225_run16_eq : (box36647_10_gram225_run8.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a6)) = box36647_10_gram225_run16 := by decide +kernel

private def box36647_10_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram225_run16.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a698648164865493828061312082103210))).map Grid.toRows)
private def box36647_10_gram225_run24 : Option (Grid 11) := box36647_10_gram225_run24Rows.map Grid.ofRows
private theorem box36647_10_gram225_run24_eq : (box36647_10_gram225_run16.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a698648164865493828061312082103210)) = box36647_10_gram225_run24 := by decide +kernel

private def box36647_10_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram225_run24.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a6))).map Grid.toRows)
private def box36647_10_gram225_run32 : Option (Grid 11) := box36647_10_gram225_run32Rows.map Grid.ofRows
private theorem box36647_10_gram225_run32_eq : (box36647_10_gram225_run24.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a6)) = box36647_10_gram225_run32 := by decide +kernel

private def box36647_10_gram225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram225_run32.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a6438586543254))).map Grid.toRows)
private def box36647_10_gram225_run40 : Option (Grid 11) := box36647_10_gram225_run40Rows.map Grid.ofRows
private theorem box36647_10_gram225_run40_eq : (box36647_10_gram225_run32.bind (run row36647Orientation.signs 8 0xa58285628230321082a586543254854282303120539785a6438586543254)) = box36647_10_gram225_run40 := by decide +kernel

private def box36647_10_gram225_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram225_run40.bind (run row36647Orientation.signs 7 0xa58285628230321082a586543254))).map Grid.toRows)
private def box36647_10_gram225_run48 : Option (Grid 11) := box36647_10_gram225_run48Rows.map Grid.ofRows
private theorem box36647_10_gram225_run48_eq : (box36647_10_gram225_run40.bind (run row36647Orientation.signs 7 0xa58285628230321082a586543254)) = box36647_10_gram225_run48 := by decide +kernel

private theorem box36647_10_gram225_run : box36647_10_gram224_left.bind (run row36647Orientation.signs 55 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a64265216586a486946194986495649164) = box36647_10_gram225_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a64265216586a486946194986495649164 box36647_10_gram225_run0_eq (run_from_eq row36647Orientation.signs 8 39 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a6 box36647_10_gram225_run8_eq (run_from_eq row36647Orientation.signs 8 31 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a6 box36647_10_gram225_run16_eq (run_from_eq row36647Orientation.signs 8 23 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a698648164865493828061312082103210 box36647_10_gram225_run24_eq (run_from_eq row36647Orientation.signs 8 15 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a6 box36647_10_gram225_run32_eq (run_from_eq row36647Orientation.signs 8 7 0xa58285628230321082a586543254854282303120539785a6438586543254 box36647_10_gram225_run40_eq (box36647_10_gram225_run48_eq))))))

def box36647_10_gram225 : Tree 11 := .close 55 0xa58285628230321082a586543254854282303120539785a643858654325493825342806182103210539785a682a69864816486549382806131208210321085a682a68065986481648654312085a681948564865492549154506185a642a64265216586a486946194986495649164
private theorem box36647_10_gram225_checked : box36647_10_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram224_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram225_run (by decide +kernel)

private def box36647_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram224_right.bind (run row36647Orientation.signs 8 0x806181949864816486a4a96440515021a465216561949164))).map Grid.toRows)
private def box36647_10_gram226_run0 : Option (Grid 11) := box36647_10_gram226_run0Rows.map Grid.ofRows
private theorem box36647_10_gram226_run0_eq : (box36647_10_gram224_right.bind (run row36647Orientation.signs 8 0x806181949864816486a4a96440515021a465216561949164)) = box36647_10_gram226_run0 := by decide +kernel

private def box36647_10_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram226_run0.bind (run row36647Orientation.signs 4 0x8061819498648164))).map Grid.toRows)
private def box36647_10_gram226_run8 : Option (Grid 11) := box36647_10_gram226_run8Rows.map Grid.ofRows
private theorem box36647_10_gram226_run8_eq : (box36647_10_gram226_run0.bind (run row36647Orientation.signs 4 0x8061819498648164)) = box36647_10_gram226_run8 := by decide +kernel

private theorem box36647_10_gram226_run : box36647_10_gram224_right.bind (run row36647Orientation.signs 12 0x806181949864816486a4a96440515021a465216561949164) = box36647_10_gram226_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x806181949864816486a4a96440515021a465216561949164 box36647_10_gram226_run0_eq (box36647_10_gram226_run8_eq)

private def box36647_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram226_run8 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram226_left : Option (Grid 11) := box36647_10_gram226_leftRows.map Grid.ofRows
private theorem box36647_10_gram226_left_eq : splitChild? row36647Orientation.signs box36647_10_gram226_run8 0 0 5 6 (111268983051703) false = box36647_10_gram226_left := by decide +kernel

private def box36647_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram226_run8 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram226_right : Option (Grid 11) := box36647_10_gram226_rightRows.map Grid.ofRows
private theorem box36647_10_gram226_right_eq : splitChild? row36647Orientation.signs box36647_10_gram226_run8 0 0 5 6 (111268983051703) true = box36647_10_gram226_right := by decide +kernel

private def box36647_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram226_left.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495a465a2654265a1658194956491646152))).map Grid.toRows)
private def box36647_10_gram227_run0 : Option (Grid 11) := box36647_10_gram227_run0Rows.map Grid.ofRows
private theorem box36647_10_gram227_run0_eq : (box36647_10_gram226_left.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495a465a2654265a1658194956491646152)) = box36647_10_gram227_run0 := by decide +kernel

private def box36647_10_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram227_run0.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495))).map Grid.toRows)
private def box36647_10_gram227_run8 : Option (Grid 11) := box36647_10_gram227_run8Rows.map Grid.ofRows
private theorem box36647_10_gram227_run8_eq : (box36647_10_gram227_run0.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495)) = box36647_10_gram227_run8 := by decide +kernel

private def box36647_10_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram227_run8.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a18061))).map Grid.toRows)
private def box36647_10_gram227_run16 : Option (Grid 11) := box36647_10_gram227_run16Rows.map Grid.ofRows
private theorem box36647_10_gram227_run16_eq : (box36647_10_gram227_run8.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a18061)) = box36647_10_gram227_run16 := by decide +kernel

private def box36647_10_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram227_run16.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084))).map Grid.toRows)
private def box36647_10_gram227_run24 : Option (Grid 11) := box36647_10_gram227_run24Rows.map Grid.ofRows
private theorem box36647_10_gram227_run24_eq : (box36647_10_gram227_run16.bind (run row36647Orientation.signs 8 0x502121a02150a120a09850979075a084)) = box36647_10_gram227_run24 := by decide +kernel

private theorem box36647_10_gram227_run : box36647_10_gram226_left.bind (run row36647Orientation.signs 32 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495a465a2654265a1658194956491646152) = box36647_10_gram227_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495a465a2654265a1658194956491646152 box36647_10_gram227_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495 box36647_10_gram227_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x502121a02150a120a09850979075a084a96498647083a0528742504286a18061 box36647_10_gram227_run16_eq (box36647_10_gram227_run24_eq)))

def box36647_10_gram227 : Tree 11 := .close 32 0x502121a02150a120a09850979075a084a96498647083a0528742504286a1806140619041821082a981a992a642a67495a465a2654265a1658194956491646152
private theorem box36647_10_gram227_checked : box36647_10_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram226_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram227_run (by decide +kernel)

private def box36647_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram226_right.bind (run row36647Orientation.signs 8 0xa120a098a084a0525042806140619041a2654265a1652165916461526052))).map Grid.toRows)
private def box36647_10_gram228_run0 : Option (Grid 11) := box36647_10_gram228_run0Rows.map Grid.ofRows
private theorem box36647_10_gram228_run0_eq : (box36647_10_gram226_right.bind (run row36647Orientation.signs 8 0xa120a098a084a0525042806140619041a2654265a1652165916461526052)) = box36647_10_gram228_run0 := by decide +kernel

private def box36647_10_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram228_run0.bind (run row36647Orientation.signs 7 0xa120a098a084a052504280614061))).map Grid.toRows)
private def box36647_10_gram228_run8 : Option (Grid 11) := box36647_10_gram228_run8Rows.map Grid.ofRows
private theorem box36647_10_gram228_run8_eq : (box36647_10_gram228_run0.bind (run row36647Orientation.signs 7 0xa120a098a084a052504280614061)) = box36647_10_gram228_run8 := by decide +kernel

private theorem box36647_10_gram228_run : box36647_10_gram226_right.bind (run row36647Orientation.signs 15 0xa120a098a084a0525042806140619041a2654265a1652165916461526052) = box36647_10_gram228_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa120a098a084a0525042806140619041a2654265a1652165916461526052 box36647_10_gram228_run0_eq (box36647_10_gram228_run8_eq)

def box36647_10_gram228 : Tree 11 := .close 15 0xa120a098a084a0525042806140619041a2654265a1652165916461526052
private theorem box36647_10_gram228_checked : box36647_10_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram226_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram228_run (by decide +kernel)

def box36647_10_gram226 : Tree 11 := .split 12 0x806181949864816486a4a96440515021a465216561949164 5 6 (111268983051703) box36647_10_gram227 box36647_10_gram228
private theorem box36647_10_gram226_checked : box36647_10_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram224_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram226_run box36647_10_gram226_left_eq box36647_10_gram226_right_eq box36647_10_gram227_checked box36647_10_gram228_checked

def box36647_10_gram224 : Tree 11 := .split 4 0x82a6a46560525041 4 6 (-161370278254331) box36647_10_gram225 box36647_10_gram226
private theorem box36647_10_gram224_checked : box36647_10_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram223_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram224_run box36647_10_gram224_left_eq box36647_10_gram224_right_eq box36647_10_gram225_checked box36647_10_gram226_checked

private def box36647_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram223_right.bind (run row36647Orientation.signs 8 0x50213210986421543120a46542654251))).map Grid.toRows)
private def box36647_10_gram229_run0 : Option (Grid 11) := box36647_10_gram229_run0Rows.map Grid.ofRows
private theorem box36647_10_gram229_run0_eq : (box36647_10_gram223_right.bind (run row36647Orientation.signs 8 0x50213210986421543120a46542654251)) = box36647_10_gram229_run0 := by decide +kernel

private theorem box36647_10_gram229_run : box36647_10_gram223_right.bind (run row36647Orientation.signs 8 0x50213210986421543120a46542654251) = box36647_10_gram229_run0 :=
  box36647_10_gram229_run0_eq

private def box36647_10_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram229_run0 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram229_left : Option (Grid 11) := box36647_10_gram229_leftRows.map Grid.ofRows
private theorem box36647_10_gram229_left_eq : splitChild? row36647Orientation.signs box36647_10_gram229_run0 0 0 5 6 (111268983051703) false = box36647_10_gram229_left := by decide +kernel

private def box36647_10_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram229_run0 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram229_right : Option (Grid 11) := box36647_10_gram229_rightRows.map Grid.ofRows
private theorem box36647_10_gram229_right_eq : splitChild? row36647Orientation.signs box36647_10_gram229_run0 0 0 5 6 (111268983051703) true = box36647_10_gram229_right := by decide +kernel

private def box36647_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram229_left.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a2654265a165216581949164615461526052))).map Grid.toRows)
private def box36647_10_gram230_run0 : Option (Grid 11) := box36647_10_gram230_run0Rows.map Grid.ofRows
private theorem box36647_10_gram230_run0_eq : (box36647_10_gram229_left.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a2654265a165216581949164615461526052)) = box36647_10_gram230_run0 := by decide +kernel

private def box36647_10_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram230_run0.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a265))).map Grid.toRows)
private def box36647_10_gram230_run8 : Option (Grid 11) := box36647_10_gram230_run8Rows.map Grid.ofRows
private theorem box36647_10_gram230_run8_eq : (box36647_10_gram230_run0.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a265)) = box36647_10_gram230_run8 := by decide +kernel

private def box36647_10_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram230_run8.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a964))).map Grid.toRows)
private def box36647_10_gram230_run16 : Option (Grid 11) := box36647_10_gram230_run16Rows.map Grid.ofRows
private theorem box36647_10_gram230_run16_eq : (box36647_10_gram230_run8.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a964)) = box36647_10_gram230_run16 := by decide +kernel

private def box36647_10_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram230_run16.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061))).map Grid.toRows)
private def box36647_10_gram230_run24 : Option (Grid 11) := box36647_10_gram230_run24Rows.map Grid.ofRows
private theorem box36647_10_gram230_run24_eq : (box36647_10_gram230_run16.bind (run row36647Orientation.signs 8 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061)) = box36647_10_gram230_run24 := by decide +kernel

private def box36647_10_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram230_run24.bind (run row36647Orientation.signs 8 0x987298428732823082a9928632847254827380737492437287427451712072547154708382737492874280618210))).map Grid.toRows)
private def box36647_10_gram230_run32 : Option (Grid 11) := box36647_10_gram230_run32Rows.map Grid.ofRows
private theorem box36647_10_gram230_run32_eq : (box36647_10_gram230_run24.bind (run row36647Orientation.signs 8 0x987298428732823082a9928632847254827380737492437287427451712072547154708382737492874280618210)) = box36647_10_gram230_run32 := by decide +kernel

private def box36647_10_gram230_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram230_run32.bind (run row36647Orientation.signs 8 0x987298428732823082a99286328472548273807374924372874274517120))).map Grid.toRows)
private def box36647_10_gram230_run40 : Option (Grid 11) := box36647_10_gram230_run40Rows.map Grid.ofRows
private theorem box36647_10_gram230_run40_eq : (box36647_10_gram230_run32.bind (run row36647Orientation.signs 8 0x987298428732823082a99286328472548273807374924372874274517120)) = box36647_10_gram230_run40 := by decide +kernel

private def box36647_10_gram230_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram230_run40.bind (run row36647Orientation.signs 7 0x987298428732823082a992863284))).map Grid.toRows)
private def box36647_10_gram230_run48 : Option (Grid 11) := box36647_10_gram230_run48Rows.map Grid.ofRows
private theorem box36647_10_gram230_run48_eq : (box36647_10_gram230_run40.bind (run row36647Orientation.signs 7 0x987298428732823082a992863284)) = box36647_10_gram230_run48 := by decide +kernel

private theorem box36647_10_gram230_run : box36647_10_gram229_left.bind (run row36647Orientation.signs 55 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a2654265a165216581949164615461526052) = box36647_10_gram230_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a2654265a165216581949164615461526052 box36647_10_gram230_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a265 box36647_10_gram230_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a964 box36647_10_gram230_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061 box36647_10_gram230_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x987298428732823082a9928632847254827380737492437287427451712072547154708382737492874280618210 box36647_10_gram230_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x987298428732823082a99286328472548273807374924372874274517120 box36647_10_gram230_run40_eq (box36647_10_gram230_run48_eq))))))

def box36647_10_gram230 : Tree 11 := .close 55 0x987298428732823082a992863284725482738073749243728742745171207254715470838273749287428061821082a981a6986472547492605286a18061506192a682a681a686948194a984a9649164a4526452605286a150615021a2654265a165216581949164615461526052
private theorem box36647_10_gram230_checked : box36647_10_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram229_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram230_run (by decide +kernel)

private def box36647_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram229_right.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a165216586a48694819491646154645261526052))).map Grid.toRows)
private def box36647_10_gram231_run0 : Option (Grid 11) := box36647_10_gram231_run0Rows.map Grid.ofRows
private theorem box36647_10_gram231_run0_eq : (box36647_10_gram229_right.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a165216586a48694819491646154645261526052)) = box36647_10_gram231_run0 := by decide +kernel

private def box36647_10_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram231_run0.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a1652165))).map Grid.toRows)
private def box36647_10_gram231_run8 : Option (Grid 11) := box36647_10_gram231_run8Rows.map Grid.ofRows
private theorem box36647_10_gram231_run8_eq : (box36647_10_gram231_run0.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a1652165)) = box36647_10_gram231_run8 := by decide +kernel

private def box36647_10_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram231_run8.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a15061))).map Grid.toRows)
private def box36647_10_gram231_run16 : Option (Grid 11) := box36647_10_gram231_run16Rows.map Grid.ofRows
private theorem box36647_10_gram231_run16_eq : (box36647_10_gram231_run8.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a15061)) = box36647_10_gram231_run16 := by decide +kernel

private def box36647_10_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram231_run16.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a6))).map Grid.toRows)
private def box36647_10_gram231_run24 : Option (Grid 11) := box36647_10_gram231_run24Rows.map Grid.ofRows
private theorem box36647_10_gram231_run24_eq : (box36647_10_gram231_run16.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a6)) = box36647_10_gram231_run24 := by decide +kernel

private def box36647_10_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram231_run24.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154))).map Grid.toRows)
private def box36647_10_gram231_run32 : Option (Grid 11) := box36647_10_gram231_run32Rows.map Grid.ofRows
private theorem box36647_10_gram231_run32_eq : (box36647_10_gram231_run24.bind (run row36647Orientation.signs 8 0x812082a992a892a6928686a58065a984a96498648154)) = box36647_10_gram231_run32 := by decide +kernel

private def box36647_10_gram231_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram231_run32.bind (run row36647Orientation.signs 3 0x812082a992a8))).map Grid.toRows)
private def box36647_10_gram231_run40 : Option (Grid 11) := box36647_10_gram231_run40Rows.map Grid.ofRows
private theorem box36647_10_gram231_run40_eq : (box36647_10_gram231_run32.bind (run row36647Orientation.signs 3 0x812082a992a8)) = box36647_10_gram231_run40 := by decide +kernel

private theorem box36647_10_gram231_run : box36647_10_gram229_right.bind (run row36647Orientation.signs 43 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a165216586a48694819491646154645261526052) = box36647_10_gram231_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a165216586a48694819491646154645261526052 box36647_10_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a1652165 box36647_10_gram231_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a15061 box36647_10_gram231_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a6 box36647_10_gram231_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x812082a992a892a6928686a58065a984a96498648154 box36647_10_gram231_run32_eq (box36647_10_gram231_run40_eq)))))

def box36647_10_gram231 : Tree 11 := .close 43 0x812082a992a892a6928686a58065a984a96498648154a482605285425061821085a682a681a680658694819491646452605286a150618541502185a681a6a2654265a165216586a48694819491646154645261526052
private theorem box36647_10_gram231_checked : box36647_10_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram229_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram231_run (by decide +kernel)

def box36647_10_gram229 : Tree 11 := .split 8 0x50213210986421543120a46542654251 5 6 (111268983051703) box36647_10_gram230 box36647_10_gram231
private theorem box36647_10_gram229_checked : box36647_10_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram223_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram229_run box36647_10_gram229_left_eq box36647_10_gram229_right_eq box36647_10_gram230_checked box36647_10_gram231_checked

def box36647_10_gram223 : Tree 11 := .split 5 0x43a8a465a26521656152 4 5 (11066392646450) box36647_10_gram224 box36647_10_gram229
private theorem box36647_10_gram223_checked : box36647_10_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram222_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram223_run box36647_10_gram223_left_eq box36647_10_gram223_right_eq box36647_10_gram224_checked box36647_10_gram229_checked

private def box36647_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram222_right.bind (run row36647Orientation.signs 8 0xa052506143a8a465a2654265216550626152))).map Grid.toRows)
private def box36647_10_gram232_run0 : Option (Grid 11) := box36647_10_gram232_run0Rows.map Grid.ofRows
private theorem box36647_10_gram232_run0_eq : (box36647_10_gram222_right.bind (run row36647Orientation.signs 8 0xa052506143a8a465a2654265216550626152)) = box36647_10_gram232_run0 := by decide +kernel

private def box36647_10_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram232_run0.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_10_gram232_run8 : Option (Grid 11) := box36647_10_gram232_run8Rows.map Grid.ofRows
private theorem box36647_10_gram232_run8_eq : (box36647_10_gram232_run0.bind (run row36647Orientation.signs 1 0xa052)) = box36647_10_gram232_run8 := by decide +kernel

private theorem box36647_10_gram232_run : box36647_10_gram222_right.bind (run row36647Orientation.signs 9 0xa052506143a8a465a2654265216550626152) = box36647_10_gram232_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa052506143a8a465a2654265216550626152 box36647_10_gram232_run0_eq (box36647_10_gram232_run8_eq)

private def box36647_10_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram232_run8 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram232_left : Option (Grid 11) := box36647_10_gram232_leftRows.map Grid.ofRows
private theorem box36647_10_gram232_left_eq : splitChild? row36647Orientation.signs box36647_10_gram232_run8 0 0 4 5 (11066392646450) false = box36647_10_gram232_left := by decide +kernel

private def box36647_10_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram232_run8 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram232_right : Option (Grid 11) := box36647_10_gram232_rightRows.map Grid.ofRows
private theorem box36647_10_gram232_right_eq : splitChild? row36647Orientation.signs box36647_10_gram232_run8 0 0 4 5 (11066392646450) true = box36647_10_gram232_right := by decide +kernel

private def box36647_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram232_left.bind (run row36647Orientation.signs 3 0x605240515041))).map Grid.toRows)
private def box36647_10_gram233_run0 : Option (Grid 11) := box36647_10_gram233_run0Rows.map Grid.ofRows
private theorem box36647_10_gram233_run0_eq : (box36647_10_gram232_left.bind (run row36647Orientation.signs 3 0x605240515041)) = box36647_10_gram233_run0 := by decide +kernel

private theorem box36647_10_gram233_run : box36647_10_gram232_left.bind (run row36647Orientation.signs 3 0x605240515041) = box36647_10_gram233_run0 :=
  box36647_10_gram233_run0_eq

private def box36647_10_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram233_run0 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram233_left : Option (Grid 11) := box36647_10_gram233_leftRows.map Grid.ofRows
private theorem box36647_10_gram233_left_eq : splitChild? row36647Orientation.signs box36647_10_gram233_run0 0 0 4 6 (-161370278254331) false = box36647_10_gram233_left := by decide +kernel

private def box36647_10_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram233_run0 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram233_right : Option (Grid 11) := box36647_10_gram233_rightRows.map Grid.ofRows
private theorem box36647_10_gram233_right_eq : splitChild? row36647Orientation.signs box36647_10_gram233_run0 0 0 4 6 (-161370278254331) true = box36647_10_gram233_right := by decide +kernel

private def box36647_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram233_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654904185a681949864856486549154405285a6426586a4869461949564))).map Grid.toRows)
private def box36647_10_gram234_run0 : Option (Grid 11) := box36647_10_gram234_run0Rows.map Grid.ofRows
private theorem box36647_10_gram234_run0_eq : (box36647_10_gram233_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654904185a681949864856486549154405285a6426586a4869461949564)) = box36647_10_gram234_run0 := by decide +kernel

private def box36647_10_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram234_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654904185a68194986485648654))).map Grid.toRows)
private def box36647_10_gram234_run8 : Option (Grid 11) := box36647_10_gram234_run8Rows.map Grid.ofRows
private theorem box36647_10_gram234_run8_eq : (box36647_10_gram234_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654904185a68194986485648654)) = box36647_10_gram234_run8 := by decide +kernel

private def box36647_10_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram234_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_10_gram234_run16 : Option (Grid 11) := box36647_10_gram234_run16Rows.map Grid.ofRows
private theorem box36647_10_gram234_run16_eq : (box36647_10_gram234_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_10_gram234_run16 := by decide +kernel

private theorem box36647_10_gram234_run : box36647_10_gram233_left.bind (run row36647Orientation.signs 20 0x85a6865485a6865485a68654904185a681949864856486549154405285a6426586a4869461949564) = box36647_10_gram234_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865485a6865485a68654904185a681949864856486549154405285a6426586a4869461949564 box36647_10_gram234_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a68654904185a68194986485648654 box36647_10_gram234_run8_eq (box36647_10_gram234_run16_eq))

private def box36647_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram234_run16 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram234_left : Option (Grid 11) := box36647_10_gram234_leftRows.map Grid.ofRows
private theorem box36647_10_gram234_left_eq : splitChild? row36647Orientation.signs box36647_10_gram234_run16 0 0 5 6 (136319630653016) false = box36647_10_gram234_left := by decide +kernel

private def box36647_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram234_run16 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram234_right : Option (Grid 11) := box36647_10_gram234_rightRows.map Grid.ofRows
private theorem box36647_10_gram234_right_eq : splitChild? row36647Orientation.signs box36647_10_gram234_run16 0 0 5 6 (136319630653016) true = box36647_10_gram234_right := by decide +kernel

private def box36647_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram234_left.bind (run row36647Orientation.signs 8 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265a1652165806585649164865461525061))).map Grid.toRows)
private def box36647_10_gram235_run0 : Option (Grid 11) := box36647_10_gram235_run0Rows.map Grid.ofRows
private theorem box36647_10_gram235_run0_eq : (box36647_10_gram234_left.bind (run row36647Orientation.signs 8 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265a1652165806585649164865461525061)) = box36647_10_gram235_run0 := by decide +kernel

private def box36647_10_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram235_run0.bind (run row36647Orientation.signs 8 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265))).map Grid.toRows)
private def box36647_10_gram235_run8 : Option (Grid 11) := box36647_10_gram235_run8Rows.map Grid.ofRows
private theorem box36647_10_gram235_run8_eq : (box36647_10_gram235_run0.bind (run row36647Orientation.signs 8 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265)) = box36647_10_gram235_run8 := by decide +kernel

private def box36647_10_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram235_run8.bind (run row36647Orientation.signs 8 0xa120a0988065a084a964985440528542a061))).map Grid.toRows)
private def box36647_10_gram235_run16 : Option (Grid 11) := box36647_10_gram235_run16Rows.map Grid.ofRows
private theorem box36647_10_gram235_run16_eq : (box36647_10_gram235_run8.bind (run row36647Orientation.signs 8 0xa120a0988065a084a964985440528542a061)) = box36647_10_gram235_run16 := by decide +kernel

private def box36647_10_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram235_run16.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_10_gram235_run24 : Option (Grid 11) := box36647_10_gram235_run24Rows.map Grid.ofRows
private theorem box36647_10_gram235_run24_eq : (box36647_10_gram235_run16.bind (run row36647Orientation.signs 1 0xa120)) = box36647_10_gram235_run24 := by decide +kernel

private theorem box36647_10_gram235_run : box36647_10_gram234_left.bind (run row36647Orientation.signs 25 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265a1652165806585649164865461525061) = box36647_10_gram235_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265a1652165806585649164865461525061 box36647_10_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265 box36647_10_gram235_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a0988065a084a964985440528542a061 box36647_10_gram235_run16_eq (box36647_10_gram235_run24_eq)))

def box36647_10_gram235 : Tree 11 := .close 25 0xa120a0988065a084a964985440528542a0619041821085a682a681a6a465a2654265a1652165806585649164865461525061
private theorem box36647_10_gram235_checked : box36647_10_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram234_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram235_run (by decide +kernel)

private def box36647_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram234_right.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a680967495a465a26542659564865481546052))).map Grid.toRows)
private def box36647_10_gram236_run0 : Option (Grid 11) := box36647_10_gram236_run0Rows.map Grid.ofRows
private theorem box36647_10_gram236_run0_eq : (box36647_10_gram234_right.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a680967495a465a26542659564865481546052)) = box36647_10_gram236_run0 := by decide +kernel

private def box36647_10_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram236_run0.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a68096))).map Grid.toRows)
private def box36647_10_gram236_run8 : Option (Grid 11) := box36647_10_gram236_run8Rows.map Grid.ofRows
private theorem box36647_10_gram236_run8_eq : (box36647_10_gram236_run0.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a68096)) = box36647_10_gram236_run8 := by decide +kernel

private def box36647_10_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram236_run8.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a985a692a68065a984a964985486549254))).map Grid.toRows)
private def box36647_10_gram236_run16 : Option (Grid 11) := box36647_10_gram236_run16Rows.map Grid.ofRows
private theorem box36647_10_gram236_run16_eq : (box36647_10_gram236_run8.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a985a692a68065a984a964985486549254)) = box36647_10_gram236_run16 := by decide +kernel

private def box36647_10_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram236_run16.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a9))).map Grid.toRows)
private def box36647_10_gram236_run24 : Option (Grid 11) := box36647_10_gram236_run24Rows.map Grid.ofRows
private theorem box36647_10_gram236_run24_eq : (box36647_10_gram236_run16.bind (run row36647Orientation.signs 8 0xa298928698548654827332708720821082a9)) = box36647_10_gram236_run24 := by decide +kernel

private def box36647_10_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram236_run24.bind (run row36647Orientation.signs 1 0xa298))).map Grid.toRows)
private def box36647_10_gram236_run32 : Option (Grid 11) := box36647_10_gram236_run32Rows.map Grid.ofRows
private theorem box36647_10_gram236_run32_eq : (box36647_10_gram236_run24.bind (run row36647Orientation.signs 1 0xa298)) = box36647_10_gram236_run32 := by decide +kernel

private theorem box36647_10_gram236_run : box36647_10_gram234_right.bind (run row36647Orientation.signs 33 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a680967495a465a26542659564865481546052) = box36647_10_gram236_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a680967495a465a26542659564865481546052 box36647_10_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a68096 box36647_10_gram236_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa298928698548654827332708720821082a985a692a68065a984a964985486549254 box36647_10_gram236_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa298928698548654827332708720821082a9 box36647_10_gram236_run24_eq (box36647_10_gram236_run32_eq))))

def box36647_10_gram236 : Tree 11 := .close 33 0xa298928698548654827332708720821082a985a692a68065a984a9649854865492548154708387425061821085a682a680967495a465a26542659564865481546052
private theorem box36647_10_gram236_checked : box36647_10_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram234_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram236_run (by decide +kernel)

def box36647_10_gram234 : Tree 11 := .split 20 0x85a6865485a6865485a68654904185a681949864856486549154405285a6426586a4869461949564 5 6 (136319630653016) box36647_10_gram235 box36647_10_gram236
private theorem box36647_10_gram234_checked : box36647_10_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram233_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram234_run box36647_10_gram234_left_eq box36647_10_gram234_right_eq box36647_10_gram235_checked box36647_10_gram236_checked

private def box36647_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram233_right.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164615240525061a4654265216561949164))).map Grid.toRows)
private def box36647_10_gram237_run0 : Option (Grid 11) := box36647_10_gram237_run0Rows.map Grid.ofRows
private theorem box36647_10_gram237_run0_eq : (box36647_10_gram233_right.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164615240525061a4654265216561949164)) = box36647_10_gram237_run0 := by decide +kernel

private def box36647_10_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram237_run0.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164))).map Grid.toRows)
private def box36647_10_gram237_run8 : Option (Grid 11) := box36647_10_gram237_run8Rows.map Grid.ofRows
private theorem box36647_10_gram237_run8_eq : (box36647_10_gram237_run0.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164)) = box36647_10_gram237_run8 := by decide +kernel

private def box36647_10_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram237_run8.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a210a0989041a0849864))).map Grid.toRows)
private def box36647_10_gram237_run16 : Option (Grid 11) := box36647_10_gram237_run16Rows.map Grid.ofRows
private theorem box36647_10_gram237_run16_eq : (box36647_10_gram237_run8.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a210a0989041a0849864)) = box36647_10_gram237_run16 := by decide +kernel

private def box36647_10_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram237_run16.bind (run row36647Orientation.signs 4 0xa0515041a0215021))).map Grid.toRows)
private def box36647_10_gram237_run24 : Option (Grid 11) := box36647_10_gram237_run24Rows.map Grid.ofRows
private theorem box36647_10_gram237_run24_eq : (box36647_10_gram237_run16.bind (run row36647Orientation.signs 4 0xa0515041a0215021)) = box36647_10_gram237_run24 := by decide +kernel

private theorem box36647_10_gram237_run : box36647_10_gram233_right.bind (run row36647Orientation.signs 28 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164615240525061a4654265216561949164) = box36647_10_gram237_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164615240525061a4654265216561949164 box36647_10_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164 box36647_10_gram237_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa0515041a0215021402121a0a120a210a0989041a0849864 box36647_10_gram237_run16_eq (box36647_10_gram237_run24_eq)))

def box36647_10_gram237 : Tree 11 := .close 28 0xa0515041a0215021402121a0a120a210a0989041a0849864a0618061406186a48194a96498649164615240525061a4654265216561949164
private theorem box36647_10_gram237_checked : box36647_10_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram233_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram237_run (by decide +kernel)

def box36647_10_gram233 : Tree 11 := .split 3 0x605240515041 4 6 (-161370278254331) box36647_10_gram234 box36647_10_gram237
private theorem box36647_10_gram233_checked : box36647_10_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram232_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram233_run box36647_10_gram233_left_eq box36647_10_gram233_right_eq box36647_10_gram234_checked box36647_10_gram237_checked

private def box36647_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram232_right.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a964925491546152a465426586949864956464524251))).map Grid.toRows)
private def box36647_10_gram238_run0 : Option (Grid 11) := box36647_10_gram238_run0Rows.map Grid.ofRows
private theorem box36647_10_gram238_run0_eq : (box36647_10_gram232_right.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a964925491546152a465426586949864956464524251)) = box36647_10_gram238_run0 := by decide +kernel

private def box36647_10_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run0.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a96492549154))).map Grid.toRows)
private def box36647_10_gram238_run8 : Option (Grid 11) := box36647_10_gram238_run8Rows.map Grid.ofRows
private theorem box36647_10_gram238_run8_eq : (box36647_10_gram238_run0.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a96492549154)) = box36647_10_gram238_run8 := by decide +kernel

private def box36647_10_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run8.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a9985461542154))).map Grid.toRows)
private def box36647_10_gram238_run16 : Option (Grid 11) := box36647_10_gram238_run16Rows.map Grid.ofRows
private theorem box36647_10_gram238_run16_eq : (box36647_10_gram238_run8.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a9985461542154)) = box36647_10_gram238_run16 := by decide +kernel

private def box36647_10_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run16.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052))).map Grid.toRows)
private def box36647_10_gram238_run24 : Option (Grid 11) := box36647_10_gram238_run24Rows.map Grid.ofRows
private theorem box36647_10_gram238_run24_eq : (box36647_10_gram238_run16.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052)) = box36647_10_gram238_run24 := by decide +kernel

private def box36647_10_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run24.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061))).map Grid.toRows)
private def box36647_10_gram238_run32 : Option (Grid 11) := box36647_10_gram238_run32Rows.map Grid.ofRows
private theorem box36647_10_gram238_run32_eq : (box36647_10_gram238_run24.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061)) = box36647_10_gram238_run32 := by decide +kernel

private def box36647_10_gram238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run32.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a5))).map Grid.toRows)
private def box36647_10_gram238_run40 : Option (Grid 11) := box36647_10_gram238_run40Rows.map Grid.ofRows
private theorem box36647_10_gram238_run40_eq : (box36647_10_gram238_run32.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a5)) = box36647_10_gram238_run40 := by decide +kernel

private def box36647_10_gram238_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run40.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354))).map Grid.toRows)
private def box36647_10_gram238_run48 : Option (Grid 11) := box36647_10_gram238_run48Rows.map Grid.ofRows
private theorem box36647_10_gram238_run48_eq : (box36647_10_gram238_run40.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354)) = box36647_10_gram238_run48 := by decide +kernel

private def box36647_10_gram238_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run48.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254))).map Grid.toRows)
private def box36647_10_gram238_run56 : Option (Grid 11) := box36647_10_gram238_run56Rows.map Grid.ofRows
private theorem box36647_10_gram238_run56_eq : (box36647_10_gram238_run48.bind (run row36647Orientation.signs 8 0x42a882a686a5a284a4828542823032103254)) = box36647_10_gram238_run56 := by decide +kernel

private def box36647_10_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram238_run56.bind (run row36647Orientation.signs 1 0x42a8))).map Grid.toRows)
private def box36647_10_gram238_run64 : Option (Grid 11) := box36647_10_gram238_run64Rows.map Grid.ofRows
private theorem box36647_10_gram238_run64_eq : (box36647_10_gram238_run56.bind (run row36647Orientation.signs 1 0x42a8)) = box36647_10_gram238_run64 := by decide +kernel

private theorem box36647_10_gram238_run : box36647_10_gram232_right.bind (run row36647Orientation.signs 65 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a964925491546152a465426586949864956464524251) = box36647_10_gram238_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a964925491546152a465426586949864956464524251 box36647_10_gram238_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a96492549154 box36647_10_gram238_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a9985461542154 box36647_10_gram238_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052 box36647_10_gram238_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061 box36647_10_gram238_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a5 box36647_10_gram238_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354 box36647_10_gram238_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x42a882a686a5a284a4828542823032103254 box36647_10_gram238_run56_eq (box36647_10_gram238_run64_eq))))))))

def box36647_10_gram238 : Tree 11 := .close 65 0x42a882a686a5a284a4828542823032103254315443828210321082a9539798549354315480544382534282a9539785a686a598549354438285428210805453428061321081a6a16580658194916461526052506140515021312082a998546154215485a682a6216586a46194a964925491546152a465426586949864956464524251
private theorem box36647_10_gram238_checked : box36647_10_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram232_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram238_run (by decide +kernel)

def box36647_10_gram232 : Tree 11 := .split 9 0xa052506143a8a465a2654265216550626152 4 5 (11066392646450) box36647_10_gram233 box36647_10_gram238
private theorem box36647_10_gram232_checked : box36647_10_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram222_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram232_run box36647_10_gram232_left_eq box36647_10_gram232_right_eq box36647_10_gram233_checked box36647_10_gram238_checked

def box36647_10_gram222 : Tree 11 := .split 8 0x21a661949154615242a621a661949564 5 6 (123794306852360) box36647_10_gram223 box36647_10_gram232
theorem box36647_10_gram222_checked : box36647_10_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram202_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram222_run box36647_10_gram222_left_eq box36647_10_gram222_right_eq box36647_10_gram223_checked box36647_10_gram232_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
