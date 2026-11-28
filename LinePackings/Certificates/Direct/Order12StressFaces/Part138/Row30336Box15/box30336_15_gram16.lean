module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

/-! # Gram checks for row 30336 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram8_right.bind (run row30336Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box30336_15_gram16_run0 : Option (Grid 12) := box30336_15_gram16_run0Rows.map Grid.ofRows
private theorem box30336_15_gram16_run0_eq : (box30336_15_gram8_right.bind (run row30336Orientation.signs 1 0x71a4)) = box30336_15_gram16_run0 := by decide +kernel

private theorem box30336_15_gram16_run : box30336_15_gram8_right.bind (run row30336Orientation.signs 1 0x71a4) = box30336_15_gram16_run0 :=
  box30336_15_gram16_run0_eq

private def box30336_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram16_run0 0 0 7 8 (93977199178329) false).map Grid.toRows)
private def box30336_15_gram16_left : Option (Grid 12) := box30336_15_gram16_leftRows.map Grid.ofRows
private theorem box30336_15_gram16_left_eq : splitChild? row30336Orientation.signs box30336_15_gram16_run0 0 0 7 8 (93977199178329) false = box30336_15_gram16_left := by decide +kernel

private def box30336_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram16_run0 0 0 7 8 (93977199178329) true).map Grid.toRows)
private def box30336_15_gram16_right : Option (Grid 12) := box30336_15_gram16_rightRows.map Grid.ofRows
private theorem box30336_15_gram16_right_eq : splitChild? row30336Orientation.signs box30336_15_gram16_run0 0 0 7 8 (93977199178329) true = box30336_15_gram16_right := by decide +kernel

private theorem box30336_15_gram17_run : box30336_15_gram16_left.bind (run row30336Orientation.signs 0 0x0) = box30336_15_gram16_left :=
  run_from_zero row30336Orientation.signs 0 box30336_15_gram16_left

private def box30336_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram16_left 0 0 4 7 (-83293727974209) false).map Grid.toRows)
private def box30336_15_gram17_left : Option (Grid 12) := box30336_15_gram17_leftRows.map Grid.ofRows
private theorem box30336_15_gram17_left_eq : splitChild? row30336Orientation.signs box30336_15_gram16_left 0 0 4 7 (-83293727974209) false = box30336_15_gram17_left := by decide +kernel

private def box30336_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram16_left 0 0 4 7 (-83293727974209) true).map Grid.toRows)
private def box30336_15_gram17_right : Option (Grid 12) := box30336_15_gram17_rightRows.map Grid.ofRows
private theorem box30336_15_gram17_right_eq : splitChild? row30336Orientation.signs box30336_15_gram16_left 0 0 4 7 (-83293727974209) true = box30336_15_gram17_right := by decide +kernel

private def box30336_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram17_left.bind (run row30336Orientation.signs 9 0xa17498a7648771b491a471a4ba94a974a874))).map Grid.toRows)
private def box30336_15_gram18_run0 : Option (Grid 12) := box30336_15_gram18_run0Rows.map Grid.ofRows
private theorem box30336_15_gram18_run0_eq : (box30336_15_gram17_left.bind (run row30336Orientation.signs 9 0xa17498a7648771b491a471a4ba94a974a874)) = box30336_15_gram18_run0 := by decide +kernel

private theorem box30336_15_gram18_run : box30336_15_gram17_left.bind (run row30336Orientation.signs 9 0xa17498a7648771b491a471a4ba94a974a874) = box30336_15_gram18_run0 :=
  box30336_15_gram18_run0_eq

private def box30336_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram18_run0 0 0 7 8 (83293727974208) false).map Grid.toRows)
private def box30336_15_gram18_left : Option (Grid 12) := box30336_15_gram18_leftRows.map Grid.ofRows
private theorem box30336_15_gram18_left_eq : splitChild? row30336Orientation.signs box30336_15_gram18_run0 0 0 7 8 (83293727974208) false = box30336_15_gram18_left := by decide +kernel

private def box30336_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram18_run0 0 0 7 8 (83293727974208) true).map Grid.toRows)
private def box30336_15_gram18_right : Option (Grid 12) := box30336_15_gram18_rightRows.map Grid.ofRows
private theorem box30336_15_gram18_right_eq : splitChild? row30336Orientation.signs box30336_15_gram18_run0 0 0 7 8 (83293727974208) true = box30336_15_gram18_right := by decide +kernel

private def box30336_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram18_left.bind (run row30336Orientation.signs 32 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8219882964296928692a382a3321021a88296a174817492a382a3321021a831b782a6b1a571b4a6946498a3b793b7b9a7ba87a687b487b3879387a87498748174))).map Grid.toRows)
private def box30336_15_gram19_run0 : Option (Grid 12) := box30336_15_gram19_run0Rows.map Grid.ofRows
private theorem box30336_15_gram19_run0_eq : (box30336_15_gram18_left.bind (run row30336Orientation.signs 32 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8219882964296928692a382a3321021a88296a174817492a382a3321021a831b782a6b1a571b4a6946498a3b793b7b9a7ba87a687b487b3879387a87498748174)) = box30336_15_gram19_run0 := by decide +kernel

private def box30336_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram19_run0.bind (run row30336Orientation.signs 19 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8))).map Grid.toRows)
private def box30336_15_gram19_run32 : Option (Grid 12) := box30336_15_gram19_run32Rows.map Grid.ofRows
private theorem box30336_15_gram19_run32_eq : (box30336_15_gram19_run0.bind (run row30336Orientation.signs 19 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8)) = box30336_15_gram19_run32 := by decide +kernel

private theorem box30336_15_gram19_run : box30336_15_gram18_left.bind (run row30336Orientation.signs 51 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8219882964296928692a382a3321021a88296a174817492a382a3321021a831b782a6b1a571b4a6946498a3b793b7b9a7ba87a687b487b3879387a87498748174) = box30336_15_gram19_run32 :=
  run_from_eq row30336Orientation.signs 32 19 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8219882964296928692a382a3321021a88296a174817492a382a3321021a831b782a6b1a571b4a6946498a3b793b7b9a7ba87a687b487b3879387a87498748174 box30336_15_gram19_run0_eq (box30336_15_gram19_run32_eq)

def box30336_15_gram19 : Tree 12 := .close 51 0x32a99286a2b582a3b2912130321032a882969286217492a382a3728342712130321072a832a8219882964296928692a382a3321021a88296a174817492a382a3321021a831b782a6b1a571b4a6946498a3b793b7b9a7ba87a687b487b3879387a87498748174
private theorem box30336_15_gram19_checked : box30336_15_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram19_run (by decide +kernel)

private def box30336_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram18_right.bind (run row30336Orientation.signs 10 0x72a882a6b1a571b4ba87a687b4876487b387a874))).map Grid.toRows)
private def box30336_15_gram20_run0 : Option (Grid 12) := box30336_15_gram20_run0Rows.map Grid.ofRows
private theorem box30336_15_gram20_run0_eq : (box30336_15_gram18_right.bind (run row30336Orientation.signs 10 0x72a882a6b1a571b4ba87a687b4876487b387a874)) = box30336_15_gram20_run0 := by decide +kernel

private theorem box30336_15_gram20_run : box30336_15_gram18_right.bind (run row30336Orientation.signs 10 0x72a882a6b1a571b4ba87a687b4876487b387a874) = box30336_15_gram20_run0 :=
  box30336_15_gram20_run0_eq

private def box30336_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram20_run0 0 0 4 7 (-88635463576270) false).map Grid.toRows)
private def box30336_15_gram20_left : Option (Grid 12) := box30336_15_gram20_leftRows.map Grid.ofRows
private theorem box30336_15_gram20_left_eq : splitChild? row30336Orientation.signs box30336_15_gram20_run0 0 0 4 7 (-88635463576270) false = box30336_15_gram20_left := by decide +kernel

private def box30336_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram20_run0 0 0 4 7 (-88635463576270) true).map Grid.toRows)
private def box30336_15_gram20_right : Option (Grid 12) := box30336_15_gram20_rightRows.map Grid.ofRows
private theorem box30336_15_gram20_right_eq : splitChild? row30336Orientation.signs box30336_15_gram20_run0 0 0 4 7 (-88635463576270) true = box30336_15_gram20_right := by decide +kernel

private def box30336_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram20_left.bind (run row30336Orientation.signs 32 0x21a521747283a2633210429621969286a6946184817482a3617276912130321063b892a872a832a8b6986498a3b731b7b9a7b6a7ba876487618782a6217671b491a471a4a69476946184a974a87498748174))).map Grid.toRows)
private def box30336_15_gram21_run0 : Option (Grid 12) := box30336_15_gram21_run0Rows.map Grid.ofRows
private theorem box30336_15_gram21_run0_eq : (box30336_15_gram20_left.bind (run row30336Orientation.signs 32 0x21a521747283a2633210429621969286a6946184817482a3617276912130321063b892a872a832a8b6986498a3b731b7b9a7b6a7ba876487618782a6217671b491a471a4a69476946184a974a87498748174)) = box30336_15_gram21_run0 := by decide +kernel

private def box30336_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram21_run0.bind (run row30336Orientation.signs 9 0x21a521747283a2633210429621969286a694))).map Grid.toRows)
private def box30336_15_gram21_run32 : Option (Grid 12) := box30336_15_gram21_run32Rows.map Grid.ofRows
private theorem box30336_15_gram21_run32_eq : (box30336_15_gram21_run0.bind (run row30336Orientation.signs 9 0x21a521747283a2633210429621969286a694)) = box30336_15_gram21_run32 := by decide +kernel

private theorem box30336_15_gram21_run : box30336_15_gram20_left.bind (run row30336Orientation.signs 41 0x21a521747283a2633210429621969286a6946184817482a3617276912130321063b892a872a832a8b6986498a3b731b7b9a7b6a7ba876487618782a6217671b491a471a4a69476946184a974a87498748174) = box30336_15_gram21_run32 :=
  run_from_eq row30336Orientation.signs 32 9 0x21a521747283a2633210429621969286a6946184817482a3617276912130321063b892a872a832a8b6986498a3b731b7b9a7b6a7ba876487618782a6217671b491a471a4a69476946184a974a87498748174 box30336_15_gram21_run0_eq (box30336_15_gram21_run32_eq)

def box30336_15_gram21 : Tree 12 := .close 41 0x21a521747283a2633210429621969286a6946184817482a3617276912130321063b892a872a832a8b6986498a3b731b7b9a7b6a7ba876487618782a6217671b491a471a4a69476946184a974a87498748174
private theorem box30336_15_gram21_checked : box30336_15_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram21_run (by decide +kernel)

private def box30336_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram20_right.bind (run row30336Orientation.signs 32 0x81738172716272912130312072a832a82198a3b731b782a69286b1a57694ba74617492a382a3a632321063b876a821a8b698a6986498a3b731b7b9a7b6a7ba87b487938782a691a471a4a6947694a974a8749874a1748174))).map Grid.toRows)
private def box30336_15_gram22_run0 : Option (Grid 12) := box30336_15_gram22_run0Rows.map Grid.ofRows
private theorem box30336_15_gram22_run0_eq : (box30336_15_gram20_right.bind (run row30336Orientation.signs 32 0x81738172716272912130312072a832a82198a3b731b782a69286b1a57694ba74617492a382a3a632321063b876a821a8b698a6986498a3b731b7b9a7b6a7ba87b487938782a691a471a4a6947694a974a8749874a1748174)) = box30336_15_gram22_run0 := by decide +kernel

private def box30336_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram22_run0.bind (run row30336Orientation.signs 12 0x81738172716272912130312072a832a82198a3b731b782a6))).map Grid.toRows)
private def box30336_15_gram22_run32 : Option (Grid 12) := box30336_15_gram22_run32Rows.map Grid.ofRows
private theorem box30336_15_gram22_run32_eq : (box30336_15_gram22_run0.bind (run row30336Orientation.signs 12 0x81738172716272912130312072a832a82198a3b731b782a6)) = box30336_15_gram22_run32 := by decide +kernel

private theorem box30336_15_gram22_run : box30336_15_gram20_right.bind (run row30336Orientation.signs 44 0x81738172716272912130312072a832a82198a3b731b782a69286b1a57694ba74617492a382a3a632321063b876a821a8b698a6986498a3b731b7b9a7b6a7ba87b487938782a691a471a4a6947694a974a8749874a1748174) = box30336_15_gram22_run32 :=
  run_from_eq row30336Orientation.signs 32 12 0x81738172716272912130312072a832a82198a3b731b782a69286b1a57694ba74617492a382a3a632321063b876a821a8b698a6986498a3b731b7b9a7b6a7ba87b487938782a691a471a4a6947694a974a8749874a1748174 box30336_15_gram22_run0_eq (box30336_15_gram22_run32_eq)

def box30336_15_gram22 : Tree 12 := .close 44 0x81738172716272912130312072a832a82198a3b731b782a69286b1a57694ba74617492a382a3a632321063b876a821a8b698a6986498a3b731b7b9a7b6a7ba87b487938782a691a471a4a6947694a974a8749874a1748174
private theorem box30336_15_gram22_checked : box30336_15_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram22_run (by decide +kernel)

def box30336_15_gram20 : Tree 12 := .split 10 0x72a882a6b1a571b4ba87a687b4876487b387a874 4 7 (-88635463576270) box30336_15_gram21 box30336_15_gram22
private theorem box30336_15_gram20_checked : box30336_15_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram20_run box30336_15_gram20_left_eq box30336_15_gram20_right_eq box30336_15_gram21_checked box30336_15_gram22_checked

def box30336_15_gram18 : Tree 12 := .split 9 0xa17498a7648771b491a471a4ba94a974a874 7 8 (83293727974208) box30336_15_gram19 box30336_15_gram20
private theorem box30336_15_gram18_checked : box30336_15_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram18_run box30336_15_gram18_left_eq box30336_15_gram18_right_eq box30336_15_gram19_checked box30336_15_gram20_checked

private def box30336_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram17_right.bind (run row30336Orientation.signs 10 0xa17471b498a7b48771a4ba948194a974a8749874))).map Grid.toRows)
private def box30336_15_gram23_run0 : Option (Grid 12) := box30336_15_gram23_run0Rows.map Grid.ofRows
private theorem box30336_15_gram23_run0_eq : (box30336_15_gram17_right.bind (run row30336Orientation.signs 10 0xa17471b498a7b48771a4ba948194a974a8749874)) = box30336_15_gram23_run0 := by decide +kernel

private theorem box30336_15_gram23_run : box30336_15_gram17_right.bind (run row30336Orientation.signs 10 0xa17471b498a7b48771a4ba948194a974a8749874) = box30336_15_gram23_run0 :=
  box30336_15_gram23_run0_eq

private def box30336_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram23_run0 0 0 7 8 (83293727974208) false).map Grid.toRows)
private def box30336_15_gram23_left : Option (Grid 12) := box30336_15_gram23_leftRows.map Grid.ofRows
private theorem box30336_15_gram23_left_eq : splitChild? row30336Orientation.signs box30336_15_gram23_run0 0 0 7 8 (83293727974208) false = box30336_15_gram23_left := by decide +kernel

private def box30336_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram23_run0 0 0 7 8 (83293727974208) true).map Grid.toRows)
private def box30336_15_gram23_right : Option (Grid 12) := box30336_15_gram23_rightRows.map Grid.ofRows
private theorem box30336_15_gram23_right_eq : splitChild? row30336Orientation.signs box30336_15_gram23_run0 0 0 7 8 (83293727974208) true = box30336_15_gram23_right := by decide +kernel

private def box30336_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram23_left.bind (run row30336Orientation.signs 32 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296928692a382a32130321032a821a88296a174817492a382a3321021a831b782a6b1a591b471b4a6946498a3b7b9a7ba87a687b487b38793874387a89498748174))).map Grid.toRows)
private def box30336_15_gram24_run0 : Option (Grid 12) := box30336_15_gram24_run0Rows.map Grid.ofRows
private theorem box30336_15_gram24_run0_eq : (box30336_15_gram23_left.bind (run row30336Orientation.signs 32 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296928692a382a32130321032a821a88296a174817492a382a3321021a831b782a6b1a591b471b4a6946498a3b7b9a7ba87a687b487b38793874387a89498748174)) = box30336_15_gram24_run0 := by decide +kernel

private def box30336_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram24_run0.bind (run row30336Orientation.signs 26 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296))).map Grid.toRows)
private def box30336_15_gram24_run32 : Option (Grid 12) := box30336_15_gram24_run32Rows.map Grid.ofRows
private theorem box30336_15_gram24_run32_eq : (box30336_15_gram24_run0.bind (run row30336Orientation.signs 26 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296)) = box30336_15_gram24_run32 := by decide +kernel

private theorem box30336_15_gram24_run : box30336_15_gram23_left.bind (run row30336Orientation.signs 58 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296928692a382a32130321032a821a88296a174817492a382a3321021a831b782a6b1a591b471b4a6946498a3b7b9a7ba87a687b487b38793874387a89498748174) = box30336_15_gram24_run32 :=
  run_from_eq row30336Orientation.signs 32 26 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296928692a382a32130321032a821a88296a174817492a382a3321021a831b782a6b1a591b471b4a6946498a3b7b9a7ba87a687b487b38793874387a89498748174 box30336_15_gram24_run0_eq (box30336_15_gram24_run32_eq)

def box30336_15_gram24 : Tree 12 := .close 58 0x714271327291329142312130312072a832a8829642969286a2b5217492a382a37283b29142712130321072a832a8219882964296928692a382a32130321032a821a88296a174817492a382a3321021a831b782a6b1a591b471b4a6946498a3b7b9a7ba87a687b487b38793874387a89498748174
private theorem box30336_15_gram24_checked : box30336_15_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram24_run (by decide +kernel)

private def box30336_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram23_right.bind (run row30336Orientation.signs 7 0x82a671b4a698b487b387a8749874))).map Grid.toRows)
private def box30336_15_gram25_run0 : Option (Grid 12) := box30336_15_gram25_run0Rows.map Grid.ofRows
private theorem box30336_15_gram25_run0_eq : (box30336_15_gram23_right.bind (run row30336Orientation.signs 7 0x82a671b4a698b487b387a8749874)) = box30336_15_gram25_run0 := by decide +kernel

private theorem box30336_15_gram25_run : box30336_15_gram23_right.bind (run row30336Orientation.signs 7 0x82a671b4a698b487b387a8749874) = box30336_15_gram25_run0 :=
  box30336_15_gram25_run0_eq

private def box30336_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram25_run0 0 0 4 7 (-77951992372148) false).map Grid.toRows)
private def box30336_15_gram25_left : Option (Grid 12) := box30336_15_gram25_leftRows.map Grid.ofRows
private theorem box30336_15_gram25_left_eq : splitChild? row30336Orientation.signs box30336_15_gram25_run0 0 0 4 7 (-77951992372148) false = box30336_15_gram25_left := by decide +kernel

private def box30336_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram25_run0 0 0 4 7 (-77951992372148) true).map Grid.toRows)
private def box30336_15_gram25_right : Option (Grid 12) := box30336_15_gram25_rightRows.map Grid.ofRows
private theorem box30336_15_gram25_right_eq : splitChild? row30336Orientation.signs box30336_15_gram25_run0 0 0 4 7 (-77951992372148) true = box30336_15_gram25_right := by decide +kernel

private def box30336_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram25_left.bind (run row30336Orientation.signs 32 0x61848174718381738172617271627142769172912130312072a832a821988296429692868174617492a382a3617242712130321093a872a832a821a8a3b731b782a64276b1a571b47694ba74a17481746174a6986498b487938771b471a4a974a8749874))).map Grid.toRows)
private def box30336_15_gram26_run0 : Option (Grid 12) := box30336_15_gram26_run0Rows.map Grid.ofRows
private theorem box30336_15_gram26_run0_eq : (box30336_15_gram25_left.bind (run row30336Orientation.signs 32 0x61848174718381738172617271627142769172912130312072a832a821988296429692868174617492a382a3617242712130321093a872a832a821a8a3b731b782a64276b1a571b47694ba74a17481746174a6986498b487938771b471a4a974a8749874)) = box30336_15_gram26_run0 := by decide +kernel

private def box30336_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram26_run0.bind (run row30336Orientation.signs 18 0x61848174718381738172617271627142769172912130312072a832a82198829642969286))).map Grid.toRows)
private def box30336_15_gram26_run32 : Option (Grid 12) := box30336_15_gram26_run32Rows.map Grid.ofRows
private theorem box30336_15_gram26_run32_eq : (box30336_15_gram26_run0.bind (run row30336Orientation.signs 18 0x61848174718381738172617271627142769172912130312072a832a82198829642969286)) = box30336_15_gram26_run32 := by decide +kernel

private theorem box30336_15_gram26_run : box30336_15_gram25_left.bind (run row30336Orientation.signs 50 0x61848174718381738172617271627142769172912130312072a832a821988296429692868174617492a382a3617242712130321093a872a832a821a8a3b731b782a64276b1a571b47694ba74a17481746174a6986498b487938771b471a4a974a8749874) = box30336_15_gram26_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x61848174718381738172617271627142769172912130312072a832a821988296429692868174617492a382a3617242712130321093a872a832a821a8a3b731b782a64276b1a571b47694ba74a17481746174a6986498b487938771b471a4a974a8749874 box30336_15_gram26_run0_eq (box30336_15_gram26_run32_eq)

def box30336_15_gram26 : Tree 12 := .close 50 0x61848174718381738172617271627142769172912130312072a832a821988296429692868174617492a382a3617242712130321093a872a832a821a8a3b731b782a64276b1a571b47694ba74a17481746174a6986498b487938771b471a4a974a8749874
private theorem box30336_15_gram26_checked : box30336_15_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram26_run (by decide +kernel)

private def box30336_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram25_right.bind (run row30336Orientation.signs 32 0x42a992a8a298829642969286a2b59284b27482a3728342712130321072a832a821a8a3b731b782a642969286b1a571b4a694ba7492a382a3321021a86498a3b731b7b4879387b1a57194ba74a974a8749874a1748174))).map Grid.toRows)
private def box30336_15_gram27_run0 : Option (Grid 12) := box30336_15_gram27_run0Rows.map Grid.ofRows
private theorem box30336_15_gram27_run0_eq : (box30336_15_gram25_right.bind (run row30336Orientation.signs 32 0x42a992a8a298829642969286a2b59284b27482a3728342712130321072a832a821a8a3b731b782a642969286b1a571b4a694ba7492a382a3321021a86498a3b731b7b4879387b1a57194ba74a974a8749874a1748174)) = box30336_15_gram27_run0 := by decide +kernel

private def box30336_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram27_run0.bind (run row30336Orientation.signs 11 0x42a992a8a298829642969286a2b59284b27482a37283))).map Grid.toRows)
private def box30336_15_gram27_run32 : Option (Grid 12) := box30336_15_gram27_run32Rows.map Grid.ofRows
private theorem box30336_15_gram27_run32_eq : (box30336_15_gram27_run0.bind (run row30336Orientation.signs 11 0x42a992a8a298829642969286a2b59284b27482a37283)) = box30336_15_gram27_run32 := by decide +kernel

private theorem box30336_15_gram27_run : box30336_15_gram25_right.bind (run row30336Orientation.signs 43 0x42a992a8a298829642969286a2b59284b27482a3728342712130321072a832a821a8a3b731b782a642969286b1a571b4a694ba7492a382a3321021a86498a3b731b7b4879387b1a57194ba74a974a8749874a1748174) = box30336_15_gram27_run32 :=
  run_from_eq row30336Orientation.signs 32 11 0x42a992a8a298829642969286a2b59284b27482a3728342712130321072a832a821a8a3b731b782a642969286b1a571b4a694ba7492a382a3321021a86498a3b731b7b4879387b1a57194ba74a974a8749874a1748174 box30336_15_gram27_run0_eq (box30336_15_gram27_run32_eq)

def box30336_15_gram27 : Tree 12 := .close 43 0x42a992a8a298829642969286a2b59284b27482a3728342712130321072a832a821a8a3b731b782a642969286b1a571b4a694ba7492a382a3321021a86498a3b731b7b4879387b1a57194ba74a974a8749874a1748174
private theorem box30336_15_gram27_checked : box30336_15_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram27_run (by decide +kernel)

def box30336_15_gram25 : Tree 12 := .split 7 0x82a671b4a698b487b387a8749874 4 7 (-77951992372148) box30336_15_gram26 box30336_15_gram27
private theorem box30336_15_gram25_checked : box30336_15_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram25_run box30336_15_gram25_left_eq box30336_15_gram25_right_eq box30336_15_gram26_checked box30336_15_gram27_checked

def box30336_15_gram23 : Tree 12 := .split 10 0xa17471b498a7b48771a4ba948194a974a8749874 7 8 (83293727974208) box30336_15_gram24 box30336_15_gram25
private theorem box30336_15_gram23_checked : box30336_15_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram23_run box30336_15_gram23_left_eq box30336_15_gram23_right_eq box30336_15_gram24_checked box30336_15_gram25_checked

def box30336_15_gram17 : Tree 12 := .split 0 0x0 4 7 (-83293727974209) box30336_15_gram18 box30336_15_gram23
private theorem box30336_15_gram17_checked : box30336_15_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram17_run box30336_15_gram17_left_eq box30336_15_gram17_right_eq box30336_15_gram18_checked box30336_15_gram23_checked

private def box30336_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram16_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487))).map Grid.toRows)
private def box30336_15_gram28_run0 : Option (Grid 12) := box30336_15_gram28_run0Rows.map Grid.ofRows
private theorem box30336_15_gram28_run0_eq : (box30336_15_gram16_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487)) = box30336_15_gram28_run0 := by decide +kernel

private theorem box30336_15_gram28_run : box30336_15_gram16_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487) = box30336_15_gram28_run0 :=
  box30336_15_gram28_run0_eq

private def box30336_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram28_run0 0 0 4 7 (-83293727974209) false).map Grid.toRows)
private def box30336_15_gram28_left : Option (Grid 12) := box30336_15_gram28_leftRows.map Grid.ofRows
private theorem box30336_15_gram28_left_eq : splitChild? row30336Orientation.signs box30336_15_gram28_run0 0 0 4 7 (-83293727974209) false = box30336_15_gram28_left := by decide +kernel

private def box30336_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram28_run0 0 0 4 7 (-83293727974209) true).map Grid.toRows)
private def box30336_15_gram28_right : Option (Grid 12) := box30336_15_gram28_rightRows.map Grid.ofRows
private theorem box30336_15_gram28_right_eq : splitChild? row30336Orientation.signs box30336_15_gram28_run0 0 0 4 7 (-83293727974209) true = box30336_15_gram28_right := by decide +kernel

private def box30336_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram28_left.bind (run row30336Orientation.signs 14 0xb1a571b4a6947694ba746174b471648771b471a4ba947694a974b471))).map Grid.toRows)
private def box30336_15_gram29_run0 : Option (Grid 12) := box30336_15_gram29_run0Rows.map Grid.ofRows
private theorem box30336_15_gram29_run0_eq : (box30336_15_gram28_left.bind (run row30336Orientation.signs 14 0xb1a571b4a6947694ba746174b471648771b471a4ba947694a974b471)) = box30336_15_gram29_run0 := by decide +kernel

private theorem box30336_15_gram29_run : box30336_15_gram28_left.bind (run row30336Orientation.signs 14 0xb1a571b4a6947694ba746174b471648771b471a4ba947694a974b471) = box30336_15_gram29_run0 :=
  box30336_15_gram29_run0_eq

private def box30336_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram29_run0 0 0 7 8 (104660670382450) false).map Grid.toRows)
private def box30336_15_gram29_left : Option (Grid 12) := box30336_15_gram29_leftRows.map Grid.ofRows
private theorem box30336_15_gram29_left_eq : splitChild? row30336Orientation.signs box30336_15_gram29_run0 0 0 7 8 (104660670382450) false = box30336_15_gram29_left := by decide +kernel

private def box30336_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram29_run0 0 0 7 8 (104660670382450) true).map Grid.toRows)
private def box30336_15_gram29_right : Option (Grid 12) := box30336_15_gram29_rightRows.map Grid.ofRows
private theorem box30336_15_gram29_right_eq : splitChild? row30336Orientation.signs box30336_15_gram29_run0 0 0 7 8 (104660670382450) true = box30336_15_gram29_right := by decide +kernel

private def box30336_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram29_left.bind (run row30336Orientation.signs 11 0x726363b8b691b671b471b9a7b1a5a1746174ba87b387))).map Grid.toRows)
private def box30336_15_gram30_run0 : Option (Grid 12) := box30336_15_gram30_run0Rows.map Grid.ofRows
private theorem box30336_15_gram30_run0_eq : (box30336_15_gram29_left.bind (run row30336Orientation.signs 11 0x726363b8b691b671b471b9a7b1a5a1746174ba87b387)) = box30336_15_gram30_run0 := by decide +kernel

private theorem box30336_15_gram30_run : box30336_15_gram29_left.bind (run row30336Orientation.signs 11 0x726363b8b691b671b471b9a7b1a5a1746174ba87b387) = box30336_15_gram30_run0 :=
  box30336_15_gram30_run0_eq

private def box30336_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram30_run0 0 0 4 7 (-88635463576270) false).map Grid.toRows)
private def box30336_15_gram30_left : Option (Grid 12) := box30336_15_gram30_leftRows.map Grid.ofRows
private theorem box30336_15_gram30_left_eq : splitChild? row30336Orientation.signs box30336_15_gram30_run0 0 0 4 7 (-88635463576270) false = box30336_15_gram30_left := by decide +kernel

private def box30336_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram30_run0 0 0 4 7 (-88635463576270) true).map Grid.toRows)
private def box30336_15_gram30_right : Option (Grid 12) := box30336_15_gram30_rightRows.map Grid.ofRows
private theorem box30336_15_gram30_right_eq : splitChild? row30336Orientation.signs box30336_15_gram30_run0 0 0 4 7 (-88635463576270) true = box30336_15_gram30_right := by decide +kernel

private def box30336_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram30_left.bind (run row30336Orientation.signs 29 0x7621213072a632a62176a694769461848174617472837263321063b8a3b731b7b6a7648782a62176b1a571b471a4a6947694ba74a9746174b471))).map Grid.toRows)
private def box30336_15_gram31_run0 : Option (Grid 12) := box30336_15_gram31_run0Rows.map Grid.ofRows
private theorem box30336_15_gram31_run0_eq : (box30336_15_gram30_left.bind (run row30336Orientation.signs 29 0x7621213072a632a62176a694769461848174617472837263321063b8a3b731b7b6a7648782a62176b1a571b471a4a6947694ba74a9746174b471)) = box30336_15_gram31_run0 := by decide +kernel

private theorem box30336_15_gram31_run : box30336_15_gram30_left.bind (run row30336Orientation.signs 29 0x7621213072a632a62176a694769461848174617472837263321063b8a3b731b7b6a7648782a62176b1a571b471a4a6947694ba74a9746174b471) = box30336_15_gram31_run0 :=
  box30336_15_gram31_run0_eq

def box30336_15_gram31 : Tree 12 := .close 29 0x7621213072a632a62176a694769461848174617472837263321063b8a3b731b7b6a7648782a62176b1a571b471a4a6947694ba74a9746174b471
private theorem box30336_15_gram31_checked : box30336_15_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram31_run (by decide +kernel)

private def box30336_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram30_right.bind (run row30336Orientation.signs 32 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632321063b8a8b7a3b731b7b6a72176b1a571b46184ba74817472837263a632321063b8a3b731b7b6a7b48782a62176b1a571a4a69476946184ba74a97481746174))).map Grid.toRows)
private def box30336_15_gram32_run0 : Option (Grid 12) := box30336_15_gram32_run0Rows.map Grid.ofRows
private theorem box30336_15_gram32_run0_eq : (box30336_15_gram30_right.bind (run row30336Orientation.signs 32 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632321063b8a8b7a3b731b7b6a72176b1a571b46184ba74817472837263a632321063b8a3b731b7b6a7b48782a62176b1a571a4a69476946184ba74a97481746174)) = box30336_15_gram32_run0 := by decide +kernel

private def box30336_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram32_run0.bind (run row30336Orientation.signs 20 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632))).map Grid.toRows)
private def box30336_15_gram32_run32 : Option (Grid 12) := box30336_15_gram32_run32Rows.map Grid.ofRows
private theorem box30336_15_gram32_run32_eq : (box30336_15_gram32_run0.bind (run row30336Orientation.signs 20 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632)) = box30336_15_gram32_run32 := by decide +kernel

private theorem box30336_15_gram32_run : box30336_15_gram30_right.bind (run row30336Orientation.signs 52 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632321063b8a8b7a3b731b7b6a72176b1a571b46184ba74817472837263a632321063b8a3b731b7b6a7b48782a62176b1a571a4a69476946184ba74a97481746174) = box30336_15_gram32_run32 :=
  run_from_eq row30336Orientation.signs 32 20 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632321063b8a8b7a3b731b7b6a72176b1a571b46184ba74817472837263a632321063b8a3b731b7b6a7b48782a62176b1a571a4a69476946184ba74a97481746174 box30336_15_gram32_run0_eq (box30336_15_gram32_run32_eq)

def box30336_15_gram32 : Tree 12 := .close 52 0x716276327261762121303120321072a832a8a3b7ba8782a62176a2b5a8746174b2a37283a263a632321063b8a8b7a3b731b7b6a72176b1a571b46184ba74817472837263a632321063b8a3b731b7b6a7b48782a62176b1a571a4a69476946184ba74a97481746174
private theorem box30336_15_gram32_checked : box30336_15_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram32_run (by decide +kernel)

def box30336_15_gram30 : Tree 12 := .split 11 0x726363b8b691b671b471b9a7b1a5a1746174ba87b387 4 7 (-88635463576270) box30336_15_gram31 box30336_15_gram32
private theorem box30336_15_gram30_checked : box30336_15_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram30_run box30336_15_gram30_left_eq box30336_15_gram30_right_eq box30336_15_gram31_checked box30336_15_gram32_checked

private def box30336_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram29_right.bind (run row30336Orientation.signs 30 0x432121303120321032a6437642762176a2b5a69476946184b2a342a3a2637263321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174))).map Grid.toRows)
private def box30336_15_gram33_run0 : Option (Grid 12) := box30336_15_gram33_run0Rows.map Grid.ofRows
private theorem box30336_15_gram33_run0_eq : (box30336_15_gram29_right.bind (run row30336Orientation.signs 30 0x432121303120321032a6437642762176a2b5a69476946184b2a342a3a2637263321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174)) = box30336_15_gram33_run0 := by decide +kernel

private theorem box30336_15_gram33_run : box30336_15_gram29_right.bind (run row30336Orientation.signs 30 0x432121303120321032a6437642762176a2b5a69476946184b2a342a3a2637263321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174) = box30336_15_gram33_run0 :=
  box30336_15_gram33_run0_eq

def box30336_15_gram33 : Tree 12 := .close 30 0x432121303120321032a6437642762176a2b5a69476946184b2a342a3a2637263321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174
private theorem box30336_15_gram33_checked : box30336_15_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram33_run (by decide +kernel)

def box30336_15_gram29 : Tree 12 := .split 14 0xb1a571b4a6947694ba746174b471648771b471a4ba947694a974b471 7 8 (104660670382450) box30336_15_gram30 box30336_15_gram33
private theorem box30336_15_gram29_checked : box30336_15_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram29_run box30336_15_gram29_left_eq box30336_15_gram29_right_eq box30336_15_gram30_checked box30336_15_gram33_checked

private def box30336_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram28_right.bind (run row30336Orientation.signs 3 0xba946184a974))).map Grid.toRows)
private def box30336_15_gram34_run0 : Option (Grid 12) := box30336_15_gram34_run0Rows.map Grid.ofRows
private theorem box30336_15_gram34_run0_eq : (box30336_15_gram28_right.bind (run row30336Orientation.signs 3 0xba946184a974)) = box30336_15_gram34_run0 := by decide +kernel

private theorem box30336_15_gram34_run : box30336_15_gram28_right.bind (run row30336Orientation.signs 3 0xba946184a974) = box30336_15_gram34_run0 :=
  box30336_15_gram34_run0_eq

private def box30336_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram34_run0 0 0 7 8 (104660670382450) false).map Grid.toRows)
private def box30336_15_gram34_left : Option (Grid 12) := box30336_15_gram34_leftRows.map Grid.ofRows
private theorem box30336_15_gram34_left_eq : splitChild? row30336Orientation.signs box30336_15_gram34_run0 0 0 7 8 (104660670382450) false = box30336_15_gram34_left := by decide +kernel

private def box30336_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram34_run0 0 0 7 8 (104660670382450) true).map Grid.toRows)
private def box30336_15_gram34_right : Option (Grid 12) := box30336_15_gram34_rightRows.map Grid.ofRows
private theorem box30336_15_gram34_right_eq : splitChild? row30336Orientation.signs box30336_15_gram34_run0 0 0 7 8 (104660670382450) true = box30336_15_gram34_right := by decide +kernel

private def box30336_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram34_left.bind (run row30336Orientation.signs 11 0xb1a571b476a872a843b798a7ba87b487b38782a6a874))).map Grid.toRows)
private def box30336_15_gram35_run0 : Option (Grid 12) := box30336_15_gram35_run0Rows.map Grid.ofRows
private theorem box30336_15_gram35_run0_eq : (box30336_15_gram34_left.bind (run row30336Orientation.signs 11 0xb1a571b476a872a843b798a7ba87b487b38782a6a874)) = box30336_15_gram35_run0 := by decide +kernel

private theorem box30336_15_gram35_run : box30336_15_gram34_left.bind (run row30336Orientation.signs 11 0xb1a571b476a872a843b798a7ba87b487b38782a6a874) = box30336_15_gram35_run0 :=
  box30336_15_gram35_run0_eq

private def box30336_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram35_run0 0 0 4 7 (-77951992372148) false).map Grid.toRows)
private def box30336_15_gram35_left : Option (Grid 12) := box30336_15_gram35_leftRows.map Grid.ofRows
private theorem box30336_15_gram35_left_eq : splitChild? row30336Orientation.signs box30336_15_gram35_run0 0 0 4 7 (-77951992372148) false = box30336_15_gram35_left := by decide +kernel

private def box30336_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram35_run0 0 0 4 7 (-77951992372148) true).map Grid.toRows)
private def box30336_15_gram35_right : Option (Grid 12) := box30336_15_gram35_rightRows.map Grid.ofRows
private theorem box30336_15_gram35_right_eq : splitChild? row30336Orientation.signs box30336_15_gram35_run0 0 0 4 7 (-77951992372148) true = box30336_15_gram35_right := by decide +kernel

private def box30336_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram35_left.bind (run row30336Orientation.signs 32 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a6429692862176b1a571b4a694769461848174617492a382a372a3321072a8b698a3b793b731b7b9a7b6a7ba87b487648793874387217671b471a47694a87498746174))).map Grid.toRows)
private def box30336_15_gram36_run0 : Option (Grid 12) := box30336_15_gram36_run0Rows.map Grid.ofRows
private theorem box30336_15_gram36_run0_eq : (box30336_15_gram35_left.bind (run row30336Orientation.signs 32 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a6429692862176b1a571b4a694769461848174617492a382a372a3321072a8b698a3b793b731b7b9a7b6a7ba87b487648793874387217671b471a47694a87498746174)) = box30336_15_gram36_run0 := by decide +kernel

private def box30336_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram36_run0.bind (run row30336Orientation.signs 18 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a64296))).map Grid.toRows)
private def box30336_15_gram36_run32 : Option (Grid 12) := box30336_15_gram36_run32Rows.map Grid.ofRows
private theorem box30336_15_gram36_run32_eq : (box30336_15_gram36_run0.bind (run row30336Orientation.signs 18 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a64296)) = box30336_15_gram36_run32 := by decide +kernel

private theorem box30336_15_gram36_run : box30336_15_gram35_left.bind (run row30336Orientation.signs 50 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a6429692862176b1a571b4a694769461848174617492a382a372a3321072a8b698a3b793b731b7b9a7b6a7ba87b487648793874387217671b471a47694a87498746174) = box30336_15_gram36_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a6429692862176b1a571b4a694769461848174617492a382a372a3321072a8b698a3b793b731b7b9a7b6a7ba87b487648793874387217671b471a47694a87498746174 box30336_15_gram36_run0_eq (box30336_15_gram36_run32_eq)

def box30336_15_gram36 : Tree 12 := .close 50 0x312032a882a6a2b521a5a1742174b2a342a3a2637263321063b872a831b7b6a782a6429692862176b1a571b4a694769461848174617492a382a372a3321072a8b698a3b793b731b7b9a7b6a7ba87b487648793874387217671b471a47694a87498746174
private theorem box30336_15_gram36_checked : box30336_15_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram36_run (by decide +kernel)

private def box30336_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram35_right.bind (run row30336Orientation.signs 32 0x432121303120321032a8219882a642969286a2b58174b2a382a3a263a6322130321092a831b72176b1a5617482a37263321063b876a872a8b698a6986498a3b731b7b9a7b6a7ba87438721767194a87498746174))).map Grid.toRows)
private def box30336_15_gram37_run0 : Option (Grid 12) := box30336_15_gram37_run0Rows.map Grid.ofRows
private theorem box30336_15_gram37_run0_eq : (box30336_15_gram35_right.bind (run row30336Orientation.signs 32 0x432121303120321032a8219882a642969286a2b58174b2a382a3a263a6322130321092a831b72176b1a5617482a37263321063b876a872a8b698a6986498a3b731b7b9a7b6a7ba87438721767194a87498746174)) = box30336_15_gram37_run0 := by decide +kernel

private def box30336_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram37_run0.bind (run row30336Orientation.signs 10 0x432121303120321032a8219882a642969286a2b5))).map Grid.toRows)
private def box30336_15_gram37_run32 : Option (Grid 12) := box30336_15_gram37_run32Rows.map Grid.ofRows
private theorem box30336_15_gram37_run32_eq : (box30336_15_gram37_run0.bind (run row30336Orientation.signs 10 0x432121303120321032a8219882a642969286a2b5)) = box30336_15_gram37_run32 := by decide +kernel

private theorem box30336_15_gram37_run : box30336_15_gram35_right.bind (run row30336Orientation.signs 42 0x432121303120321032a8219882a642969286a2b58174b2a382a3a263a6322130321092a831b72176b1a5617482a37263321063b876a872a8b698a6986498a3b731b7b9a7b6a7ba87438721767194a87498746174) = box30336_15_gram37_run32 :=
  run_from_eq row30336Orientation.signs 32 10 0x432121303120321032a8219882a642969286a2b58174b2a382a3a263a6322130321092a831b72176b1a5617482a37263321063b876a872a8b698a6986498a3b731b7b9a7b6a7ba87438721767194a87498746174 box30336_15_gram37_run0_eq (box30336_15_gram37_run32_eq)

def box30336_15_gram37 : Tree 12 := .close 42 0x432121303120321032a8219882a642969286a2b58174b2a382a3a263a6322130321092a831b72176b1a5617482a37263321063b876a872a8b698a6986498a3b731b7b9a7b6a7ba87438721767194a87498746174
private theorem box30336_15_gram37_checked : box30336_15_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram37_run (by decide +kernel)

def box30336_15_gram35 : Tree 12 := .split 11 0xb1a571b476a872a843b798a7ba87b487b38782a6a874 4 7 (-77951992372148) box30336_15_gram36 box30336_15_gram37
private theorem box30336_15_gram35_checked : box30336_15_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram35_run box30336_15_gram35_left_eq box30336_15_gram35_right_eq box30336_15_gram36_checked box30336_15_gram37_checked

private def box30336_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram34_right.bind (run row30336Orientation.signs 6 0xa694b643ba876487b3874387))).map Grid.toRows)
private def box30336_15_gram38_run0 : Option (Grid 12) := box30336_15_gram38_run0Rows.map Grid.ofRows
private theorem box30336_15_gram38_run0_eq : (box30336_15_gram34_right.bind (run row30336Orientation.signs 6 0xa694b643ba876487b3874387)) = box30336_15_gram38_run0 := by decide +kernel

private theorem box30336_15_gram38_run : box30336_15_gram34_right.bind (run row30336Orientation.signs 6 0xa694b643ba876487b3874387) = box30336_15_gram38_run0 :=
  box30336_15_gram38_run0_eq

private def box30336_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram38_run0 0 0 4 7 (-77951992372148) false).map Grid.toRows)
private def box30336_15_gram38_left : Option (Grid 12) := box30336_15_gram38_leftRows.map Grid.ofRows
private theorem box30336_15_gram38_left_eq : splitChild? row30336Orientation.signs box30336_15_gram38_run0 0 0 4 7 (-77951992372148) false = box30336_15_gram38_left := by decide +kernel

private def box30336_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram38_run0 0 0 4 7 (-77951992372148) true).map Grid.toRows)
private def box30336_15_gram38_right : Option (Grid 12) := box30336_15_gram38_rightRows.map Grid.ofRows
private theorem box30336_15_gram38_right_eq : splitChild? row30336Orientation.signs box30336_15_gram38_run0 0 0 4 7 (-77951992372148) true = box30336_15_gram38_right := by decide +kernel

private def box30336_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram38_left.bind (run row30336Orientation.signs 29 0x21a5a2632130321063b8a3b731b7b6a7b6872176b1a571b4a6947694ba74a17461747263b471213063b872a831b7b6876487a87671b471a47684))).map Grid.toRows)
private def box30336_15_gram39_run0 : Option (Grid 12) := box30336_15_gram39_run0Rows.map Grid.ofRows
private theorem box30336_15_gram39_run0_eq : (box30336_15_gram38_left.bind (run row30336Orientation.signs 29 0x21a5a2632130321063b8a3b731b7b6a7b6872176b1a571b4a6947694ba74a17461747263b471213063b872a831b7b6876487a87671b471a47684)) = box30336_15_gram39_run0 := by decide +kernel

private theorem box30336_15_gram39_run : box30336_15_gram38_left.bind (run row30336Orientation.signs 29 0x21a5a2632130321063b8a3b731b7b6a7b6872176b1a571b4a6947694ba74a17461747263b471213063b872a831b7b6876487a87671b471a47684) = box30336_15_gram39_run0 :=
  box30336_15_gram39_run0_eq

def box30336_15_gram39 : Tree 12 := .close 29 0x21a5a2632130321063b8a3b731b7b6a7b6872176b1a571b4a6947694ba74a17461747263b471213063b872a831b7b6876487a87671b471a47684
private theorem box30336_15_gram39_checked : box30336_15_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram39_run (by decide +kernel)

private def box30336_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram38_right.bind (run row30336Orientation.signs 32 0x432121303120321032a642862176a2b56174b2a382a3a2637263321063b8a8b7a3b731b7b6a743872176b1a571b4ba7461747263213063b872a843b731b7b687b48782a6a87676947194))).map Grid.toRows)
private def box30336_15_gram40_run0 : Option (Grid 12) := box30336_15_gram40_run0Rows.map Grid.ofRows
private theorem box30336_15_gram40_run0_eq : (box30336_15_gram38_right.bind (run row30336Orientation.signs 32 0x432121303120321032a642862176a2b56174b2a382a3a2637263321063b8a8b7a3b731b7b6a743872176b1a571b4ba7461747263213063b872a843b731b7b687b48782a6a87676947194)) = box30336_15_gram40_run0 := by decide +kernel

private def box30336_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram40_run0.bind (run row30336Orientation.signs 5 0x432121303120321032a6))).map Grid.toRows)
private def box30336_15_gram40_run32 : Option (Grid 12) := box30336_15_gram40_run32Rows.map Grid.ofRows
private theorem box30336_15_gram40_run32_eq : (box30336_15_gram40_run0.bind (run row30336Orientation.signs 5 0x432121303120321032a6)) = box30336_15_gram40_run32 := by decide +kernel

private theorem box30336_15_gram40_run : box30336_15_gram38_right.bind (run row30336Orientation.signs 37 0x432121303120321032a642862176a2b56174b2a382a3a2637263321063b8a8b7a3b731b7b6a743872176b1a571b4ba7461747263213063b872a843b731b7b687b48782a6a87676947194) = box30336_15_gram40_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0x432121303120321032a642862176a2b56174b2a382a3a2637263321063b8a8b7a3b731b7b6a743872176b1a571b4ba7461747263213063b872a843b731b7b687b48782a6a87676947194 box30336_15_gram40_run0_eq (box30336_15_gram40_run32_eq)

def box30336_15_gram40 : Tree 12 := .close 37 0x432121303120321032a642862176a2b56174b2a382a3a2637263321063b8a8b7a3b731b7b6a743872176b1a571b4ba7461747263213063b872a843b731b7b687b48782a6a87676947194
private theorem box30336_15_gram40_checked : box30336_15_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram40_run (by decide +kernel)

def box30336_15_gram38 : Tree 12 := .split 6 0xa694b643ba876487b3874387 4 7 (-77951992372148) box30336_15_gram39 box30336_15_gram40
private theorem box30336_15_gram38_checked : box30336_15_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram38_run box30336_15_gram38_left_eq box30336_15_gram38_right_eq box30336_15_gram39_checked box30336_15_gram40_checked

def box30336_15_gram34 : Tree 12 := .split 3 0xba946184a974 7 8 (104660670382450) box30336_15_gram35 box30336_15_gram38
private theorem box30336_15_gram34_checked : box30336_15_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram34_run box30336_15_gram34_left_eq box30336_15_gram34_right_eq box30336_15_gram35_checked box30336_15_gram38_checked

def box30336_15_gram28 : Tree 12 := .split 4 0xa69472a8a6876487 4 7 (-83293727974209) box30336_15_gram29 box30336_15_gram34
private theorem box30336_15_gram28_checked : box30336_15_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram28_run box30336_15_gram28_left_eq box30336_15_gram28_right_eq box30336_15_gram29_checked box30336_15_gram34_checked

def box30336_15_gram16 : Tree 12 := .split 1 0x71a4 7 8 (93977199178329) box30336_15_gram17 box30336_15_gram28
theorem box30336_15_gram16_checked : box30336_15_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram16_run box30336_15_gram16_left_eq box30336_15_gram16_right_eq box30336_15_gram17_checked box30336_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
