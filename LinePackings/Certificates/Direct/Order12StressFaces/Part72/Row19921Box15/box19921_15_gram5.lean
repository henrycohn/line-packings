module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram4_left.bind (run row19921Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box19921_15_gram5_run0 : Option (Grid 12) := box19921_15_gram5_run0Rows.map Grid.ofRows
private theorem box19921_15_gram5_run0_eq : (box19921_15_gram4_left.bind (run row19921Orientation.signs 1 0xa1b5)) = box19921_15_gram5_run0 := by decide +kernel

private theorem box19921_15_gram5_run : box19921_15_gram4_left.bind (run row19921Orientation.signs 1 0xa1b5) = box19921_15_gram5_run0 :=
  box19921_15_gram5_run0_eq

private def box19921_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram5_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
private def box19921_15_gram5_left : Option (Grid 12) := box19921_15_gram5_leftRows.map Grid.ofRows
private theorem box19921_15_gram5_left_eq : splitChild? row19921Orientation.signs box19921_15_gram5_run0 0 0 1 11 (83293727974208) false = box19921_15_gram5_left := by decide +kernel

private def box19921_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram5_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
private def box19921_15_gram5_right : Option (Grid 12) := box19921_15_gram5_rightRows.map Grid.ofRows
private theorem box19921_15_gram5_right_eq : splitChild? row19921Orientation.signs box19921_15_gram5_run0 0 0 1 11 (83293727974208) true = box19921_15_gram5_right := by decide +kernel

private def box19921_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram5_left.bind (run row19921Orientation.signs 26 0x6052653260b150b163a1b03163b061b060b461a4a1b3b0a3605264b1b4a1a051a03150212130321061baa1b7a1b521b571b3b051))).map Grid.toRows)
private def box19921_15_gram6_run0 : Option (Grid 12) := box19921_15_gram6_run0Rows.map Grid.ofRows
private theorem box19921_15_gram6_run0_eq : (box19921_15_gram5_left.bind (run row19921Orientation.signs 26 0x6052653260b150b163a1b03163b061b060b461a4a1b3b0a3605264b1b4a1a051a03150212130321061baa1b7a1b521b571b3b051)) = box19921_15_gram6_run0 := by decide +kernel

private theorem box19921_15_gram6_run : box19921_15_gram5_left.bind (run row19921Orientation.signs 26 0x6052653260b150b163a1b03163b061b060b461a4a1b3b0a3605264b1b4a1a051a03150212130321061baa1b7a1b521b571b3b051) = box19921_15_gram6_run0 :=
  box19921_15_gram6_run0_eq

def box19921_15_gram6 : Tree 12 := .close 26 0x6052653260b150b163a1b03163b061b060b461a4a1b3b0a3605264b1b4a1a051a03150212130321061baa1b7a1b521b571b3b051
private theorem box19921_15_gram6_checked : box19921_15_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram6_run (by decide +kernel)

private def box19921_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram5_right.bind (run row19921Orientation.signs 7 0x70a3a0b3b073a05170b8a1b7b051))).map Grid.toRows)
private def box19921_15_gram7_run0 : Option (Grid 12) := box19921_15_gram7_run0Rows.map Grid.ofRows
private theorem box19921_15_gram7_run0_eq : (box19921_15_gram5_right.bind (run row19921Orientation.signs 7 0x70a3a0b3b073a05170b8a1b7b051)) = box19921_15_gram7_run0 := by decide +kernel

private theorem box19921_15_gram7_run : box19921_15_gram5_right.bind (run row19921Orientation.signs 7 0x70a3a0b3b073a05170b8a1b7b051) = box19921_15_gram7_run0 :=
  box19921_15_gram7_run0_eq

private def box19921_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram7_run0 0 0 3 11 (-98569278431198) false).map Grid.toRows)
private def box19921_15_gram7_left : Option (Grid 12) := box19921_15_gram7_leftRows.map Grid.ofRows
private theorem box19921_15_gram7_left_eq : splitChild? row19921Orientation.signs box19921_15_gram7_run0 0 0 3 11 (-98569278431198) false = box19921_15_gram7_left := by decide +kernel

private def box19921_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram7_run0 0 0 3 11 (-98569278431198) true).map Grid.toRows)
private def box19921_15_gram7_right : Option (Grid 12) := box19921_15_gram7_rightRows.map Grid.ofRows
private theorem box19921_15_gram7_right_eq : splitChild? row19921Orientation.signs box19921_15_gram7_run0 0 0 3 11 (-98569278431198) true = box19921_15_gram7_right := by decide +kernel

private def box19921_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram7_left.bind (run row19921Orientation.signs 23 0xb3a761a464b161b061a4605260b150b1a1b561a4a5b3b07364b0b480a3b7b3a78073605250b1a3b787b370b3b073))).map Grid.toRows)
private def box19921_15_gram8_run0 : Option (Grid 12) := box19921_15_gram8_run0Rows.map Grid.ofRows
private theorem box19921_15_gram8_run0_eq : (box19921_15_gram7_left.bind (run row19921Orientation.signs 23 0xb3a761a464b161b061a4605260b150b1a1b561a4a5b3b07364b0b480a3b7b3a78073605250b1a3b787b370b3b073)) = box19921_15_gram8_run0 := by decide +kernel

private theorem box19921_15_gram8_run : box19921_15_gram7_left.bind (run row19921Orientation.signs 23 0xb3a761a464b161b061a4605260b150b1a1b561a4a5b3b07364b0b480a3b7b3a78073605250b1a3b787b370b3b073) = box19921_15_gram8_run0 :=
  box19921_15_gram8_run0_eq

private def box19921_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram8_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box19921_15_gram8_left : Option (Grid 12) := box19921_15_gram8_leftRows.map Grid.ofRows
private theorem box19921_15_gram8_left_eq : splitChild? row19921Orientation.signs box19921_15_gram8_run0 0 0 1 11 (88635463576268) false = box19921_15_gram8_left := by decide +kernel

private def box19921_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram8_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box19921_15_gram8_right : Option (Grid 12) := box19921_15_gram8_rightRows.map Grid.ofRows
private theorem box19921_15_gram8_right_eq : splitChild? row19921Orientation.signs box19921_15_gram8_run0 0 0 1 11 (88635463576268) true = box19921_15_gram8_right := by decide +kernel

private def box19921_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram8_left.bind (run row19921Orientation.signs 5 0x10b5506260b150b1b031))).map Grid.toRows)
private def box19921_15_gram9_run0 : Option (Grid 12) := box19921_15_gram9_run0Rows.map Grid.ofRows
private theorem box19921_15_gram9_run0_eq : (box19921_15_gram8_left.bind (run row19921Orientation.signs 5 0x10b5506260b150b1b031)) = box19921_15_gram9_run0 := by decide +kernel

private theorem box19921_15_gram9_run : box19921_15_gram8_left.bind (run row19921Orientation.signs 5 0x10b5506260b150b1b031) = box19921_15_gram9_run0 :=
  box19921_15_gram9_run0_eq

def box19921_15_gram9 : Tree 12 := .close 5 0x10b5506260b150b1b031
private theorem box19921_15_gram9_checked : box19921_15_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram9_run (by decide +kernel)

private def box19921_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram8_right.bind (run row19921Orientation.signs 7 0x61a464b1b45161a45471a1b775b1))).map Grid.toRows)
private def box19921_15_gram10_run0 : Option (Grid 12) := box19921_15_gram10_run0Rows.map Grid.ofRows
private theorem box19921_15_gram10_run0_eq : (box19921_15_gram8_right.bind (run row19921Orientation.signs 7 0x61a464b1b45161a45471a1b775b1)) = box19921_15_gram10_run0 := by decide +kernel

private theorem box19921_15_gram10_run : box19921_15_gram8_right.bind (run row19921Orientation.signs 7 0x61a464b1b45161a45471a1b775b1) = box19921_15_gram10_run0 :=
  box19921_15_gram10_run0_eq

private def box19921_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram10_run0 0 0 3 11 (-101946958183005) false).map Grid.toRows)
private def box19921_15_gram10_left : Option (Grid 12) := box19921_15_gram10_leftRows.map Grid.ofRows
private theorem box19921_15_gram10_left_eq : splitChild? row19921Orientation.signs box19921_15_gram10_run0 0 0 3 11 (-101946958183005) false = box19921_15_gram10_left := by decide +kernel

private def box19921_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram10_run0 0 0 3 11 (-101946958183005) true).map Grid.toRows)
private def box19921_15_gram10_right : Option (Grid 12) := box19921_15_gram10_rightRows.map Grid.ofRows
private theorem box19921_15_gram10_right_eq : splitChild? row19921Orientation.signs box19921_15_gram10_run0 0 0 3 11 (-101946958183005) true = box19921_15_gram10_right := by decide +kernel

private def box19921_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram10_left.bind (run row19921Orientation.signs 3 0xb3a7b073a3b7))).map Grid.toRows)
private def box19921_15_gram11_run0 : Option (Grid 12) := box19921_15_gram11_run0Rows.map Grid.ofRows
private theorem box19921_15_gram11_run0_eq : (box19921_15_gram10_left.bind (run row19921Orientation.signs 3 0xb3a7b073a3b7)) = box19921_15_gram11_run0 := by decide +kernel

private theorem box19921_15_gram11_run : box19921_15_gram10_left.bind (run row19921Orientation.signs 3 0xb3a7b073a3b7) = box19921_15_gram11_run0 :=
  box19921_15_gram11_run0_eq

private def box19921_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram11_run0 0 0 1 11 (91306331377298) false).map Grid.toRows)
private def box19921_15_gram11_left : Option (Grid 12) := box19921_15_gram11_leftRows.map Grid.ofRows
private theorem box19921_15_gram11_left_eq : splitChild? row19921Orientation.signs box19921_15_gram11_run0 0 0 1 11 (91306331377298) false = box19921_15_gram11_left := by decide +kernel

private def box19921_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram11_run0 0 0 1 11 (91306331377298) true).map Grid.toRows)
private def box19921_15_gram11_right : Option (Grid 12) := box19921_15_gram11_rightRows.map Grid.ofRows
private theorem box19921_15_gram11_right_eq : splitChild? row19921Orientation.signs box19921_15_gram11_run0 0 0 1 11 (91306331377298) true = box19921_15_gram11_right := by decide +kernel

private def box19921_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram11_left.bind (run row19921Orientation.signs 4 0x506260b150b1b031))).map Grid.toRows)
private def box19921_15_gram12_run0 : Option (Grid 12) := box19921_15_gram12_run0Rows.map Grid.ofRows
private theorem box19921_15_gram12_run0_eq : (box19921_15_gram11_left.bind (run row19921Orientation.signs 4 0x506260b150b1b031)) = box19921_15_gram12_run0 := by decide +kernel

private theorem box19921_15_gram12_run : box19921_15_gram11_left.bind (run row19921Orientation.signs 4 0x506260b150b1b031) = box19921_15_gram12_run0 :=
  box19921_15_gram12_run0_eq

def box19921_15_gram12 : Tree 12 := .close 4 0x506260b150b1b031
private theorem box19921_15_gram12_checked : box19921_15_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram12_run (by decide +kernel)

private def box19921_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram11_right.bind (run row19921Orientation.signs 23 0xb2512130321021b561a4a263b253605264b1b4a163b0213063203210a1b721b5a1b371b3b25353b160b150b1b051))).map Grid.toRows)
private def box19921_15_gram13_run0 : Option (Grid 12) := box19921_15_gram13_run0Rows.map Grid.ofRows
private theorem box19921_15_gram13_run0_eq : (box19921_15_gram11_right.bind (run row19921Orientation.signs 23 0xb2512130321021b561a4a263b253605264b1b4a163b0213063203210a1b721b5a1b371b3b25353b160b150b1b051)) = box19921_15_gram13_run0 := by decide +kernel

private theorem box19921_15_gram13_run : box19921_15_gram11_right.bind (run row19921Orientation.signs 23 0xb2512130321021b561a4a263b253605264b1b4a163b0213063203210a1b721b5a1b371b3b25353b160b150b1b051) = box19921_15_gram13_run0 :=
  box19921_15_gram13_run0_eq

private def box19921_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram13_run0 0 0 0 11 (-4479582725258) false).map Grid.toRows)
private def box19921_15_gram13_left : Option (Grid 12) := box19921_15_gram13_leftRows.map Grid.ofRows
private theorem box19921_15_gram13_left_eq : splitChild? row19921Orientation.signs box19921_15_gram13_run0 0 0 0 11 (-4479582725258) false = box19921_15_gram13_left := by decide +kernel

private def box19921_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram13_run0 0 0 0 11 (-4479582725258) true).map Grid.toRows)
private def box19921_15_gram13_right : Option (Grid 12) := box19921_15_gram13_rightRows.map Grid.ofRows
private theorem box19921_15_gram13_right_eq : splitChild? row19921Orientation.signs box19921_15_gram13_run0 0 0 0 11 (-4479582725258) true = box19921_15_gram13_right := by decide +kernel

private def box19921_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram13_left.bind (run row19921Orientation.signs 22 0xa63232b1b251b231632161b0b6a032a02150a23021306320b210321061a4a0b364b160b150b1b03161b021b0))).map Grid.toRows)
private def box19921_15_gram14_run0 : Option (Grid 12) := box19921_15_gram14_run0Rows.map Grid.ofRows
private theorem box19921_15_gram14_run0_eq : (box19921_15_gram13_left.bind (run row19921Orientation.signs 22 0xa63232b1b251b231632161b0b6a032a02150a23021306320b210321061a4a0b364b160b150b1b03161b021b0)) = box19921_15_gram14_run0 := by decide +kernel

private theorem box19921_15_gram14_run : box19921_15_gram13_left.bind (run row19921Orientation.signs 22 0xa63232b1b251b231632161b0b6a032a02150a23021306320b210321061a4a0b364b160b150b1b03161b021b0) = box19921_15_gram14_run0 :=
  box19921_15_gram14_run0_eq

def box19921_15_gram14 : Tree 12 := .close 22 0xa63232b1b251b231632161b0b6a032a02150a23021306320b210321061a4a0b364b160b150b1b03161b021b0
private theorem box19921_15_gram14_checked : box19921_15_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram14_run (by decide +kernel)

private def box19921_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram13_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031))).map Grid.toRows)
private def box19921_15_gram15_run0 : Option (Grid 12) := box19921_15_gram15_run0Rows.map Grid.ofRows
private theorem box19921_15_gram15_run0_eq : (box19921_15_gram13_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031)) = box19921_15_gram15_run0 := by decide +kernel

private theorem box19921_15_gram15_run : box19921_15_gram13_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031) = box19921_15_gram15_run0 :=
  box19921_15_gram15_run0_eq

def box19921_15_gram15 : Tree 12 := .close 4 0x506260b150b1b031
private theorem box19921_15_gram15_checked : box19921_15_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram15_run (by decide +kernel)

def box19921_15_gram13 : Tree 12 := .split 23 0xb2512130321021b561a4a263b253605264b1b4a163b0213063203210a1b721b5a1b371b3b25353b160b150b1b051 0 11 (-4479582725258) box19921_15_gram14 box19921_15_gram15
private theorem box19921_15_gram13_checked : box19921_15_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram13_run box19921_15_gram13_left_eq box19921_15_gram13_right_eq box19921_15_gram14_checked box19921_15_gram15_checked

def box19921_15_gram11 : Tree 12 := .split 3 0xb3a7b073a3b7 1 11 (91306331377298) box19921_15_gram12 box19921_15_gram13
private theorem box19921_15_gram11_checked : box19921_15_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram11_run box19921_15_gram11_left_eq box19921_15_gram11_right_eq box19921_15_gram12_checked box19921_15_gram13_checked

private def box19921_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram10_right.bind (run row19921Orientation.signs 5 0x506260b150b1b031b073))).map Grid.toRows)
private def box19921_15_gram16_run0 : Option (Grid 12) := box19921_15_gram16_run0Rows.map Grid.ofRows
private theorem box19921_15_gram16_run0_eq : (box19921_15_gram10_right.bind (run row19921Orientation.signs 5 0x506260b150b1b031b073)) = box19921_15_gram16_run0 := by decide +kernel

private theorem box19921_15_gram16_run : box19921_15_gram10_right.bind (run row19921Orientation.signs 5 0x506260b150b1b031b073) = box19921_15_gram16_run0 :=
  box19921_15_gram16_run0_eq

def box19921_15_gram16 : Tree 12 := .close 5 0x506260b150b1b031b073
private theorem box19921_15_gram16_checked : box19921_15_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram16_run (by decide +kernel)

def box19921_15_gram10 : Tree 12 := .split 7 0x61a464b1b45161a45471a1b775b1 3 11 (-101946958183005) box19921_15_gram11 box19921_15_gram16
private theorem box19921_15_gram10_checked : box19921_15_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram10_run box19921_15_gram10_left_eq box19921_15_gram10_right_eq box19921_15_gram11_checked box19921_15_gram16_checked

def box19921_15_gram8 : Tree 12 := .split 23 0xb3a761a464b161b061a4605260b150b1a1b561a4a5b3b07364b0b480a3b7b3a78073605250b1a3b787b370b3b073 1 11 (88635463576268) box19921_15_gram9 box19921_15_gram10
private theorem box19921_15_gram8_checked : box19921_15_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram8_run box19921_15_gram8_left_eq box19921_15_gram8_right_eq box19921_15_gram9_checked box19921_15_gram10_checked

private def box19921_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram7_right.bind (run row19921Orientation.signs 4 0xa1b5a5b3a1b353b1))).map Grid.toRows)
private def box19921_15_gram17_run0 : Option (Grid 12) := box19921_15_gram17_run0Rows.map Grid.ofRows
private theorem box19921_15_gram17_run0_eq : (box19921_15_gram7_right.bind (run row19921Orientation.signs 4 0xa1b5a5b3a1b353b1)) = box19921_15_gram17_run0 := by decide +kernel

private theorem box19921_15_gram17_run : box19921_15_gram7_right.bind (run row19921Orientation.signs 4 0xa1b5a5b3a1b353b1) = box19921_15_gram17_run0 :=
  box19921_15_gram17_run0_eq

def box19921_15_gram17 : Tree 12 := .close 4 0xa1b5a5b3a1b353b1
private theorem box19921_15_gram17_checked : box19921_15_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram17_run (by decide +kernel)

def box19921_15_gram7 : Tree 12 := .split 7 0x70a3a0b3b073a05170b8a1b7b051 3 11 (-98569278431198) box19921_15_gram8 box19921_15_gram17
private theorem box19921_15_gram7_checked : box19921_15_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram7_run box19921_15_gram7_left_eq box19921_15_gram7_right_eq box19921_15_gram8_checked box19921_15_gram17_checked

def box19921_15_gram5 : Tree 12 := .split 1 0xa1b5 1 11 (83293727974208) box19921_15_gram6 box19921_15_gram7
theorem box19921_15_gram5_checked : box19921_15_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram5_run box19921_15_gram5_left_eq box19921_15_gram5_right_eq box19921_15_gram6_checked box19921_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
