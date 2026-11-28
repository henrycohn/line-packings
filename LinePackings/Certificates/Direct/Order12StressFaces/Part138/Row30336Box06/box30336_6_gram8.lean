module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.Bounds

/-! # Gram checks for row 30336 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram0_right.bind (run row30336Orientation.signs 1 0x7194))).map Grid.toRows)
private def box30336_6_gram8_run0 : Option (Grid 12) := box30336_6_gram8_run0Rows.map Grid.ofRows
private theorem box30336_6_gram8_run0_eq : (box30336_6_gram0_right.bind (run row30336Orientation.signs 1 0x7194)) = box30336_6_gram8_run0 := by decide +kernel

private theorem box30336_6_gram8_run : box30336_6_gram0_right.bind (run row30336Orientation.signs 1 0x7194) = box30336_6_gram8_run0 :=
  box30336_6_gram8_run0_eq

private def box30336_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram8_run0 0 0 7 8 (113219021286510) false).map Grid.toRows)
private def box30336_6_gram8_left : Option (Grid 12) := box30336_6_gram8_leftRows.map Grid.ofRows
private theorem box30336_6_gram8_left_eq : splitChild? row30336Orientation.signs box30336_6_gram8_run0 0 0 7 8 (113219021286510) false = box30336_6_gram8_left := by decide +kernel

private def box30336_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram8_run0 0 0 7 8 (113219021286510) true).map Grid.toRows)
private def box30336_6_gram8_right : Option (Grid 12) := box30336_6_gram8_rightRows.map Grid.ofRows
private theorem box30336_6_gram8_right_eq : splitChild? row30336Orientation.signs box30336_6_gram8_run0 0 0 7 8 (113219021286510) true = box30336_6_gram8_right := by decide +kernel

private theorem box30336_6_gram9_run : box30336_6_gram8_left.bind (run row30336Orientation.signs 0 0x0) = box30336_6_gram8_left :=
  run_from_zero row30336Orientation.signs 0 box30336_6_gram8_left

private def box30336_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram8_left 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box30336_6_gram9_left : Option (Grid 12) := box30336_6_gram9_leftRows.map Grid.ofRows
private theorem box30336_6_gram9_left_eq : splitChild? row30336Orientation.signs box30336_6_gram8_left 0 0 4 7 (-66641564686245) false = box30336_6_gram9_left := by decide +kernel

private def box30336_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram8_left 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box30336_6_gram9_right : Option (Grid 12) := box30336_6_gram9_rightRows.map Grid.ofRows
private theorem box30336_6_gram9_right_eq : splitChild? row30336Orientation.signs box30336_6_gram8_left 0 0 4 7 (-66641564686245) true = box30336_6_gram9_right := by decide +kernel

private def box30336_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram9_left.bind (run row30336Orientation.signs 3 0xa19771b4a974))).map Grid.toRows)
private def box30336_6_gram10_run0 : Option (Grid 12) := box30336_6_gram10_run0Rows.map Grid.ofRows
private theorem box30336_6_gram10_run0_eq : (box30336_6_gram9_left.bind (run row30336Orientation.signs 3 0xa19771b4a974)) = box30336_6_gram10_run0 := by decide +kernel

private theorem box30336_6_gram10_run : box30336_6_gram9_left.bind (run row30336Orientation.signs 3 0xa19771b4a974) = box30336_6_gram10_run0 :=
  box30336_6_gram10_run0_eq

private def box30336_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram10_run0 0 0 7 8 (66641564686244) false).map Grid.toRows)
private def box30336_6_gram10_left : Option (Grid 12) := box30336_6_gram10_leftRows.map Grid.ofRows
private theorem box30336_6_gram10_left_eq : splitChild? row30336Orientation.signs box30336_6_gram10_run0 0 0 7 8 (66641564686244) false = box30336_6_gram10_left := by decide +kernel

private def box30336_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram10_run0 0 0 7 8 (66641564686244) true).map Grid.toRows)
private def box30336_6_gram10_right : Option (Grid 12) := box30336_6_gram10_rightRows.map Grid.ofRows
private theorem box30336_6_gram10_right_eq : splitChild? row30336Orientation.signs box30336_6_gram10_run0 0 0 7 8 (66641564686244) true = box30336_6_gram10_right := by decide +kernel

private def box30336_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram10_left.bind (run row30336Orientation.signs 29 0xa3b7a1b7ba87a687b487648787b3b3879387b1a587b3b38787b3b38787b3a1b7b38787b3b38771a487b3b38787b3ba87b38787b3ba8398a7b387))).map Grid.toRows)
private def box30336_6_gram11_run0 : Option (Grid 12) := box30336_6_gram11_run0Rows.map Grid.ofRows
private theorem box30336_6_gram11_run0_eq : (box30336_6_gram10_left.bind (run row30336Orientation.signs 29 0xa3b7a1b7ba87a687b487648787b3b3879387b1a587b3b38787b3b38787b3a1b7b38787b3b38771a487b3b38787b3ba87b38787b3ba8398a7b387)) = box30336_6_gram11_run0 := by decide +kernel

private theorem box30336_6_gram11_run : box30336_6_gram10_left.bind (run row30336Orientation.signs 29 0xa3b7a1b7ba87a687b487648787b3b3879387b1a587b3b38787b3b38787b3a1b7b38787b3b38771a487b3b38787b3ba87b38787b3ba8398a7b387) = box30336_6_gram11_run0 :=
  box30336_6_gram11_run0_eq

private def box30336_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram11_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box30336_6_gram11_left : Option (Grid 12) := box30336_6_gram11_leftRows.map Grid.ofRows
private theorem box30336_6_gram11_left_eq : splitChild? row30336Orientation.signs box30336_6_gram11_run0 0 0 4 7 (-89930292986378) false = box30336_6_gram11_left := by decide +kernel

private def box30336_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram11_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box30336_6_gram11_right : Option (Grid 12) := box30336_6_gram11_rightRows.map Grid.ofRows
private theorem box30336_6_gram11_right_eq : splitChild? row30336Orientation.signs box30336_6_gram11_run0 0 0 4 7 (-89930292986378) true = box30336_6_gram11_right := by decide +kernel

private def box30336_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram11_left.bind (run row30336Orientation.signs 32 0x7462763242b1b29172913291b271927121303120321042b976a863a892a872a842a832a821a8a6986498a1b781b731b7b9a798a7ba87b487938782a69286b1a571b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_6_gram12_run0 : Option (Grid 12) := box30336_6_gram12_run0Rows.map Grid.ofRows
private theorem box30336_6_gram12_run0_eq : (box30336_6_gram11_left.bind (run row30336Orientation.signs 32 0x7462763242b1b29172913291b271927121303120321042b976a863a892a872a842a832a821a8a6986498a1b781b731b7b9a798a7ba87b487938782a69286b1a571b491a471a4a894a694a9749874)) = box30336_6_gram12_run0 := by decide +kernel

private def box30336_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram12_run0.bind (run row30336Orientation.signs 7 0x7462763242b1b29172913291b271))).map Grid.toRows)
private def box30336_6_gram12_run32 : Option (Grid 12) := box30336_6_gram12_run32Rows.map Grid.ofRows
private theorem box30336_6_gram12_run32_eq : (box30336_6_gram12_run0.bind (run row30336Orientation.signs 7 0x7462763242b1b29172913291b271)) = box30336_6_gram12_run32 := by decide +kernel

private theorem box30336_6_gram12_run : box30336_6_gram11_left.bind (run row30336Orientation.signs 39 0x7462763242b1b29172913291b271927121303120321042b976a863a892a872a842a832a821a8a6986498a1b781b731b7b9a798a7ba87b487938782a69286b1a571b491a471a4a894a694a9749874) = box30336_6_gram12_run32 :=
  run_from_eq row30336Orientation.signs 32 7 0x7462763242b1b29172913291b271927121303120321042b976a863a892a872a842a832a821a8a6986498a1b781b731b7b9a798a7ba87b487938782a69286b1a571b491a471a4a894a694a9749874 box30336_6_gram12_run0_eq (box30336_6_gram12_run32_eq)

def box30336_6_gram12 : Tree 12 := .close 39 0x7462763242b1b29172913291b271927121303120321042b976a863a892a872a842a832a821a8a6986498a1b781b731b7b9a798a7ba87b487938782a69286b1a571b491a471a4a894a694a9749874
private theorem box30336_6_gram12_checked : box30336_6_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram12_run (by decide +kernel)

private def box30336_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram11_right.bind (run row30336Orientation.signs 17 0x928692a382a3321031b921a8b9a7a38793878296b1a5a894a9749874a174817492a3))).map Grid.toRows)
private def box30336_6_gram13_run0 : Option (Grid 12) := box30336_6_gram13_run0Rows.map Grid.ofRows
private theorem box30336_6_gram13_run0_eq : (box30336_6_gram11_right.bind (run row30336Orientation.signs 17 0x928692a382a3321031b921a8b9a7a38793878296b1a5a894a9749874a174817492a3)) = box30336_6_gram13_run0 := by decide +kernel

private theorem box30336_6_gram13_run : box30336_6_gram11_right.bind (run row30336Orientation.signs 17 0x928692a382a3321031b921a8b9a7a38793878296b1a5a894a9749874a174817492a3) = box30336_6_gram13_run0 :=
  box30336_6_gram13_run0_eq

def box30336_6_gram13 : Tree 12 := .close 17 0x928692a382a3321031b921a8b9a7a38793878296b1a5a894a9749874a174817492a3
private theorem box30336_6_gram13_checked : box30336_6_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram13_run (by decide +kernel)

def box30336_6_gram11 : Tree 12 := .split 29 0xa3b7a1b7ba87a687b487648787b3b3879387b1a587b3b38787b3b38787b3a1b7b38787b3b38771a487b3b38787b3ba87b38787b3ba8398a7b387 4 7 (-89930292986378) box30336_6_gram12 box30336_6_gram13
private theorem box30336_6_gram11_checked : box30336_6_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram11_run box30336_6_gram11_left_eq box30336_6_gram11_right_eq box30336_6_gram12_checked box30336_6_gram13_checked

private def box30336_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram10_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
private def box30336_6_gram14_run0 : Option (Grid 12) := box30336_6_gram14_run0Rows.map Grid.ofRows
private theorem box30336_6_gram14_run0_eq : (box30336_6_gram10_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_6_gram14_run0 := by decide +kernel

private theorem box30336_6_gram14_run : box30336_6_gram10_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_6_gram14_run0 :=
  box30336_6_gram14_run0_eq

private def box30336_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram14_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box30336_6_gram14_left : Option (Grid 12) := box30336_6_gram14_leftRows.map Grid.ofRows
private theorem box30336_6_gram14_left_eq : splitChild? row30336Orientation.signs box30336_6_gram14_run0 0 0 4 7 (-89930292986378) false = box30336_6_gram14_left := by decide +kernel

private def box30336_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram14_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box30336_6_gram14_right : Option (Grid 12) := box30336_6_gram14_rightRows.map Grid.ofRows
private theorem box30336_6_gram14_right_eq : splitChild? row30336Orientation.signs box30336_6_gram14_run0 0 0 4 7 (-89930292986378) true = box30336_6_gram14_right := by decide +kernel

private def box30336_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram14_left.bind (run row30336Orientation.signs 15 0x32a675b491a471a4a69476946184a17481745471648775b471b471a4a974))).map Grid.toRows)
private def box30336_6_gram15_run0 : Option (Grid 12) := box30336_6_gram15_run0Rows.map Grid.ofRows
private theorem box30336_6_gram15_run0_eq : (box30336_6_gram14_left.bind (run row30336Orientation.signs 15 0x32a675b491a471a4a69476946184a17481745471648775b471b471a4a974)) = box30336_6_gram15_run0 := by decide +kernel

private theorem box30336_6_gram15_run : box30336_6_gram14_left.bind (run row30336Orientation.signs 15 0x32a675b491a471a4a69476946184a17481745471648775b471b471a4a974) = box30336_6_gram15_run0 :=
  box30336_6_gram15_run0_eq

private def box30336_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram15_run0 0 0 7 8 (89930292986377) false).map Grid.toRows)
private def box30336_6_gram15_left : Option (Grid 12) := box30336_6_gram15_leftRows.map Grid.ofRows
private theorem box30336_6_gram15_left_eq : splitChild? row30336Orientation.signs box30336_6_gram15_run0 0 0 7 8 (89930292986377) false = box30336_6_gram15_left := by decide +kernel

private def box30336_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram15_run0 0 0 7 8 (89930292986377) true).map Grid.toRows)
private def box30336_6_gram15_right : Option (Grid 12) := box30336_6_gram15_rightRows.map Grid.ofRows
private theorem box30336_6_gram15_right_eq : splitChild? row30336Orientation.signs box30336_6_gram15_run0 0 0 7 8 (89930292986377) true = box30336_6_gram15_right := by decide +kernel

private def box30336_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram15_left.bind (run row30336Orientation.signs 16 0x76916174769161206032213031b732a6b1a5a3b781b7b9a7ba87a687b387ba94))).map Grid.toRows)
private def box30336_6_gram16_run0 : Option (Grid 12) := box30336_6_gram16_run0Rows.map Grid.ofRows
private theorem box30336_6_gram16_run0_eq : (box30336_6_gram15_left.bind (run row30336Orientation.signs 16 0x76916174769161206032213031b732a6b1a5a3b781b7b9a7ba87a687b387ba94)) = box30336_6_gram16_run0 := by decide +kernel

private theorem box30336_6_gram16_run : box30336_6_gram15_left.bind (run row30336Orientation.signs 16 0x76916174769161206032213031b732a6b1a5a3b781b7b9a7ba87a687b387ba94) = box30336_6_gram16_run0 :=
  box30336_6_gram16_run0_eq

private def box30336_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram16_run0 0 0 4 7 (-101574657136445) false).map Grid.toRows)
private def box30336_6_gram16_left : Option (Grid 12) := box30336_6_gram16_leftRows.map Grid.ofRows
private theorem box30336_6_gram16_left_eq : splitChild? row30336Orientation.signs box30336_6_gram16_run0 0 0 4 7 (-101574657136445) false = box30336_6_gram16_left := by decide +kernel

private def box30336_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram16_run0 0 0 4 7 (-101574657136445) true).map Grid.toRows)
private def box30336_6_gram16_right : Option (Grid 12) := box30336_6_gram16_rightRows.map Grid.ofRows
private theorem box30336_6_gram16_right_eq : splitChild? row30336Orientation.signs box30336_6_gram16_run0 0 0 4 7 (-101574657136445) true = box30336_6_gram16_right := by decide +kernel

private def box30336_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram16_left.bind (run row30336Orientation.signs 18 0x827172512130312021a881b731b782a632a6b1a575b471b471a4ba94a694a974b4715471))).map Grid.toRows)
private def box30336_6_gram17_run0 : Option (Grid 12) := box30336_6_gram17_run0Rows.map Grid.ofRows
private theorem box30336_6_gram17_run0_eq : (box30336_6_gram16_left.bind (run row30336Orientation.signs 18 0x827172512130312021a881b731b782a632a6b1a575b471b471a4ba94a694a974b4715471)) = box30336_6_gram17_run0 := by decide +kernel

private theorem box30336_6_gram17_run : box30336_6_gram16_left.bind (run row30336Orientation.signs 18 0x827172512130312021a881b731b782a632a6b1a575b471b471a4ba94a694a974b4715471) = box30336_6_gram17_run0 :=
  box30336_6_gram17_run0_eq

def box30336_6_gram17 : Tree 12 := .close 18 0x827172512130312021a881b731b782a632a6b1a575b471b471a4ba94a694a974b4715471
private theorem box30336_6_gram17_checked : box30336_6_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram17_run (by decide +kernel)

private def box30336_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram16_right.bind (run row30336Orientation.signs 20 0x6174617271627291927172612130312072a832a821a831b782a691a471a4a694a974a87481746174))).map Grid.toRows)
private def box30336_6_gram18_run0 : Option (Grid 12) := box30336_6_gram18_run0Rows.map Grid.ofRows
private theorem box30336_6_gram18_run0_eq : (box30336_6_gram16_right.bind (run row30336Orientation.signs 20 0x6174617271627291927172612130312072a832a821a831b782a691a471a4a694a974a87481746174)) = box30336_6_gram18_run0 := by decide +kernel

private theorem box30336_6_gram18_run : box30336_6_gram16_right.bind (run row30336Orientation.signs 20 0x6174617271627291927172612130312072a832a821a831b782a691a471a4a694a974a87481746174) = box30336_6_gram18_run0 :=
  box30336_6_gram18_run0_eq

def box30336_6_gram18 : Tree 12 := .close 20 0x6174617271627291927172612130312072a832a821a831b782a691a471a4a694a974a87481746174
private theorem box30336_6_gram18_checked : box30336_6_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram18_run (by decide +kernel)

def box30336_6_gram16 : Tree 12 := .split 16 0x76916174769161206032213031b732a6b1a5a3b781b7b9a7ba87a687b387ba94 4 7 (-101574657136445) box30336_6_gram17 box30336_6_gram18
private theorem box30336_6_gram16_checked : box30336_6_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram16_run box30336_6_gram16_left_eq box30336_6_gram16_right_eq box30336_6_gram17_checked box30336_6_gram18_checked

private def box30336_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram15_right.bind (run row30336Orientation.signs 32 0x7280721082a672a670a6219680a3708361a280a260a26172a63292b17691a051502132a0213072a831b782a632a6b1a5a6946184a05150212130a3b781b731b7b9a7ba87a6876487b387ba948174))).map Grid.toRows)
private def box30336_6_gram19_run0 : Option (Grid 12) := box30336_6_gram19_run0Rows.map Grid.ofRows
private theorem box30336_6_gram19_run0_eq : (box30336_6_gram15_right.bind (run row30336Orientation.signs 32 0x7280721082a672a670a6219680a3708361a280a260a26172a63292b17691a051502132a0213072a831b782a632a6b1a5a6946184a05150212130a3b781b731b7b9a7ba87a6876487b387ba948174)) = box30336_6_gram19_run0 := by decide +kernel

private def box30336_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram19_run0.bind (run row30336Orientation.signs 7 0x7280721082a672a670a6219680a3))).map Grid.toRows)
private def box30336_6_gram19_run32 : Option (Grid 12) := box30336_6_gram19_run32Rows.map Grid.ofRows
private theorem box30336_6_gram19_run32_eq : (box30336_6_gram19_run0.bind (run row30336Orientation.signs 7 0x7280721082a672a670a6219680a3)) = box30336_6_gram19_run32 := by decide +kernel

private theorem box30336_6_gram19_run : box30336_6_gram15_right.bind (run row30336Orientation.signs 39 0x7280721082a672a670a6219680a3708361a280a260a26172a63292b17691a051502132a0213072a831b782a632a6b1a5a6946184a05150212130a3b781b731b7b9a7ba87a6876487b387ba948174) = box30336_6_gram19_run32 :=
  run_from_eq row30336Orientation.signs 32 7 0x7280721082a672a670a6219680a3708361a280a260a26172a63292b17691a051502132a0213072a831b782a632a6b1a5a6946184a05150212130a3b781b731b7b9a7ba87a6876487b387ba948174 box30336_6_gram19_run0_eq (box30336_6_gram19_run32_eq)

def box30336_6_gram19 : Tree 12 := .close 39 0x7280721082a672a670a6219680a3708361a280a260a26172a63292b17691a051502132a0213072a831b782a632a6b1a5a6946184a05150212130a3b781b731b7b9a7ba87a6876487b387ba948174
private theorem box30336_6_gram19_checked : box30336_6_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram19_run (by decide +kernel)

def box30336_6_gram15 : Tree 12 := .split 15 0x32a675b491a471a4a69476946184a17481745471648775b471b471a4a974 7 8 (89930292986377) box30336_6_gram16 box30336_6_gram19
private theorem box30336_6_gram15_checked : box30336_6_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram15_run box30336_6_gram15_left_eq box30336_6_gram15_right_eq box30336_6_gram16_checked box30336_6_gram19_checked

private def box30336_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram14_right.bind (run row30336Orientation.signs 4 0xa19771a4ba94a974))).map Grid.toRows)
private def box30336_6_gram20_run0 : Option (Grid 12) := box30336_6_gram20_run0Rows.map Grid.ofRows
private theorem box30336_6_gram20_run0_eq : (box30336_6_gram14_right.bind (run row30336Orientation.signs 4 0xa19771a4ba94a974)) = box30336_6_gram20_run0 := by decide +kernel

private theorem box30336_6_gram20_run : box30336_6_gram14_right.bind (run row30336Orientation.signs 4 0xa19771a4ba94a974) = box30336_6_gram20_run0 :=
  box30336_6_gram20_run0_eq

private def box30336_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram20_run0 0 0 7 8 (89930292986377) false).map Grid.toRows)
private def box30336_6_gram20_left : Option (Grid 12) := box30336_6_gram20_leftRows.map Grid.ofRows
private theorem box30336_6_gram20_left_eq : splitChild? row30336Orientation.signs box30336_6_gram20_run0 0 0 7 8 (89930292986377) false = box30336_6_gram20_left := by decide +kernel

private def box30336_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram20_run0 0 0 7 8 (89930292986377) true).map Grid.toRows)
private def box30336_6_gram20_right : Option (Grid 12) := box30336_6_gram20_rightRows.map Grid.ofRows
private theorem box30336_6_gram20_right_eq : splitChild? row30336Orientation.signs box30336_6_gram20_run0 0 0 7 8 (89930292986377) true = box30336_6_gram20_right := by decide +kernel

private def box30336_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram20_left.bind (run row30336Orientation.signs 7 0x92a39387987498a7a687b387a874))).map Grid.toRows)
private def box30336_6_gram21_run0 : Option (Grid 12) := box30336_6_gram21_run0Rows.map Grid.ofRows
private theorem box30336_6_gram21_run0_eq : (box30336_6_gram20_left.bind (run row30336Orientation.signs 7 0x92a39387987498a7a687b387a874)) = box30336_6_gram21_run0 := by decide +kernel

private theorem box30336_6_gram21_run : box30336_6_gram20_left.bind (run row30336Orientation.signs 7 0x92a39387987498a7a687b387a874) = box30336_6_gram21_run0 :=
  box30336_6_gram21_run0_eq

private def box30336_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram21_run0 0 0 4 7 (-78285928836312) false).map Grid.toRows)
private def box30336_6_gram21_left : Option (Grid 12) := box30336_6_gram21_leftRows.map Grid.ofRows
private theorem box30336_6_gram21_left_eq : splitChild? row30336Orientation.signs box30336_6_gram21_run0 0 0 4 7 (-78285928836312) false = box30336_6_gram21_left := by decide +kernel

private def box30336_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram21_run0 0 0 4 7 (-78285928836312) true).map Grid.toRows)
private def box30336_6_gram21_right : Option (Grid 12) := box30336_6_gram21_rightRows.map Grid.ofRows
private theorem box30336_6_gram21_right_eq : splitChild? row30336Orientation.signs box30336_6_gram21_run0 0 0 4 7 (-78285928836312) true = box30336_6_gram21_right := by decide +kernel

private def box30336_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram21_left.bind (run row30336Orientation.signs 22 0x817381a22130312032a821a8a3b731b78296b1a5ba74a174817492a882a6829671b471a4a894a694a9749874))).map Grid.toRows)
private def box30336_6_gram22_run0 : Option (Grid 12) := box30336_6_gram22_run0Rows.map Grid.ofRows
private theorem box30336_6_gram22_run0_eq : (box30336_6_gram21_left.bind (run row30336Orientation.signs 22 0x817381a22130312032a821a8a3b731b78296b1a5ba74a174817492a882a6829671b471a4a894a694a9749874)) = box30336_6_gram22_run0 := by decide +kernel

private theorem box30336_6_gram22_run : box30336_6_gram21_left.bind (run row30336Orientation.signs 22 0x817381a22130312032a821a8a3b731b78296b1a5ba74a174817492a882a6829671b471a4a894a694a9749874) = box30336_6_gram22_run0 :=
  box30336_6_gram22_run0_eq

def box30336_6_gram22 : Tree 12 := .close 22 0x817381a22130312032a821a8a3b731b78296b1a5ba74a174817492a882a6829671b471a4a894a694a9749874
private theorem box30336_6_gram22_checked : box30336_6_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram22_run (by decide +kernel)

private def box30336_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram21_right.bind (run row30336Orientation.signs 32 0x9286928482a33291427142312130312072a842a832a821a8829642969286938492a382a3321032a821a8a3b731b743878296b1a571b4ba74817492a843b7b487938782a6829671a4a894a9749874a174))).map Grid.toRows)
private def box30336_6_gram23_run0 : Option (Grid 12) := box30336_6_gram23_run0Rows.map Grid.ofRows
private theorem box30336_6_gram23_run0_eq : (box30336_6_gram21_right.bind (run row30336Orientation.signs 32 0x9286928482a33291427142312130312072a842a832a821a8829642969286938492a382a3321032a821a8a3b731b743878296b1a571b4ba74817492a843b7b487938782a6829671a4a894a9749874a174)) = box30336_6_gram23_run0 := by decide +kernel

private def box30336_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram23_run0.bind (run row30336Orientation.signs 8 0x9286928482a332914271423121303120))).map Grid.toRows)
private def box30336_6_gram23_run32 : Option (Grid 12) := box30336_6_gram23_run32Rows.map Grid.ofRows
private theorem box30336_6_gram23_run32_eq : (box30336_6_gram23_run0.bind (run row30336Orientation.signs 8 0x9286928482a332914271423121303120)) = box30336_6_gram23_run32 := by decide +kernel

private theorem box30336_6_gram23_run : box30336_6_gram21_right.bind (run row30336Orientation.signs 40 0x9286928482a33291427142312130312072a842a832a821a8829642969286938492a382a3321032a821a8a3b731b743878296b1a571b4ba74817492a843b7b487938782a6829671a4a894a9749874a174) = box30336_6_gram23_run32 :=
  run_from_eq row30336Orientation.signs 32 8 0x9286928482a33291427142312130312072a842a832a821a8829642969286938492a382a3321032a821a8a3b731b743878296b1a571b4ba74817492a843b7b487938782a6829671a4a894a9749874a174 box30336_6_gram23_run0_eq (box30336_6_gram23_run32_eq)

def box30336_6_gram23 : Tree 12 := .close 40 0x9286928482a33291427142312130312072a842a832a821a8829642969286938492a382a3321032a821a8a3b731b743878296b1a571b4ba74817492a843b7b487938782a6829671a4a894a9749874a174
private theorem box30336_6_gram23_checked : box30336_6_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram23_run (by decide +kernel)

def box30336_6_gram21 : Tree 12 := .split 7 0x92a39387987498a7a687b387a874 4 7 (-78285928836312) box30336_6_gram22 box30336_6_gram23
private theorem box30336_6_gram21_checked : box30336_6_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram21_run box30336_6_gram21_left_eq box30336_6_gram21_right_eq box30336_6_gram22_checked box30336_6_gram23_checked

private def box30336_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram20_right.bind (run row30336Orientation.signs 5 0xa694ba87a6876487b387))).map Grid.toRows)
private def box30336_6_gram24_run0 : Option (Grid 12) := box30336_6_gram24_run0Rows.map Grid.ofRows
private theorem box30336_6_gram24_run0_eq : (box30336_6_gram20_right.bind (run row30336Orientation.signs 5 0xa694ba87a6876487b387)) = box30336_6_gram24_run0 := by decide +kernel

private theorem box30336_6_gram24_run : box30336_6_gram20_right.bind (run row30336Orientation.signs 5 0xa694ba87a6876487b387) = box30336_6_gram24_run0 :=
  box30336_6_gram24_run0_eq

private def box30336_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram24_run0 0 0 4 7 (-78285928836312) false).map Grid.toRows)
private def box30336_6_gram24_left : Option (Grid 12) := box30336_6_gram24_leftRows.map Grid.ofRows
private theorem box30336_6_gram24_left_eq : splitChild? row30336Orientation.signs box30336_6_gram24_run0 0 0 4 7 (-78285928836312) false = box30336_6_gram24_left := by decide +kernel

private def box30336_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram24_run0 0 0 4 7 (-78285928836312) true).map Grid.toRows)
private def box30336_6_gram24_right : Option (Grid 12) := box30336_6_gram24_rightRows.map Grid.ofRows
private theorem box30336_6_gram24_right_eq : splitChild? row30336Orientation.signs box30336_6_gram24_run0 0 0 4 7 (-78285928836312) true = box30336_6_gram24_right := by decide +kernel

private def box30336_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram24_left.bind (run row30336Orientation.signs 32 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2a632a051502132a02130612072a882a632a6a69476946184a174817460a36032a0515021213032a8a3b731b7648782a6b1a571b491a471a4a694ba74a974a174))).map Grid.toRows)
private def box30336_6_gram25_run0 : Option (Grid 12) := box30336_6_gram25_run0Rows.map Grid.ofRows
private theorem box30336_6_gram25_run0_eq : (box30336_6_gram24_left.bind (run row30336Orientation.signs 32 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2a632a051502132a02130612072a882a632a6a69476946184a174817460a36032a0515021213032a8a3b731b7648782a6b1a571b491a471a4a694ba74a974a174)) = box30336_6_gram25_run0 := by decide +kernel

private def box30336_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram25_run0.bind (run row30336Orientation.signs 23 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2))).map Grid.toRows)
private def box30336_6_gram25_run32 : Option (Grid 12) := box30336_6_gram25_run32Rows.map Grid.ofRows
private theorem box30336_6_gram25_run32_eq : (box30336_6_gram25_run0.bind (run row30336Orientation.signs 23 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2)) = box30336_6_gram25_run32 := by decide +kernel

private theorem box30336_6_gram25_run : box30336_6_gram24_left.bind (run row30336Orientation.signs 55 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2a632a051502132a02130612072a882a632a6a69476946184a174817460a36032a0515021213032a8a3b731b7648782a6b1a571b491a471a4a694ba74a974a174) = box30336_6_gram25_run32 :=
  run_from_eq row30336Orientation.signs 32 23 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2a632a051502132a02130612072a882a632a6a69476946184a174817460a36032a0515021213032a8a3b731b7648782a6b1a571b491a471a4a694ba74a974a174 box30336_6_gram25_run0_eq (box30336_6_gram25_run32_eq)

def box30336_6_gram25 : Tree 12 := .close 55 0x7241723121303120321032a842a782a672a64286217682a372837263a632769132a061202176617460a3a06360a2a632a051502132a02130612072a882a632a6a69476946184a174817460a36032a0515021213032a8a3b731b7648782a6b1a571b491a471a4a694ba74a974a174
private theorem box30336_6_gram25_checked : box30336_6_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram25_run (by decide +kernel)

private def box30336_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram24_right.bind (run row30336Orientation.signs 32 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130612063a832a860a8a3b731b7b1a571b4ba74617480a36032a0515021213072a832a8a3b731b798a7b48782a6b1a571a476946184ba74a974a8749874a1748174))).map Grid.toRows)
private def box30336_6_gram26_run0 : Option (Grid 12) := box30336_6_gram26_run0Rows.map Grid.ofRows
private theorem box30336_6_gram26_run0_eq : (box30336_6_gram24_right.bind (run row30336Orientation.signs 32 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130612063a832a860a8a3b731b7b1a571b4ba74617480a36032a0515021213072a832a8a3b731b798a7b48782a6b1a571a476946184ba74a974a8749874a1748174)) = box30336_6_gram26_run0 := by decide +kernel

private def box30336_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram26_run0.bind (run row30336Orientation.signs 32 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130))).map Grid.toRows)
private def box30336_6_gram26_run32 : Option (Grid 12) := box30336_6_gram26_run32Rows.map Grid.ofRows
private theorem box30336_6_gram26_run32_eq : (box30336_6_gram26_run0.bind (run row30336Orientation.signs 32 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130)) = box30336_6_gram26_run32 := by decide +kernel

private def box30336_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram26_run32.bind (run row30336Orientation.signs 16 0x716331a2a142714261327691427132a021306120312063a872a832a860a84287))).map Grid.toRows)
private def box30336_6_gram26_run64 : Option (Grid 12) := box30336_6_gram26_run64Rows.map Grid.ofRows
private theorem box30336_6_gram26_run64_eq : (box30336_6_gram26_run32.bind (run row30336Orientation.signs 16 0x716331a2a142714261327691427132a021306120312063a872a832a860a84287)) = box30336_6_gram26_run64 := by decide +kernel

private theorem box30336_6_gram26_run : box30336_6_gram24_right.bind (run row30336Orientation.signs 80 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130612063a832a860a8a3b731b7b1a571b4ba74617480a36032a0515021213072a832a8a3b731b798a7b48782a6b1a571a476946184ba74a974a8749874a1748174) = box30336_6_gram26_run64 :=
  run_from_eq row30336Orientation.signs 32 48 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130612063a832a860a8a3b731b7b1a571b4ba74617480a36032a0515021213072a832a8a3b731b798a7b48782a6b1a571a476946184ba74a974a8749874a1748174 box30336_6_gram26_run0_eq (run_from_eq row30336Orientation.signs 32 16 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130 box30336_6_gram26_run32_eq (box30336_6_gram26_run64_eq))

def box30336_6_gram26 : Tree 12 := .close 80 0x716331a2a142714261327691427132a021306120312063a872a832a860a8428782a6219692864286617482a3a0636172a63260327691a051502132a02130612063a892a872a832a882a62176617482a3a063a63260327691a051502132a02130612063a832a860a8a3b731b7b1a571b4ba74617480a36032a0515021213072a832a8a3b731b798a7b48782a6b1a571a476946184ba74a974a8749874a1748174
private theorem box30336_6_gram26_checked : box30336_6_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram26_run (by decide +kernel)

def box30336_6_gram24 : Tree 12 := .split 5 0xa694ba87a6876487b387 4 7 (-78285928836312) box30336_6_gram25 box30336_6_gram26
private theorem box30336_6_gram24_checked : box30336_6_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram24_run box30336_6_gram24_left_eq box30336_6_gram24_right_eq box30336_6_gram25_checked box30336_6_gram26_checked

def box30336_6_gram20 : Tree 12 := .split 4 0xa19771a4ba94a974 7 8 (89930292986377) box30336_6_gram21 box30336_6_gram24
private theorem box30336_6_gram20_checked : box30336_6_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram20_run box30336_6_gram20_left_eq box30336_6_gram20_right_eq box30336_6_gram21_checked box30336_6_gram24_checked

def box30336_6_gram14 : Tree 12 := .split 2 0xa6946487 4 7 (-89930292986378) box30336_6_gram15 box30336_6_gram20
private theorem box30336_6_gram14_checked : box30336_6_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram14_run box30336_6_gram14_left_eq box30336_6_gram14_right_eq box30336_6_gram15_checked box30336_6_gram20_checked

def box30336_6_gram10 : Tree 12 := .split 3 0xa19771b4a974 7 8 (66641564686244) box30336_6_gram11 box30336_6_gram14
private theorem box30336_6_gram10_checked : box30336_6_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram10_run box30336_6_gram10_left_eq box30336_6_gram10_right_eq box30336_6_gram11_checked box30336_6_gram14_checked

private def box30336_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram9_right.bind (run row30336Orientation.signs 19 0x71b491a4a174817474a971b4a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_6_gram27_run0 : Option (Grid 12) := box30336_6_gram27_run0Rows.map Grid.ofRows
private theorem box30336_6_gram27_run0_eq : (box30336_6_gram9_right.bind (run row30336Orientation.signs 19 0x71b491a4a174817474a971b4a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974)) = box30336_6_gram27_run0 := by decide +kernel

private theorem box30336_6_gram27_run : box30336_6_gram9_right.bind (run row30336Orientation.signs 19 0x71b491a4a174817474a971b4a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974) = box30336_6_gram27_run0 :=
  box30336_6_gram27_run0_eq

private def box30336_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram27_run0 0 0 7 8 (66641564686244) false).map Grid.toRows)
private def box30336_6_gram27_left : Option (Grid 12) := box30336_6_gram27_leftRows.map Grid.ofRows
private theorem box30336_6_gram27_left_eq : splitChild? row30336Orientation.signs box30336_6_gram27_run0 0 0 7 8 (66641564686244) false = box30336_6_gram27_left := by decide +kernel

private def box30336_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram27_run0 0 0 7 8 (66641564686244) true).map Grid.toRows)
private def box30336_6_gram27_right : Option (Grid 12) := box30336_6_gram27_rightRows.map Grid.ofRows
private theorem box30336_6_gram27_right_eq : splitChild? row30336Orientation.signs box30336_6_gram27_run0 0 0 7 8 (66641564686244) true = box30336_6_gram27_right := by decide +kernel

private def box30336_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram27_left.bind (run row30336Orientation.signs 16 0x928692a382a3321031b993a821a8a3b7b3878296b1a5a894ba74987481749871))).map Grid.toRows)
private def box30336_6_gram28_run0 : Option (Grid 12) := box30336_6_gram28_run0Rows.map Grid.ofRows
private theorem box30336_6_gram28_run0_eq : (box30336_6_gram27_left.bind (run row30336Orientation.signs 16 0x928692a382a3321031b993a821a8a3b7b3878296b1a5a894ba74987481749871)) = box30336_6_gram28_run0 := by decide +kernel

private theorem box30336_6_gram28_run : box30336_6_gram27_left.bind (run row30336Orientation.signs 16 0x928692a382a3321031b993a821a8a3b7b3878296b1a5a894ba74987481749871) = box30336_6_gram28_run0 :=
  box30336_6_gram28_run0_eq

def box30336_6_gram28 : Tree 12 := .close 16 0x928692a382a3321031b993a821a8a3b7b3878296b1a5a894ba74987481749871
private theorem box30336_6_gram28_checked : box30336_6_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram28_run (by decide +kernel)

private def box30336_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram27_right.bind (run row30336Orientation.signs 18 0xa69498a76487b1a571b4a69374a9ba74a974a874937482a374a9a3b743b7b387ba74a974))).map Grid.toRows)
private def box30336_6_gram29_run0 : Option (Grid 12) := box30336_6_gram29_run0Rows.map Grid.ofRows
private theorem box30336_6_gram29_run0_eq : (box30336_6_gram27_right.bind (run row30336Orientation.signs 18 0xa69498a76487b1a571b4a69374a9ba74a974a874937482a374a9a3b743b7b387ba74a974)) = box30336_6_gram29_run0 := by decide +kernel

private theorem box30336_6_gram29_run : box30336_6_gram27_right.bind (run row30336Orientation.signs 18 0xa69498a76487b1a571b4a69374a9ba74a974a874937482a374a9a3b743b7b387ba74a974) = box30336_6_gram29_run0 :=
  box30336_6_gram29_run0_eq

private def box30336_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram29_run0 0 0 7 8 (89930292986377) false).map Grid.toRows)
private def box30336_6_gram29_left : Option (Grid 12) := box30336_6_gram29_leftRows.map Grid.ofRows
private theorem box30336_6_gram29_left_eq : splitChild? row30336Orientation.signs box30336_6_gram29_run0 0 0 7 8 (89930292986377) false = box30336_6_gram29_left := by decide +kernel

private def box30336_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram29_run0 0 0 7 8 (89930292986377) true).map Grid.toRows)
private def box30336_6_gram29_right : Option (Grid 12) := box30336_6_gram29_rightRows.map Grid.ofRows
private theorem box30336_6_gram29_right_eq : splitChild? row30336Orientation.signs box30336_6_gram29_run0 0 0 7 8 (89930292986377) true = box30336_6_gram29_right := by decide +kernel

private def box30336_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram29_left.bind (run row30336Orientation.signs 16 0xa86363a2a632321031b993a863a821a8a698b9a7ba87b38782a6a89498748174))).map Grid.toRows)
private def box30336_6_gram30_run0 : Option (Grid 12) := box30336_6_gram30_run0Rows.map Grid.ofRows
private theorem box30336_6_gram30_run0_eq : (box30336_6_gram29_left.bind (run row30336Orientation.signs 16 0xa86363a2a632321031b993a863a821a8a698b9a7ba87b38782a6a89498748174)) = box30336_6_gram30_run0 := by decide +kernel

private theorem box30336_6_gram30_run : box30336_6_gram29_left.bind (run row30336Orientation.signs 16 0xa86363a2a632321031b993a863a821a8a698b9a7ba87b38782a6a89498748174) = box30336_6_gram30_run0 :=
  box30336_6_gram30_run0_eq

def box30336_6_gram30 : Tree 12 := .close 16 0xa86363a2a632321031b993a863a821a8a698b9a7ba87b38782a6a89498748174
private theorem box30336_6_gram30_checked : box30336_6_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram30_run (by decide +kernel)

private def box30336_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram29_right.bind (run row30336Orientation.signs 24 0x321032a82198a3b731b782a69286b1a571b4ba7482a32130321092a821a8a698a3b731b7b487b38782a6a89498748174))).map Grid.toRows)
private def box30336_6_gram31_run0 : Option (Grid 12) := box30336_6_gram31_run0Rows.map Grid.ofRows
private theorem box30336_6_gram31_run0_eq : (box30336_6_gram29_right.bind (run row30336Orientation.signs 24 0x321032a82198a3b731b782a69286b1a571b4ba7482a32130321092a821a8a698a3b731b7b487b38782a6a89498748174)) = box30336_6_gram31_run0 := by decide +kernel

private theorem box30336_6_gram31_run : box30336_6_gram29_right.bind (run row30336Orientation.signs 24 0x321032a82198a3b731b782a69286b1a571b4ba7482a32130321092a821a8a698a3b731b7b487b38782a6a89498748174) = box30336_6_gram31_run0 :=
  box30336_6_gram31_run0_eq

def box30336_6_gram31 : Tree 12 := .close 24 0x321032a82198a3b731b782a69286b1a571b4ba7482a32130321092a821a8a698a3b731b7b487b38782a6a89498748174
private theorem box30336_6_gram31_checked : box30336_6_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram31_run (by decide +kernel)

def box30336_6_gram29 : Tree 12 := .split 18 0xa69498a76487b1a571b4a69374a9ba74a974a874937482a374a9a3b743b7b387ba74a974 7 8 (89930292986377) box30336_6_gram30 box30336_6_gram31
private theorem box30336_6_gram29_checked : box30336_6_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram29_run box30336_6_gram29_left_eq box30336_6_gram29_right_eq box30336_6_gram30_checked box30336_6_gram31_checked

def box30336_6_gram27 : Tree 12 := .split 19 0x71b491a4a174817474a971b4a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974 7 8 (66641564686244) box30336_6_gram28 box30336_6_gram29
private theorem box30336_6_gram27_checked : box30336_6_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram27_run box30336_6_gram27_left_eq box30336_6_gram27_right_eq box30336_6_gram28_checked box30336_6_gram29_checked

def box30336_6_gram9 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box30336_6_gram10 box30336_6_gram27
private theorem box30336_6_gram9_checked : box30336_6_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram9_run box30336_6_gram9_left_eq box30336_6_gram9_right_eq box30336_6_gram10_checked box30336_6_gram27_checked

private def box30336_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram8_right.bind (run row30336Orientation.signs 3 0x75a872a8a687))).map Grid.toRows)
private def box30336_6_gram32_run0 : Option (Grid 12) := box30336_6_gram32_run0Rows.map Grid.ofRows
private theorem box30336_6_gram32_run0_eq : (box30336_6_gram8_right.bind (run row30336Orientation.signs 3 0x75a872a8a687)) = box30336_6_gram32_run0 := by decide +kernel

private theorem box30336_6_gram32_run : box30336_6_gram8_right.bind (run row30336Orientation.signs 3 0x75a872a8a687) = box30336_6_gram32_run0 :=
  box30336_6_gram32_run0_eq

private def box30336_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram32_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box30336_6_gram32_left : Option (Grid 12) := box30336_6_gram32_leftRows.map Grid.ofRows
private theorem box30336_6_gram32_left_eq : splitChild? row30336Orientation.signs box30336_6_gram32_run0 0 0 4 7 (-66641564686245) false = box30336_6_gram32_left := by decide +kernel

private def box30336_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram32_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box30336_6_gram32_right : Option (Grid 12) := box30336_6_gram32_rightRows.map Grid.ofRows
private theorem box30336_6_gram32_right_eq : splitChild? row30336Orientation.signs box30336_6_gram32_run0 0 0 4 7 (-66641564686245) true = box30336_6_gram32_right := by decide +kernel

private def box30336_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram32_left.bind (run row30336Orientation.signs 10 0x7286a19782a671a4a6946184a197648771b4a974))).map Grid.toRows)
private def box30336_6_gram33_run0 : Option (Grid 12) := box30336_6_gram33_run0Rows.map Grid.ofRows
private theorem box30336_6_gram33_run0_eq : (box30336_6_gram32_left.bind (run row30336Orientation.signs 10 0x7286a19782a671a4a6946184a197648771b4a974)) = box30336_6_gram33_run0 := by decide +kernel

private theorem box30336_6_gram33_run : box30336_6_gram32_left.bind (run row30336Orientation.signs 10 0x7286a19782a671a4a6946184a197648771b4a974) = box30336_6_gram33_run0 :=
  box30336_6_gram33_run0_eq

private def box30336_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram33_run0 0 0 7 8 (136737825813582) false).map Grid.toRows)
private def box30336_6_gram33_left : Option (Grid 12) := box30336_6_gram33_leftRows.map Grid.ofRows
private theorem box30336_6_gram33_left_eq : splitChild? row30336Orientation.signs box30336_6_gram33_run0 0 0 7 8 (136737825813582) false = box30336_6_gram33_left := by decide +kernel

private def box30336_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram33_run0 0 0 7 8 (136737825813582) true).map Grid.toRows)
private def box30336_6_gram33_right : Option (Grid 12) := box30336_6_gram33_rightRows.map Grid.ofRows
private theorem box30336_6_gram33_right_eq : splitChild? row30336Orientation.signs box30336_6_gram33_run0 0 0 7 8 (136737825813582) true = box30336_6_gram33_right := by decide +kernel

private def box30336_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram33_left.bind (run row30336Orientation.signs 4 0x76a853b7ba87b387))).map Grid.toRows)
private def box30336_6_gram34_run0 : Option (Grid 12) := box30336_6_gram34_run0Rows.map Grid.ofRows
private theorem box30336_6_gram34_run0_eq : (box30336_6_gram33_left.bind (run row30336Orientation.signs 4 0x76a853b7ba87b387)) = box30336_6_gram34_run0 := by decide +kernel

private theorem box30336_6_gram34_run : box30336_6_gram33_left.bind (run row30336Orientation.signs 4 0x76a853b7ba87b387) = box30336_6_gram34_run0 :=
  box30336_6_gram34_run0_eq

private def box30336_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram34_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box30336_6_gram34_left : Option (Grid 12) := box30336_6_gram34_leftRows.map Grid.ofRows
private theorem box30336_6_gram34_left_eq : splitChild? row30336Orientation.signs box30336_6_gram34_run0 0 0 4 7 (-89930292986378) false = box30336_6_gram34_left := by decide +kernel

private def box30336_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram34_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box30336_6_gram34_right : Option (Grid 12) := box30336_6_gram34_rightRows.map Grid.ofRows
private theorem box30336_6_gram34_right_eq : splitChild? row30336Orientation.signs box30336_6_gram34_run0 0 0 4 7 (-89930292986378) true = box30336_6_gram34_right := by decide +kernel

private def box30336_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram34_left.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_6_gram35_run0 : Option (Grid 12) := box30336_6_gram35_run0Rows.map Grid.ofRows
private theorem box30336_6_gram35_run0_eq : (box30336_6_gram34_left.bind (run row30336Orientation.signs 1 0x6487)) = box30336_6_gram35_run0 := by decide +kernel

private theorem box30336_6_gram35_run : box30336_6_gram34_left.bind (run row30336Orientation.signs 1 0x6487) = box30336_6_gram35_run0 :=
  box30336_6_gram35_run0_eq

def box30336_6_gram35 : Tree 12 := .close 1 0x6487
private theorem box30336_6_gram35_checked : box30336_6_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram35_run (by decide +kernel)

private def box30336_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram34_right.bind (run row30336Orientation.signs 32 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632603232a0a063605263b892a865a3b69153206172a051502121303120321063a832a8a3b731b7b9a7b1a571a4ba74a17443b7a197217671a4ba94a97498746174))).map Grid.toRows)
private def box30336_6_gram36_run0 : Option (Grid 12) := box30336_6_gram36_run0Rows.map Grid.ofRows
private theorem box30336_6_gram36_run0_eq : (box30336_6_gram34_right.bind (run row30336Orientation.signs 32 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632603232a0a063605263b892a865a3b69153206172a051502121303120321063a832a8a3b731b7b9a7b1a571a4ba74a17443b7a197217671a4ba94a97498746174)) = box30336_6_gram36_run0 := by decide +kernel

private def box30336_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram36_run0.bind (run row30336Orientation.signs 17 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632))).map Grid.toRows)
private def box30336_6_gram36_run32 : Option (Grid 12) := box30336_6_gram36_run32Rows.map Grid.ofRows
private theorem box30336_6_gram36_run32_eq : (box30336_6_gram36_run0.bind (run row30336Orientation.signs 17 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632)) = box30336_6_gram36_run32 := by decide +kernel

private theorem box30336_6_gram36_run : box30336_6_gram34_right.bind (run row30336Orientation.signs 49 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632603232a0a063605263b892a865a3b69153206172a051502121303120321063a832a8a3b731b7b9a7b1a571a4ba74a17443b7a197217671a4ba94a97498746174) = box30336_6_gram36_run32 :=
  run_from_eq row30336Orientation.signs 32 17 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632603232a0a063605263b892a865a3b69153206172a051502121303120321063a832a8a3b731b7b9a7b1a571a4ba74a17443b7a197217671a4ba94a97498746174 box30336_6_gram36_run0_eq (box30336_6_gram36_run32_eq)

def box30336_6_gram36 : Tree 12 := .close 49 0x432132a021703120328782a672a670a642962196927672837083a263726380a2a632603232a0a063605263b892a865a3b69153206172a051502121303120321063a832a8a3b731b7b9a7b1a571a4ba74a17443b7a197217671a4ba94a97498746174
private theorem box30336_6_gram36_checked : box30336_6_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram36_run (by decide +kernel)

def box30336_6_gram34 : Tree 12 := .split 4 0x76a853b7ba87b387 4 7 (-89930292986378) box30336_6_gram35 box30336_6_gram36
private theorem box30336_6_gram34_checked : box30336_6_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram34_run box30336_6_gram34_left_eq box30336_6_gram34_right_eq box30336_6_gram35_checked box30336_6_gram36_checked

private def box30336_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram33_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_6_gram37_run0 : Option (Grid 12) := box30336_6_gram37_run0Rows.map Grid.ofRows
private theorem box30336_6_gram37_run0_eq : (box30336_6_gram33_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_6_gram37_run0 := by decide +kernel

private theorem box30336_6_gram37_run : box30336_6_gram33_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_6_gram37_run0 :=
  box30336_6_gram37_run0_eq

def box30336_6_gram37 : Tree 12 := .close 1 0x6487
private theorem box30336_6_gram37_checked : box30336_6_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram37_run (by decide +kernel)

def box30336_6_gram33 : Tree 12 := .split 10 0x7286a19782a671a4a6946184a197648771b4a974 7 8 (136737825813582) box30336_6_gram34 box30336_6_gram37
private theorem box30336_6_gram33_checked : box30336_6_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram33_run box30336_6_gram33_left_eq box30336_6_gram33_right_eq box30336_6_gram34_checked box30336_6_gram37_checked

private def box30336_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram32_right.bind (run row30336Orientation.signs 32 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276b1a571b4a6947694a97474a9648787a682a67286a694ba74a97474a9a97474a9a197648782a6429671b4a694a97474a992a86487a974987474a9ba947194a974))).map Grid.toRows)
private def box30336_6_gram38_run0 : Option (Grid 12) := box30336_6_gram38_run0Rows.map Grid.ofRows
private theorem box30336_6_gram38_run0_eq : (box30336_6_gram32_right.bind (run row30336Orientation.signs 32 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276b1a571b4a6947694a97474a9648787a682a67286a694ba74a97474a9a97474a9a197648782a6429671b4a694a97474a992a86487a974987474a9ba947194a974)) = box30336_6_gram38_run0 := by decide +kernel

private def box30336_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram38_run0.bind (run row30336Orientation.signs 32 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276))).map Grid.toRows)
private def box30336_6_gram38_run32 : Option (Grid 12) := box30336_6_gram38_run32Rows.map Grid.ofRows
private theorem box30336_6_gram38_run32_eq : (box30336_6_gram38_run0.bind (run row30336Orientation.signs 32 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276)) = box30336_6_gram38_run32 := by decide +kernel

private def box30336_6_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram38_run32.bind (run row30336Orientation.signs 3 0x74a932a8a3b7))).map Grid.toRows)
private def box30336_6_gram38_run64 : Option (Grid 12) := box30336_6_gram38_run64Rows.map Grid.ofRows
private theorem box30336_6_gram38_run64_eq : (box30336_6_gram38_run32.bind (run row30336Orientation.signs 3 0x74a932a8a3b7)) = box30336_6_gram38_run64 := by decide +kernel

private theorem box30336_6_gram38_run : box30336_6_gram32_right.bind (run row30336Orientation.signs 67 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276b1a571b4a6947694a97474a9648787a682a67286a694ba74a97474a9a97474a9a197648782a6429671b4a694a97474a992a86487a974987474a9ba947194a974) = box30336_6_gram38_run64 :=
  run_from_eq row30336Orientation.signs 32 35 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276b1a571b4a6947694a97474a9648787a682a67286a694ba74a97474a9a97474a9a197648782a6429671b4a694a97474a992a86487a974987474a9ba947194a974 box30336_6_gram38_run0_eq (run_from_eq row30336Orientation.signs 32 3 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276 box30336_6_gram38_run32_eq (box30336_6_gram38_run64_eq))

private def box30336_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram38_run64 0 0 7 8 (137227475481839) false).map Grid.toRows)
private def box30336_6_gram38_left : Option (Grid 12) := box30336_6_gram38_leftRows.map Grid.ofRows
private theorem box30336_6_gram38_left_eq : splitChild? row30336Orientation.signs box30336_6_gram38_run64 0 0 7 8 (137227475481839) false = box30336_6_gram38_left := by decide +kernel

private def box30336_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram38_run64 0 0 7 8 (137227475481839) true).map Grid.toRows)
private def box30336_6_gram38_right : Option (Grid 12) := box30336_6_gram38_rightRows.map Grid.ofRows
private theorem box30336_6_gram38_right_eq : splitChild? row30336Orientation.signs box30336_6_gram38_run64 0 0 7 8 (137227475481839) true = box30336_6_gram38_right := by decide +kernel

private def box30336_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram38_left.bind (run row30336Orientation.signs 10 0x72a6a2b5a694ba74b27472838273427121303210))).map Grid.toRows)
private def box30336_6_gram39_run0 : Option (Grid 12) := box30336_6_gram39_run0Rows.map Grid.ofRows
private theorem box30336_6_gram39_run0_eq : (box30336_6_gram38_left.bind (run row30336Orientation.signs 10 0x72a6a2b5a694ba74b27472838273427121303210)) = box30336_6_gram39_run0 := by decide +kernel

private theorem box30336_6_gram39_run : box30336_6_gram38_left.bind (run row30336Orientation.signs 10 0x72a6a2b5a694ba74b27472838273427121303210) = box30336_6_gram39_run0 :=
  box30336_6_gram39_run0_eq

def box30336_6_gram39 : Tree 12 := .close 10 0x72a6a2b5a694ba74b27472838273427121303210
private theorem box30336_6_gram39_checked : box30336_6_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram39_run (by decide +kernel)

private def box30336_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram38_right.bind (run row30336Orientation.signs 1 0x8674))).map Grid.toRows)
private def box30336_6_gram40_run0 : Option (Grid 12) := box30336_6_gram40_run0Rows.map Grid.ofRows
private theorem box30336_6_gram40_run0_eq : (box30336_6_gram38_right.bind (run row30336Orientation.signs 1 0x8674)) = box30336_6_gram40_run0 := by decide +kernel

private theorem box30336_6_gram40_run : box30336_6_gram38_right.bind (run row30336Orientation.signs 1 0x8674) = box30336_6_gram40_run0 :=
  box30336_6_gram40_run0_eq

def box30336_6_gram40 : Tree 12 := .close 1 0x8674
private theorem box30336_6_gram40_checked : box30336_6_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram40_run (by decide +kernel)

def box30336_6_gram38 : Tree 12 := .split 67 0x74a932a8a3b731b76487b38787a682a62176b1a571b4a6947694ba74a97461747263321074a9b3a87286217671b47694ba74a974617431b76487b38774a9b3a882a672864276b1a571b4a6947694a97474a9648787a682a67286a694ba74a97474a9a97474a9a197648782a6429671b4a694a97474a992a86487a974987474a9ba947194a974 7 8 (137227475481839) box30336_6_gram39 box30336_6_gram40
private theorem box30336_6_gram38_checked : box30336_6_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram38_run box30336_6_gram38_left_eq box30336_6_gram38_right_eq box30336_6_gram39_checked box30336_6_gram40_checked

def box30336_6_gram32 : Tree 12 := .split 3 0x75a872a8a687 4 7 (-66641564686245) box30336_6_gram33 box30336_6_gram38
private theorem box30336_6_gram32_checked : box30336_6_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram32_run box30336_6_gram32_left_eq box30336_6_gram32_right_eq box30336_6_gram33_checked box30336_6_gram38_checked

def box30336_6_gram8 : Tree 12 := .split 1 0x7194 7 8 (113219021286510) box30336_6_gram9 box30336_6_gram32
theorem box30336_6_gram8_checked : box30336_6_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram8_run box30336_6_gram8_left_eq box30336_6_gram8_right_eq box30336_6_gram9_checked box30336_6_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
