module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds

/-! # Gram checks for row 30336 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30336_8_gram7_run : box30336_8_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_8_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_8_gram6_left

private def box30336_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram6_left 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box30336_8_gram7_left : Option (Grid 12) := box30336_8_gram7_leftRows.map Grid.ofRows
private theorem box30336_8_gram7_left_eq : splitChild? row30336Orientation.signs box30336_8_gram6_left 0 0 4 7 (-68451477373796) false = box30336_8_gram7_left := by decide +kernel

private def box30336_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram6_left 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box30336_8_gram7_right : Option (Grid 12) := box30336_8_gram7_rightRows.map Grid.ofRows
private theorem box30336_8_gram7_right_eq : splitChild? row30336Orientation.signs box30336_8_gram6_left 0 0 4 7 (-68451477373796) true = box30336_8_gram7_right := by decide +kernel

private def box30336_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram7_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b4a974))).map Grid.toRows)
private def box30336_8_gram8_run0 : Option (Grid 12) := box30336_8_gram8_run0Rows.map Grid.ofRows
private theorem box30336_8_gram8_run0_eq : (box30336_8_gram7_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b4a974)) = box30336_8_gram8_run0 := by decide +kernel

private theorem box30336_8_gram8_run : box30336_8_gram7_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b4a974) = box30336_8_gram8_run0 :=
  box30336_8_gram8_run0_eq

private def box30336_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram8_run0 0 0 7 8 (68451477373796) false).map Grid.toRows)
private def box30336_8_gram8_left : Option (Grid 12) := box30336_8_gram8_leftRows.map Grid.ofRows
private theorem box30336_8_gram8_left_eq : splitChild? row30336Orientation.signs box30336_8_gram8_run0 0 0 7 8 (68451477373796) false = box30336_8_gram8_left := by decide +kernel

private def box30336_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram8_run0 0 0 7 8 (68451477373796) true).map Grid.toRows)
private def box30336_8_gram8_right : Option (Grid 12) := box30336_8_gram8_rightRows.map Grid.ofRows
private theorem box30336_8_gram8_right_eq : splitChild? row30336Orientation.signs box30336_8_gram8_run0 0 0 7 8 (68451477373796) true = box30336_8_gram8_right := by decide +kernel

private def box30336_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram8_left.bind (run row30336Orientation.signs 18 0xba87a687b48787b36487b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387))).map Grid.toRows)
private def box30336_8_gram9_run0 : Option (Grid 12) := box30336_8_gram9_run0Rows.map Grid.ofRows
private theorem box30336_8_gram9_run0_eq : (box30336_8_gram8_left.bind (run row30336Orientation.signs 18 0xba87a687b48787b36487b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387)) = box30336_8_gram9_run0 := by decide +kernel

private theorem box30336_8_gram9_run : box30336_8_gram8_left.bind (run row30336Orientation.signs 18 0xba87a687b48787b36487b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387) = box30336_8_gram9_run0 :=
  box30336_8_gram9_run0_eq

private def box30336_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram9_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box30336_8_gram9_left : Option (Grid 12) := box30336_8_gram9_leftRows.map Grid.ofRows
private theorem box30336_8_gram9_left_eq : splitChild? row30336Orientation.signs box30336_8_gram9_run0 0 0 4 7 (-91561698861648) false = box30336_8_gram9_left := by decide +kernel

private def box30336_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram9_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box30336_8_gram9_right : Option (Grid 12) := box30336_8_gram9_rightRows.map Grid.ofRows
private theorem box30336_8_gram9_right_eq : splitChild? row30336Orientation.signs box30336_8_gram9_run0 0 0 4 7 (-91561698861648) true = box30336_8_gram9_right := by decide +kernel

private def box30336_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram9_left.bind (run row30336Orientation.signs 29 0x91866172729192717251213075ba76a872a832a821a8a3b7a1b781b731b7ba87618782a6b1a571b491a471a4a894a69476946184a97498748174))).map Grid.toRows)
private def box30336_8_gram10_run0 : Option (Grid 12) := box30336_8_gram10_run0Rows.map Grid.ofRows
private theorem box30336_8_gram10_run0_eq : (box30336_8_gram9_left.bind (run row30336Orientation.signs 29 0x91866172729192717251213075ba76a872a832a821a8a3b7a1b781b731b7ba87618782a6b1a571b491a471a4a894a69476946184a97498748174)) = box30336_8_gram10_run0 := by decide +kernel

private theorem box30336_8_gram10_run : box30336_8_gram9_left.bind (run row30336Orientation.signs 29 0x91866172729192717251213075ba76a872a832a821a8a3b7a1b781b731b7ba87618782a6b1a571b491a471a4a894a69476946184a97498748174) = box30336_8_gram10_run0 :=
  box30336_8_gram10_run0_eq

def box30336_8_gram10 : Tree 12 := .close 29 0x91866172729192717251213075ba76a872a832a821a8a3b7a1b781b731b7ba87618782a6b1a571b491a471a4a894a69476946184a97498748174
private theorem box30336_8_gram10_checked : box30336_8_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram10_run (by decide +kernel)

private def box30336_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram9_right.bind (run row30336Orientation.signs 23 0x321032a821988296928692a382a3321031b921a8a3b7a1b7b9a7ba87938782a68296b1a5a894a694a97498748174))).map Grid.toRows)
private def box30336_8_gram11_run0 : Option (Grid 12) := box30336_8_gram11_run0Rows.map Grid.ofRows
private theorem box30336_8_gram11_run0_eq : (box30336_8_gram9_right.bind (run row30336Orientation.signs 23 0x321032a821988296928692a382a3321031b921a8a3b7a1b7b9a7ba87938782a68296b1a5a894a694a97498748174)) = box30336_8_gram11_run0 := by decide +kernel

private theorem box30336_8_gram11_run : box30336_8_gram9_right.bind (run row30336Orientation.signs 23 0x321032a821988296928692a382a3321031b921a8a3b7a1b7b9a7ba87938782a68296b1a5a894a694a97498748174) = box30336_8_gram11_run0 :=
  box30336_8_gram11_run0_eq

def box30336_8_gram11 : Tree 12 := .close 23 0x321032a821988296928692a382a3321031b921a8a3b7a1b7b9a7ba87938782a68296b1a5a894a694a97498748174
private theorem box30336_8_gram11_checked : box30336_8_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram11_run (by decide +kernel)

def box30336_8_gram9 : Tree 12 := .split 18 0xba87a687b48787b36487b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387 4 7 (-91561698861648) box30336_8_gram10 box30336_8_gram11
private theorem box30336_8_gram9_checked : box30336_8_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram9_run box30336_8_gram9_left_eq box30336_8_gram9_right_eq box30336_8_gram10_checked box30336_8_gram11_checked

private def box30336_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram8_right.bind (run row30336Orientation.signs 3 0xa694a6876487))).map Grid.toRows)
private def box30336_8_gram12_run0 : Option (Grid 12) := box30336_8_gram12_run0Rows.map Grid.ofRows
private theorem box30336_8_gram12_run0_eq : (box30336_8_gram8_right.bind (run row30336Orientation.signs 3 0xa694a6876487)) = box30336_8_gram12_run0 := by decide +kernel

private theorem box30336_8_gram12_run : box30336_8_gram8_right.bind (run row30336Orientation.signs 3 0xa694a6876487) = box30336_8_gram12_run0 :=
  box30336_8_gram12_run0_eq

private def box30336_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram12_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box30336_8_gram12_left : Option (Grid 12) := box30336_8_gram12_leftRows.map Grid.ofRows
private theorem box30336_8_gram12_left_eq : splitChild? row30336Orientation.signs box30336_8_gram12_run0 0 0 4 7 (-91561698861648) false = box30336_8_gram12_left := by decide +kernel

private def box30336_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram12_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box30336_8_gram12_right : Option (Grid 12) := box30336_8_gram12_rightRows.map Grid.ofRows
private theorem box30336_8_gram12_right_eq : splitChild? row30336Orientation.signs box30336_8_gram12_run0 0 0 4 7 (-91561698861648) true = box30336_8_gram12_right := by decide +kernel

private def box30336_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram12_left.bind (run row30336Orientation.signs 16 0x75b4547182a675b471b4ba94a694a174b4715471648775b471b491a471a4a974))).map Grid.toRows)
private def box30336_8_gram13_run0 : Option (Grid 12) := box30336_8_gram13_run0Rows.map Grid.ofRows
private theorem box30336_8_gram13_run0_eq : (box30336_8_gram12_left.bind (run row30336Orientation.signs 16 0x75b4547182a675b471b4ba94a694a174b4715471648775b471b491a471a4a974)) = box30336_8_gram13_run0 := by decide +kernel

private theorem box30336_8_gram13_run : box30336_8_gram12_left.bind (run row30336Orientation.signs 16 0x75b4547182a675b471b4ba94a694a174b4715471648775b471b491a471a4a974) = box30336_8_gram13_run0 :=
  box30336_8_gram13_run0_eq

private def box30336_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram13_run0 0 0 7 8 (91561698861648) false).map Grid.toRows)
private def box30336_8_gram13_left : Option (Grid 12) := box30336_8_gram13_leftRows.map Grid.ofRows
private theorem box30336_8_gram13_left_eq : splitChild? row30336Orientation.signs box30336_8_gram13_run0 0 0 7 8 (91561698861648) false = box30336_8_gram13_left := by decide +kernel

private def box30336_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram13_run0 0 0 7 8 (91561698861648) true).map Grid.toRows)
private def box30336_8_gram13_right : Option (Grid 12) := box30336_8_gram13_rightRows.map Grid.ofRows
private theorem box30336_8_gram13_right_eq : splitChild? row30336Orientation.signs box30336_8_gram13_run0 0 0 7 8 (91561698861648) true = box30336_8_gram13_right := by decide +kernel

private def box30336_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram13_left.bind (run row30336Orientation.signs 4 0x81b7ba87a687b387))).map Grid.toRows)
private def box30336_8_gram14_run0 : Option (Grid 12) := box30336_8_gram14_run0Rows.map Grid.ofRows
private theorem box30336_8_gram14_run0_eq : (box30336_8_gram13_left.bind (run row30336Orientation.signs 4 0x81b7ba87a687b387)) = box30336_8_gram14_run0 := by decide +kernel

private theorem box30336_8_gram14_run : box30336_8_gram13_left.bind (run row30336Orientation.signs 4 0x81b7ba87a687b387) = box30336_8_gram14_run0 :=
  box30336_8_gram14_run0_eq

private def box30336_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram14_run0 0 0 4 7 (-103116809605574) false).map Grid.toRows)
private def box30336_8_gram14_left : Option (Grid 12) := box30336_8_gram14_leftRows.map Grid.ofRows
private theorem box30336_8_gram14_left_eq : splitChild? row30336Orientation.signs box30336_8_gram14_run0 0 0 4 7 (-103116809605574) false = box30336_8_gram14_left := by decide +kernel

private def box30336_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram14_run0 0 0 4 7 (-103116809605574) true).map Grid.toRows)
private def box30336_8_gram14_right : Option (Grid 12) := box30336_8_gram14_rightRows.map Grid.ofRows
private theorem box30336_8_gram14_right_eq : splitChild? row30336Orientation.signs box30336_8_gram14_run0 0 0 4 7 (-103116809605574) true = box30336_8_gram14_right := by decide +kernel

private def box30336_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram14_left.bind (run row30336Orientation.signs 20 0x716276917291728192717251213031b7618782a632a6b1a575b471b491a471a4a6946184a9748174))).map Grid.toRows)
private def box30336_8_gram15_run0 : Option (Grid 12) := box30336_8_gram15_run0Rows.map Grid.ofRows
private theorem box30336_8_gram15_run0_eq : (box30336_8_gram14_left.bind (run row30336Orientation.signs 20 0x716276917291728192717251213031b7618782a632a6b1a575b471b491a471a4a6946184a9748174)) = box30336_8_gram15_run0 := by decide +kernel

private theorem box30336_8_gram15_run : box30336_8_gram14_left.bind (run row30336Orientation.signs 20 0x716276917291728192717251213031b7618782a632a6b1a575b471b491a471a4a6946184a9748174) = box30336_8_gram15_run0 :=
  box30336_8_gram15_run0_eq

def box30336_8_gram15 : Tree 12 := .close 20 0x716276917291728192717251213031b7618782a632a6b1a575b471b491a471a4a6946184a9748174
private theorem box30336_8_gram15_checked : box30336_8_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram15_run (by decide +kernel)

private def box30336_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram14_right.bind (run row30336Orientation.signs 32 0x72917261613021306320312032a821a860a8a3b731b78296b1a571b4ba94a8946184987480a381a280a260a2b47192717251a0515021213072a832a8a3b731b7b9a798a7ba8782a6b1a591a471a4a6947694a974a874a1748174))).map Grid.toRows)
private def box30336_8_gram16_run0 : Option (Grid 12) := box30336_8_gram16_run0Rows.map Grid.ofRows
private theorem box30336_8_gram16_run0_eq : (box30336_8_gram14_right.bind (run row30336Orientation.signs 32 0x72917261613021306320312032a821a860a8a3b731b78296b1a571b4ba94a8946184987480a381a280a260a2b47192717251a0515021213072a832a8a3b731b7b9a798a7ba8782a6b1a591a471a4a6947694a974a874a1748174)) = box30336_8_gram16_run0 := by decide +kernel

private def box30336_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram16_run0.bind (run row30336Orientation.signs 13 0x72917261613021306320312032a821a860a8a3b731b78296b1a5))).map Grid.toRows)
private def box30336_8_gram16_run32 : Option (Grid 12) := box30336_8_gram16_run32Rows.map Grid.ofRows
private theorem box30336_8_gram16_run32_eq : (box30336_8_gram16_run0.bind (run row30336Orientation.signs 13 0x72917261613021306320312032a821a860a8a3b731b78296b1a5)) = box30336_8_gram16_run32 := by decide +kernel

private theorem box30336_8_gram16_run : box30336_8_gram14_right.bind (run row30336Orientation.signs 45 0x72917261613021306320312032a821a860a8a3b731b78296b1a571b4ba94a8946184987480a381a280a260a2b47192717251a0515021213072a832a8a3b731b7b9a798a7ba8782a6b1a591a471a4a6947694a974a874a1748174) = box30336_8_gram16_run32 :=
  run_from_eq row30336Orientation.signs 32 13 0x72917261613021306320312032a821a860a8a3b731b78296b1a571b4ba94a8946184987480a381a280a260a2b47192717251a0515021213072a832a8a3b731b7b9a798a7ba8782a6b1a591a471a4a6947694a974a874a1748174 box30336_8_gram16_run0_eq (box30336_8_gram16_run32_eq)

def box30336_8_gram16 : Tree 12 := .close 45 0x72917261613021306320312032a821a860a8a3b731b78296b1a571b4ba94a8946184987480a381a280a260a2b47192717251a0515021213072a832a8a3b731b7b9a798a7ba8782a6b1a591a471a4a6947694a974a874a1748174
private theorem box30336_8_gram16_checked : box30336_8_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram16_run (by decide +kernel)

def box30336_8_gram14 : Tree 12 := .split 4 0x81b7ba87a687b387 4 7 (-103116809605574) box30336_8_gram15 box30336_8_gram16
private theorem box30336_8_gram14_checked : box30336_8_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram14_run box30336_8_gram14_left_eq box30336_8_gram14_right_eq box30336_8_gram15_checked box30336_8_gram16_checked

private def box30336_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram13_right.bind (run row30336Orientation.signs 32 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a3708381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b38798748174))).map Grid.toRows)
private def box30336_8_gram17_run0 : Option (Grid 12) := box30336_8_gram17_run0Rows.map Grid.ofRows
private theorem box30336_8_gram17_run0_eq : (box30336_8_gram13_right.bind (run row30336Orientation.signs 32 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a3708381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b38798748174)) = box30336_8_gram17_run0 := by decide +kernel

private def box30336_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram17_run0.bind (run row30336Orientation.signs 20 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a37083))).map Grid.toRows)
private def box30336_8_gram17_run32 : Option (Grid 12) := box30336_8_gram17_run32Rows.map Grid.ofRows
private theorem box30336_8_gram17_run32_eq : (box30336_8_gram17_run0.bind (run row30336Orientation.signs 20 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a37083)) = box30336_8_gram17_run32 := by decide +kernel

private theorem box30336_8_gram17_run : box30336_8_gram13_right.bind (run row30336Orientation.signs 52 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a3708381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b38798748174) = box30336_8_gram17_run32 :=
  run_from_eq row30336Orientation.signs 32 20 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a3708381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b38798748174 box30336_8_gram17_run0_eq (box30336_8_gram17_run32_eq)

def box30336_8_gram17 : Tree 12 := .close 52 0x706276327691729192716071726132a021306120312063b872a632a670a62196a076618460a3708381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b38798748174
private theorem box30336_8_gram17_checked : box30336_8_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram17_run (by decide +kernel)

def box30336_8_gram13 : Tree 12 := .split 16 0x75b4547182a675b471b4ba94a694a174b4715471648775b471b491a471a4a974 7 8 (91561698861648) box30336_8_gram14 box30336_8_gram17
private theorem box30336_8_gram13_checked : box30336_8_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram13_run box30336_8_gram13_left_eq box30336_8_gram13_right_eq box30336_8_gram14_checked box30336_8_gram17_checked

private def box30336_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram12_right.bind (run row30336Orientation.signs 2 0xba94a974))).map Grid.toRows)
private def box30336_8_gram18_run0 : Option (Grid 12) := box30336_8_gram18_run0Rows.map Grid.ofRows
private theorem box30336_8_gram18_run0_eq : (box30336_8_gram12_right.bind (run row30336Orientation.signs 2 0xba94a974)) = box30336_8_gram18_run0 := by decide +kernel

private theorem box30336_8_gram18_run : box30336_8_gram12_right.bind (run row30336Orientation.signs 2 0xba94a974) = box30336_8_gram18_run0 :=
  box30336_8_gram18_run0_eq

private def box30336_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram18_run0 0 0 7 8 (91561698861648) false).map Grid.toRows)
private def box30336_8_gram18_left : Option (Grid 12) := box30336_8_gram18_leftRows.map Grid.ofRows
private theorem box30336_8_gram18_left_eq : splitChild? row30336Orientation.signs box30336_8_gram18_run0 0 0 7 8 (91561698861648) false = box30336_8_gram18_left := by decide +kernel

private def box30336_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram18_run0 0 0 7 8 (91561698861648) true).map Grid.toRows)
private def box30336_8_gram18_right : Option (Grid 12) := box30336_8_gram18_rightRows.map Grid.ofRows
private theorem box30336_8_gram18_right_eq : splitChild? row30336Orientation.signs box30336_8_gram18_run0 0 0 7 8 (91561698861648) true = box30336_8_gram18_right := by decide +kernel

private def box30336_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram18_left.bind (run row30336Orientation.signs 5 0x98a7a687b487b387a874))).map Grid.toRows)
private def box30336_8_gram19_run0 : Option (Grid 12) := box30336_8_gram19_run0Rows.map Grid.ofRows
private theorem box30336_8_gram19_run0_eq : (box30336_8_gram18_left.bind (run row30336Orientation.signs 5 0x98a7a687b487b387a874)) = box30336_8_gram19_run0 := by decide +kernel

private theorem box30336_8_gram19_run : box30336_8_gram18_left.bind (run row30336Orientation.signs 5 0x98a7a687b487b387a874) = box30336_8_gram19_run0 :=
  box30336_8_gram19_run0_eq

private def box30336_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram19_run0 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box30336_8_gram19_left : Option (Grid 12) := box30336_8_gram19_leftRows.map Grid.ofRows
private theorem box30336_8_gram19_left_eq : splitChild? row30336Orientation.signs box30336_8_gram19_run0 0 0 4 7 (-80006588117722) false = box30336_8_gram19_left := by decide +kernel

private def box30336_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram19_run0 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box30336_8_gram19_right : Option (Grid 12) := box30336_8_gram19_rightRows.map Grid.ofRows
private theorem box30336_8_gram19_right_eq : splitChild? row30336Orientation.signs box30336_8_gram19_run0 0 0 4 7 (-80006588117722) true = box30336_8_gram19_right := by decide +kernel

private def box30336_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram19_left.bind (run row30336Orientation.signs 32 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184817482a380a381a29271a05150212130321072a832a821a8a3b731b78296b1a571b47694ba74a174817492a8b487648782a671b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_8_gram20_run0 : Option (Grid 12) := box30336_8_gram20_run0Rows.map Grid.ofRows
private theorem box30336_8_gram20_run0_eq : (box30336_8_gram19_left.bind (run row30336Orientation.signs 32 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184817482a380a381a29271a05150212130321072a832a821a8a3b731b78296b1a571b47694ba74a174817492a8b487648782a671b491a471a4a894a694a9749874)) = box30336_8_gram20_run0 := by decide +kernel

private def box30336_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram20_run0.bind (run row30336Orientation.signs 19 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184))).map Grid.toRows)
private def box30336_8_gram20_run32 : Option (Grid 12) := box30336_8_gram20_run32Rows.map Grid.ofRows
private theorem box30336_8_gram20_run32_eq : (box30336_8_gram20_run0.bind (run row30336Orientation.signs 19 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184)) = box30336_8_gram20_run32 := by decide +kernel

private theorem box30336_8_gram20_run : box30336_8_gram19_left.bind (run row30336Orientation.signs 51 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184817482a380a381a29271a05150212130321072a832a821a8a3b731b78296b1a571b47694ba74a174817492a8b487648782a671b491a471a4a894a694a9749874) = box30336_8_gram20_run32 :=
  run_from_eq row30336Orientation.signs 32 19 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184817482a380a381a29271a05150212130321072a832a821a8a3b731b78296b1a571b47694ba74a174817492a8b487648782a671b491a471a4a894a694a9749874 box30336_8_gram20_run0_eq (box30336_8_gram20_run32_eq)

def box30336_8_gram20 : Tree 12 := .close 51 0x6184817481a2617271627291927172617231213061203120321032a821a860a8829692866184817482a380a381a29271a05150212130321072a832a821a8a3b731b78296b1a571b47694ba74a174817492a8b487648782a671b491a471a4a894a694a9749874
private theorem box30336_8_gram20_checked : box30336_8_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram20_run (by decide +kernel)

private def box30336_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram19_right.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a354a15471321032a821a882969384a174817492a8a3b731b7b9a743878296b1a575b471b4ba7492a8649843b7ba87b48782a6829671a4a894a9749874))).map Grid.toRows)
private def box30336_8_gram21_run0 : Option (Grid 12) := box30336_8_gram21_run0Rows.map Grid.ofRows
private theorem box30336_8_gram21_run0_eq : (box30336_8_gram19_right.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a354a15471321032a821a882969384a174817492a8a3b731b7b9a743878296b1a575b471b4ba7492a8649843b7ba87b48782a6829671a4a894a9749874)) = box30336_8_gram21_run0 := by decide +kernel

private def box30336_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram21_run0.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8))).map Grid.toRows)
private def box30336_8_gram21_run32 : Option (Grid 12) := box30336_8_gram21_run32Rows.map Grid.ofRows
private theorem box30336_8_gram21_run32_eq : (box30336_8_gram21_run0.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8)) = box30336_8_gram21_run32 := by decide +kernel

private def box30336_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram21_run32.bind (run row30336Orientation.signs 29 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120))).map Grid.toRows)
private def box30336_8_gram21_run64 : Option (Grid 12) := box30336_8_gram21_run64Rows.map Grid.ofRows
private theorem box30336_8_gram21_run64_eq : (box30336_8_gram21_run32.bind (run row30336Orientation.signs 29 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120)) = box30336_8_gram21_run64 := by decide +kernel

private theorem box30336_8_gram21_run : box30336_8_gram19_right.bind (run row30336Orientation.signs 93 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a354a15471321032a821a882969384a174817492a8a3b731b7b9a743878296b1a575b471b4ba7492a8649843b7ba87b48782a6829671a4a894a9749874) = box30336_8_gram21_run64 :=
  run_from_eq row30336Orientation.signs 32 61 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a354a15471321032a821a882969384a174817492a8a3b731b7b9a743878296b1a575b471b4ba7492a8649843b7ba87b48782a6829671a4a894a9749874 box30336_8_gram21_run0_eq (run_from_eq row30336Orientation.signs 32 29 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8 box30336_8_gram21_run32_eq (box30336_8_gram21_run64_eq))

def box30336_8_gram21 : Tree 12 := .close 93 0x2198829692869284817482a3718381a282913291427192312130312072a832a882969286a2b572b49284b274217482a3b2914271423121303120321072a832a821a882964296928692a382a342512130321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a382a3321032a821a8829692a354a15471321032a821a882969384a174817492a8a3b731b7b9a743878296b1a575b471b4ba7492a8649843b7ba87b48782a6829671a4a894a9749874
private theorem box30336_8_gram21_checked : box30336_8_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram21_run (by decide +kernel)

def box30336_8_gram19 : Tree 12 := .split 5 0x98a7a687b487b387a874 4 7 (-80006588117722) box30336_8_gram20 box30336_8_gram21
private theorem box30336_8_gram19_checked : box30336_8_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram19_run box30336_8_gram19_left_eq box30336_8_gram19_right_eq box30336_8_gram20_checked box30336_8_gram21_checked

private def box30336_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram18_right.bind (run row30336Orientation.signs 7 0x82a6a69475a8ba87a6876487b387))).map Grid.toRows)
private def box30336_8_gram22_run0 : Option (Grid 12) := box30336_8_gram22_run0Rows.map Grid.ofRows
private theorem box30336_8_gram22_run0_eq : (box30336_8_gram18_right.bind (run row30336Orientation.signs 7 0x82a6a69475a8ba87a6876487b387)) = box30336_8_gram22_run0 := by decide +kernel

private theorem box30336_8_gram22_run : box30336_8_gram18_right.bind (run row30336Orientation.signs 7 0x82a6a69475a8ba87a6876487b387) = box30336_8_gram22_run0 :=
  box30336_8_gram22_run0_eq

private def box30336_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram22_run0 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box30336_8_gram22_left : Option (Grid 12) := box30336_8_gram22_leftRows.map Grid.ofRows
private theorem box30336_8_gram22_left_eq : splitChild? row30336Orientation.signs box30336_8_gram22_run0 0 0 4 7 (-80006588117722) false = box30336_8_gram22_left := by decide +kernel

private def box30336_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram22_run0 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box30336_8_gram22_right : Option (Grid 12) := box30336_8_gram22_rightRows.map Grid.ofRows
private theorem box30336_8_gram22_right_eq : splitChild? row30336Orientation.signs box30336_8_gram22_run0 0 0 4 7 (-80006588117722) true = box30336_8_gram22_right := by decide +kernel

private def box30336_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram22_left.bind (run row30336Orientation.signs 26 0x60326174321082a632a62176a69476946184a1748174617472a8a3b731b7648782a6b1a571b491a471a4a69476946184ba74a974))).map Grid.toRows)
private def box30336_8_gram23_run0 : Option (Grid 12) := box30336_8_gram23_run0Rows.map Grid.ofRows
private theorem box30336_8_gram23_run0_eq : (box30336_8_gram22_left.bind (run row30336Orientation.signs 26 0x60326174321082a632a62176a69476946184a1748174617472a8a3b731b7648782a6b1a571b491a471a4a69476946184ba74a974)) = box30336_8_gram23_run0 := by decide +kernel

private theorem box30336_8_gram23_run : box30336_8_gram22_left.bind (run row30336Orientation.signs 26 0x60326174321082a632a62176a69476946184a1748174617472a8a3b731b7648782a6b1a571b491a471a4a69476946184ba74a974) = box30336_8_gram23_run0 :=
  box30336_8_gram23_run0_eq

private def box30336_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram23_run0 0 0 7 8 (103116809605574) false).map Grid.toRows)
private def box30336_8_gram23_left : Option (Grid 12) := box30336_8_gram23_leftRows.map Grid.ofRows
private theorem box30336_8_gram23_left_eq : splitChild? row30336Orientation.signs box30336_8_gram23_run0 0 0 7 8 (103116809605574) false = box30336_8_gram23_left := by decide +kernel

private def box30336_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram23_run0 0 0 7 8 (103116809605574) true).map Grid.toRows)
private def box30336_8_gram23_right : Option (Grid 12) := box30336_8_gram23_rightRows.map Grid.ofRows
private theorem box30336_8_gram23_right_eq : splitChild? row30336Orientation.signs box30336_8_gram23_run0 0 0 7 8 (103116809605574) true = box30336_8_gram23_right := by decide +kernel

private def box30336_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram23_left.bind (run row30336Orientation.signs 11 0x76212130312072a832a8a3b731b7ba87b38782a6a874))).map Grid.toRows)
private def box30336_8_gram24_run0 : Option (Grid 12) := box30336_8_gram24_run0Rows.map Grid.ofRows
private theorem box30336_8_gram24_run0_eq : (box30336_8_gram23_left.bind (run row30336Orientation.signs 11 0x76212130312072a832a8a3b731b7ba87b38782a6a874)) = box30336_8_gram24_run0 := by decide +kernel

private theorem box30336_8_gram24_run : box30336_8_gram23_left.bind (run row30336Orientation.signs 11 0x76212130312072a832a8a3b731b7ba87b38782a6a874) = box30336_8_gram24_run0 :=
  box30336_8_gram24_run0_eq

def box30336_8_gram24 : Tree 12 := .close 11 0x76212130312072a832a8a3b731b7ba87b38782a6a874
private theorem box30336_8_gram24_checked : box30336_8_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram24_run (by decide +kernel)

private def box30336_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram23_right.bind (run row30336Orientation.signs 30 0x321031b732a62176b1a5a6947694617472636172a6327691613021303120321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174))).map Grid.toRows)
private def box30336_8_gram25_run0 : Option (Grid 12) := box30336_8_gram25_run0Rows.map Grid.ofRows
private theorem box30336_8_gram25_run0_eq : (box30336_8_gram23_right.bind (run row30336Orientation.signs 30 0x321031b732a62176b1a5a6947694617472636172a6327691613021303120321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174)) = box30336_8_gram25_run0 := by decide +kernel

private theorem box30336_8_gram25_run : box30336_8_gram23_right.bind (run row30336Orientation.signs 30 0x321031b732a62176b1a5a6947694617472636172a6327691613021303120321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174) = box30336_8_gram25_run0 :=
  box30336_8_gram25_run0_eq

def box30336_8_gram25 : Tree 12 := .close 30 0x321031b732a62176b1a5a6947694617472636172a6327691613021303120321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174
private theorem box30336_8_gram25_checked : box30336_8_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram25_run (by decide +kernel)

def box30336_8_gram23 : Tree 12 := .split 26 0x60326174321082a632a62176a69476946184a1748174617472a8a3b731b7648782a6b1a571b491a471a4a69476946184ba74a974 7 8 (103116809605574) box30336_8_gram24 box30336_8_gram25
private theorem box30336_8_gram23_checked : box30336_8_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram23_run box30336_8_gram23_left_eq box30336_8_gram23_right_eq box30336_8_gram24_checked box30336_8_gram25_checked

private def box30336_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram22_right.bind (run row30336Orientation.signs 9 0x54a1a1745471b1a571b4ba7443b7b48771a4))).map Grid.toRows)
private def box30336_8_gram26_run0 : Option (Grid 12) := box30336_8_gram26_run0Rows.map Grid.ofRows
private theorem box30336_8_gram26_run0_eq : (box30336_8_gram22_right.bind (run row30336Orientation.signs 9 0x54a1a1745471b1a571b4ba7443b7b48771a4)) = box30336_8_gram26_run0 := by decide +kernel

private theorem box30336_8_gram26_run : box30336_8_gram22_right.bind (run row30336Orientation.signs 9 0x54a1a1745471b1a571b4ba7443b7b48771a4) = box30336_8_gram26_run0 :=
  box30336_8_gram26_run0_eq

private def box30336_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram26_run0 0 0 7 8 (103116809605574) false).map Grid.toRows)
private def box30336_8_gram26_left : Option (Grid 12) := box30336_8_gram26_leftRows.map Grid.ofRows
private theorem box30336_8_gram26_left_eq : splitChild? row30336Orientation.signs box30336_8_gram26_run0 0 0 7 8 (103116809605574) false = box30336_8_gram26_left := by decide +kernel

private def box30336_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram26_run0 0 0 7 8 (103116809605574) true).map Grid.toRows)
private def box30336_8_gram26_right : Option (Grid 12) := box30336_8_gram26_rightRows.map Grid.ofRows
private theorem box30336_8_gram26_right_eq : splitChild? row30336Orientation.signs box30336_8_gram26_run0 0 0 7 8 (103116809605574) true = box30336_8_gram26_right := by decide +kernel

private def box30336_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram26_left.bind (run row30336Orientation.signs 28 0x321032a821988296928692843184987482a342a381a24271425121303120321072a832a821a8a3b731b798a7ba87b387438782a6a8748174))).map Grid.toRows)
private def box30336_8_gram27_run0 : Option (Grid 12) := box30336_8_gram27_run0Rows.map Grid.ofRows
private theorem box30336_8_gram27_run0_eq : (box30336_8_gram26_left.bind (run row30336Orientation.signs 28 0x321032a821988296928692843184987482a342a381a24271425121303120321072a832a821a8a3b731b798a7ba87b387438782a6a8748174)) = box30336_8_gram27_run0 := by decide +kernel

private theorem box30336_8_gram27_run : box30336_8_gram26_left.bind (run row30336Orientation.signs 28 0x321032a821988296928692843184987482a342a381a24271425121303120321072a832a821a8a3b731b798a7ba87b387438782a6a8748174) = box30336_8_gram27_run0 :=
  box30336_8_gram27_run0_eq

def box30336_8_gram27 : Tree 12 := .close 28 0x321032a821988296928692843184987482a342a381a24271425121303120321072a832a821a8a3b731b798a7ba87b387438782a6a8748174
private theorem box30336_8_gram27_checked : box30336_8_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram27_run (by decide +kernel)

private def box30336_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram26_right.bind (run row30336Orientation.signs 32 0x326132a0a230613021306320312032a62176617460a3a0636032a051502161302130321063b872a832a8a3b731b7b6a782a62176b1a571b4b694a69476946184ba746174213072a831b7b9a7ba87a687b4876487b387768461848174))).map Grid.toRows)
private def box30336_8_gram28_run0 : Option (Grid 12) := box30336_8_gram28_run0Rows.map Grid.ofRows
private theorem box30336_8_gram28_run0_eq : (box30336_8_gram26_right.bind (run row30336Orientation.signs 32 0x326132a0a230613021306320312032a62176617460a3a0636032a051502161302130321063b872a832a8a3b731b7b6a782a62176b1a571b4b694a69476946184ba746174213072a831b7b9a7ba87a687b4876487b387768461848174)) = box30336_8_gram28_run0 := by decide +kernel

private def box30336_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram28_run0.bind (run row30336Orientation.signs 14 0x326132a0a230613021306320312032a62176617460a3a0636032a051))).map Grid.toRows)
private def box30336_8_gram28_run32 : Option (Grid 12) := box30336_8_gram28_run32Rows.map Grid.ofRows
private theorem box30336_8_gram28_run32_eq : (box30336_8_gram28_run0.bind (run row30336Orientation.signs 14 0x326132a0a230613021306320312032a62176617460a3a0636032a051)) = box30336_8_gram28_run32 := by decide +kernel

private theorem box30336_8_gram28_run : box30336_8_gram26_right.bind (run row30336Orientation.signs 46 0x326132a0a230613021306320312032a62176617460a3a0636032a051502161302130321063b872a832a8a3b731b7b6a782a62176b1a571b4b694a69476946184ba746174213072a831b7b9a7ba87a687b4876487b387768461848174) = box30336_8_gram28_run32 :=
  run_from_eq row30336Orientation.signs 32 14 0x326132a0a230613021306320312032a62176617460a3a0636032a051502161302130321063b872a832a8a3b731b7b6a782a62176b1a571b4b694a69476946184ba746174213072a831b7b9a7ba87a687b4876487b387768461848174 box30336_8_gram28_run0_eq (box30336_8_gram28_run32_eq)

def box30336_8_gram28 : Tree 12 := .close 46 0x326132a0a230613021306320312032a62176617460a3a0636032a051502161302130321063b872a832a8a3b731b7b6a782a62176b1a571b4b694a69476946184ba746174213072a831b7b9a7ba87a687b4876487b387768461848174
private theorem box30336_8_gram28_checked : box30336_8_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram28_run (by decide +kernel)

def box30336_8_gram26 : Tree 12 := .split 9 0x54a1a1745471b1a571b4ba7443b7b48771a4 7 8 (103116809605574) box30336_8_gram27 box30336_8_gram28
private theorem box30336_8_gram26_checked : box30336_8_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram26_run box30336_8_gram26_left_eq box30336_8_gram26_right_eq box30336_8_gram27_checked box30336_8_gram28_checked

def box30336_8_gram22 : Tree 12 := .split 7 0x82a6a69475a8ba87a6876487b387 4 7 (-80006588117722) box30336_8_gram23 box30336_8_gram26
private theorem box30336_8_gram22_checked : box30336_8_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram22_run box30336_8_gram22_left_eq box30336_8_gram22_right_eq box30336_8_gram23_checked box30336_8_gram26_checked

def box30336_8_gram18 : Tree 12 := .split 2 0xba94a974 7 8 (91561698861648) box30336_8_gram19 box30336_8_gram22
private theorem box30336_8_gram18_checked : box30336_8_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram18_run box30336_8_gram18_left_eq box30336_8_gram18_right_eq box30336_8_gram19_checked box30336_8_gram22_checked

def box30336_8_gram12 : Tree 12 := .split 3 0xa694a6876487 4 7 (-91561698861648) box30336_8_gram13 box30336_8_gram18
private theorem box30336_8_gram12_checked : box30336_8_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram12_run box30336_8_gram12_left_eq box30336_8_gram12_right_eq box30336_8_gram13_checked box30336_8_gram18_checked

def box30336_8_gram8 : Tree 12 := .split 5 0xa19771a4a19771b4a974 7 8 (68451477373796) box30336_8_gram9 box30336_8_gram12
private theorem box30336_8_gram8_checked : box30336_8_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram8_run box30336_8_gram8_left_eq box30336_8_gram8_right_eq box30336_8_gram9_checked box30336_8_gram12_checked

private def box30336_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram7_right.bind (run row30336Orientation.signs 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974))).map Grid.toRows)
private def box30336_8_gram29_run0 : Option (Grid 12) := box30336_8_gram29_run0Rows.map Grid.ofRows
private theorem box30336_8_gram29_run0_eq : (box30336_8_gram7_right.bind (run row30336Orientation.signs 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974)) = box30336_8_gram29_run0 := by decide +kernel

private theorem box30336_8_gram29_run : box30336_8_gram7_right.bind (run row30336Orientation.signs 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974) = box30336_8_gram29_run0 :=
  box30336_8_gram29_run0_eq

private def box30336_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram29_run0 0 0 7 8 (68451477373796) false).map Grid.toRows)
private def box30336_8_gram29_left : Option (Grid 12) := box30336_8_gram29_leftRows.map Grid.ofRows
private theorem box30336_8_gram29_left_eq : splitChild? row30336Orientation.signs box30336_8_gram29_run0 0 0 7 8 (68451477373796) false = box30336_8_gram29_left := by decide +kernel

private def box30336_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram29_run0 0 0 7 8 (68451477373796) true).map Grid.toRows)
private def box30336_8_gram29_right : Option (Grid 12) := box30336_8_gram29_rightRows.map Grid.ofRows
private theorem box30336_8_gram29_right_eq : splitChild? row30336Orientation.signs box30336_8_gram29_run0 0 0 7 8 (68451477373796) true = box30336_8_gram29_right := by decide +kernel

private def box30336_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram29_left.bind (run row30336Orientation.signs 15 0x928692a382a3321031b993a821a8a3b7b3878296a894ba74987481749871))).map Grid.toRows)
private def box30336_8_gram30_run0 : Option (Grid 12) := box30336_8_gram30_run0Rows.map Grid.ofRows
private theorem box30336_8_gram30_run0_eq : (box30336_8_gram29_left.bind (run row30336Orientation.signs 15 0x928692a382a3321031b993a821a8a3b7b3878296a894ba74987481749871)) = box30336_8_gram30_run0 := by decide +kernel

private theorem box30336_8_gram30_run : box30336_8_gram29_left.bind (run row30336Orientation.signs 15 0x928692a382a3321031b993a821a8a3b7b3878296a894ba74987481749871) = box30336_8_gram30_run0 :=
  box30336_8_gram30_run0_eq

def box30336_8_gram30 : Tree 12 := .close 15 0x928692a382a3321031b993a821a8a3b7b3878296a894ba74987481749871
private theorem box30336_8_gram30_checked : box30336_8_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram30_run (by decide +kernel)

private def box30336_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram29_right.bind (run row30336Orientation.signs 24 0xa17474a992a8a3b798a782a6b1a571b4a694ba74a974a8749874648782a3a69374a993a8a3b798a7b387ba74a974a874))).map Grid.toRows)
private def box30336_8_gram31_run0 : Option (Grid 12) := box30336_8_gram31_run0Rows.map Grid.ofRows
private theorem box30336_8_gram31_run0_eq : (box30336_8_gram29_right.bind (run row30336Orientation.signs 24 0xa17474a992a8a3b798a782a6b1a571b4a694ba74a974a8749874648782a3a69374a993a8a3b798a7b387ba74a974a874)) = box30336_8_gram31_run0 := by decide +kernel

private theorem box30336_8_gram31_run : box30336_8_gram29_right.bind (run row30336Orientation.signs 24 0xa17474a992a8a3b798a782a6b1a571b4a694ba74a974a8749874648782a3a69374a993a8a3b798a7b387ba74a974a874) = box30336_8_gram31_run0 :=
  box30336_8_gram31_run0_eq

private def box30336_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram31_run0 0 0 7 8 (91561698861648) false).map Grid.toRows)
private def box30336_8_gram31_left : Option (Grid 12) := box30336_8_gram31_leftRows.map Grid.ofRows
private theorem box30336_8_gram31_left_eq : splitChild? row30336Orientation.signs box30336_8_gram31_run0 0 0 7 8 (91561698861648) false = box30336_8_gram31_left := by decide +kernel

private def box30336_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram31_run0 0 0 7 8 (91561698861648) true).map Grid.toRows)
private def box30336_8_gram31_right : Option (Grid 12) := box30336_8_gram31_rightRows.map Grid.ofRows
private theorem box30336_8_gram31_right_eq : splitChild? row30336Orientation.signs box30336_8_gram31_run0 0 0 7 8 (91561698861648) true = box30336_8_gram31_right := by decide +kernel

private def box30336_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram31_left.bind (run row30336Orientation.signs 20 0x6132613021303120321031b993a863a832a821a8a6986198b9a7ba87b3878296a894618498748174))).map Grid.toRows)
private def box30336_8_gram32_run0 : Option (Grid 12) := box30336_8_gram32_run0Rows.map Grid.ofRows
private theorem box30336_8_gram32_run0_eq : (box30336_8_gram31_left.bind (run row30336Orientation.signs 20 0x6132613021303120321031b993a863a832a821a8a6986198b9a7ba87b3878296a894618498748174)) = box30336_8_gram32_run0 := by decide +kernel

private theorem box30336_8_gram32_run : box30336_8_gram31_left.bind (run row30336Orientation.signs 20 0x6132613021303120321031b993a863a832a821a8a6986198b9a7ba87b3878296a894618498748174) = box30336_8_gram32_run0 :=
  box30336_8_gram32_run0_eq

def box30336_8_gram32 : Tree 12 := .close 20 0x6132613021303120321031b993a863a832a821a8a6986198b9a7ba87b3878296a894618498748174
private theorem box30336_8_gram32_checked : box30336_8_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram32_run (by decide +kernel)

private def box30336_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram31_right.bind (run row30336Orientation.signs 18 0x76212130312072a832a821a8a3b731b782a676946174a6986498b387a894768461849874))).map Grid.toRows)
private def box30336_8_gram33_run0 : Option (Grid 12) := box30336_8_gram33_run0Rows.map Grid.ofRows
private theorem box30336_8_gram33_run0_eq : (box30336_8_gram31_right.bind (run row30336Orientation.signs 18 0x76212130312072a832a821a8a3b731b782a676946174a6986498b387a894768461849874)) = box30336_8_gram33_run0 := by decide +kernel

private theorem box30336_8_gram33_run : box30336_8_gram31_right.bind (run row30336Orientation.signs 18 0x76212130312072a832a821a8a3b731b782a676946174a6986498b387a894768461849874) = box30336_8_gram33_run0 :=
  box30336_8_gram33_run0_eq

def box30336_8_gram33 : Tree 12 := .close 18 0x76212130312072a832a821a8a3b731b782a676946174a6986498b387a894768461849874
private theorem box30336_8_gram33_checked : box30336_8_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram33_run (by decide +kernel)

def box30336_8_gram31 : Tree 12 := .split 24 0xa17474a992a8a3b798a782a6b1a571b4a694ba74a974a8749874648782a3a69374a993a8a3b798a7b387ba74a974a874 7 8 (91561698861648) box30336_8_gram32 box30336_8_gram33
private theorem box30336_8_gram31_checked : box30336_8_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram31_run box30336_8_gram31_left_eq box30336_8_gram31_right_eq box30336_8_gram32_checked box30336_8_gram33_checked

def box30336_8_gram29 : Tree 12 := .split 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974 7 8 (68451477373796) box30336_8_gram30 box30336_8_gram31
private theorem box30336_8_gram29_checked : box30336_8_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram29_run box30336_8_gram29_left_eq box30336_8_gram29_right_eq box30336_8_gram30_checked box30336_8_gram31_checked

def box30336_8_gram7 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box30336_8_gram8 box30336_8_gram29
theorem box30336_8_gram7_checked : box30336_8_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram7_run box30336_8_gram7_left_eq box30336_8_gram7_right_eq box30336_8_gram8_checked box30336_8_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
