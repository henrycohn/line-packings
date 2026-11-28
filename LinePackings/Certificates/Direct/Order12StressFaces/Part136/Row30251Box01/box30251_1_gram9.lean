module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01.Bounds

/-! # Gram checks for row 30251 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30251_1_gram9_run : box30251_1_gram1_right.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram1_right :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram1_right

private def box30251_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram1_right 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box30251_1_gram9_left : Option (Grid 12) := box30251_1_gram9_leftRows.map Grid.ofRows
private theorem box30251_1_gram9_left_eq : splitChild? row30251Orientation.signs box30251_1_gram1_right 0 0 3 10 (-109603744591010) false = box30251_1_gram9_left := by decide +kernel

private def box30251_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram1_right 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box30251_1_gram9_right : Option (Grid 12) := box30251_1_gram9_rightRows.map Grid.ofRows
private theorem box30251_1_gram9_right_eq : splitChild? row30251Orientation.signs box30251_1_gram1_right 0 0 3 10 (-109603744591010) true = box30251_1_gram9_right := by decide +kernel

private theorem box30251_1_gram10_run : box30251_1_gram9_left.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram9_left :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram9_left

private def box30251_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram9_left 0 0 3 5 (-62142239410325) false).map Grid.toRows)
private def box30251_1_gram10_left : Option (Grid 12) := box30251_1_gram10_leftRows.map Grid.ofRows
private theorem box30251_1_gram10_left_eq : splitChild? row30251Orientation.signs box30251_1_gram9_left 0 0 3 5 (-62142239410325) false = box30251_1_gram10_left := by decide +kernel

private def box30251_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram9_left 0 0 3 5 (-62142239410325) true).map Grid.toRows)
private def box30251_1_gram10_right : Option (Grid 12) := box30251_1_gram10_rightRows.map Grid.ofRows
private theorem box30251_1_gram10_right_eq : splitChild? row30251Orientation.signs box30251_1_gram9_left 0 0 3 5 (-62142239410325) true = box30251_1_gram10_right := by decide +kernel

private theorem box30251_1_gram11_run : box30251_1_gram10_left.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram10_left :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram10_left

private def box30251_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram10_left 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box30251_1_gram11_left : Option (Grid 12) := box30251_1_gram11_leftRows.map Grid.ofRows
private theorem box30251_1_gram11_left_eq : splitChild? row30251Orientation.signs box30251_1_gram10_left 0 0 0 5 (62142239410324) false = box30251_1_gram11_left := by decide +kernel

private def box30251_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram10_left 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box30251_1_gram11_right : Option (Grid 12) := box30251_1_gram11_rightRows.map Grid.ofRows
private theorem box30251_1_gram11_right_eq : splitChild? row30251Orientation.signs box30251_1_gram10_left 0 0 0 5 (62142239410324) true = box30251_1_gram11_right := by decide +kernel

private def box30251_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram11_left.bind (run row30251Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30251_1_gram12_run0 : Option (Grid 12) := box30251_1_gram12_run0Rows.map Grid.ofRows
private theorem box30251_1_gram12_run0_eq : (box30251_1_gram11_left.bind (run row30251Orientation.signs 2 0x50212150)) = box30251_1_gram12_run0 := by decide +kernel

private theorem box30251_1_gram12_run : box30251_1_gram11_left.bind (run row30251Orientation.signs 2 0x50212150) = box30251_1_gram12_run0 :=
  box30251_1_gram12_run0_eq

private def box30251_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram12_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box30251_1_gram12_left : Option (Grid 12) := box30251_1_gram12_leftRows.map Grid.ofRows
private theorem box30251_1_gram12_left_eq : splitChild? row30251Orientation.signs box30251_1_gram12_run0 0 0 3 10 (-157065249771695) false = box30251_1_gram12_left := by decide +kernel

private def box30251_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram12_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box30251_1_gram12_right : Option (Grid 12) := box30251_1_gram12_rightRows.map Grid.ofRows
private theorem box30251_1_gram12_right_eq : splitChild? row30251Orientation.signs box30251_1_gram12_run0 0 0 3 10 (-157065249771695) true = box30251_1_gram12_right := by decide +kernel

private def box30251_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram12_left.bind (run row30251Orientation.signs 19 0xa6737650612060323210502131808021215080735021215087a375a3a8536152a05250212150))).map Grid.toRows)
private def box30251_1_gram13_run0 : Option (Grid 12) := box30251_1_gram13_run0Rows.map Grid.ofRows
private theorem box30251_1_gram13_run0_eq : (box30251_1_gram12_left.bind (run row30251Orientation.signs 19 0xa6737650612060323210502131808021215080735021215087a375a3a8536152a05250212150)) = box30251_1_gram13_run0 := by decide +kernel

private theorem box30251_1_gram13_run : box30251_1_gram12_left.bind (run row30251Orientation.signs 19 0xa6737650612060323210502131808021215080735021215087a375a3a8536152a05250212150) = box30251_1_gram13_run0 :=
  box30251_1_gram13_run0_eq

private def box30251_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram13_run0 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box30251_1_gram13_left : Option (Grid 12) := box30251_1_gram13_leftRows.map Grid.ofRows
private theorem box30251_1_gram13_left_eq : splitChild? row30251Orientation.signs box30251_1_gram13_run0 0 0 3 5 (-85872992000668) false = box30251_1_gram13_left := by decide +kernel

private def box30251_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram13_run0 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box30251_1_gram13_right : Option (Grid 12) := box30251_1_gram13_rightRows.map Grid.ofRows
private theorem box30251_1_gram13_right_eq : splitChild? row30251Orientation.signs box30251_1_gram13_run0 0 0 3 5 (-85872992000668) true = box30251_1_gram13_right := by decide +kernel

private def box30251_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram13_left.bind (run row30251Orientation.signs 22 0x70637053605360a2768175a065a071a08130a620a120612071a575a3a083a85387538053a062603232507530))).map Grid.toRows)
private def box30251_1_gram14_run0 : Option (Grid 12) := box30251_1_gram14_run0Rows.map Grid.ofRows
private theorem box30251_1_gram14_run0_eq : (box30251_1_gram13_left.bind (run row30251Orientation.signs 22 0x70637053605360a2768175a065a071a08130a620a120612071a575a3a083a85387538053a062603232507530)) = box30251_1_gram14_run0 := by decide +kernel

private theorem box30251_1_gram14_run : box30251_1_gram13_left.bind (run row30251Orientation.signs 22 0x70637053605360a2768175a065a071a08130a620a120612071a575a3a083a85387538053a062603232507530) = box30251_1_gram14_run0 :=
  box30251_1_gram14_run0_eq

def box30251_1_gram14 : Tree 12 := .close 22 0x70637053605360a2768175a065a071a08130a620a120612071a575a3a083a85387538053a062603232507530
private theorem box30251_1_gram14_checked : box30251_1_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram14_run (by decide +kernel)

private def box30251_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram13_right.bind (run row30251Orientation.signs 23 0x602161206087708661856573875360a260527681803175a071a031808130a12071a575a3a0836573a85387538053))).map Grid.toRows)
private def box30251_1_gram15_run0 : Option (Grid 12) := box30251_1_gram15_run0Rows.map Grid.ofRows
private theorem box30251_1_gram15_run0_eq : (box30251_1_gram13_right.bind (run row30251Orientation.signs 23 0x602161206087708661856573875360a260527681803175a071a031808130a12071a575a3a0836573a85387538053)) = box30251_1_gram15_run0 := by decide +kernel

private theorem box30251_1_gram15_run : box30251_1_gram13_right.bind (run row30251Orientation.signs 23 0x602161206087708661856573875360a260527681803175a071a031808130a12071a575a3a0836573a85387538053) = box30251_1_gram15_run0 :=
  box30251_1_gram15_run0_eq

def box30251_1_gram15 : Tree 12 := .close 23 0x602161206087708661856573875360a260527681803175a071a031808130a12071a575a3a0836573a85387538053
private theorem box30251_1_gram15_checked : box30251_1_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram15_run (by decide +kernel)

def box30251_1_gram13 : Tree 12 := .split 19 0xa6737650612060323210502131808021215080735021215087a375a3a8536152a05250212150 3 5 (-85872992000668) box30251_1_gram14 box30251_1_gram15
private theorem box30251_1_gram13_checked : box30251_1_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram13_run box30251_1_gram13_left_eq box30251_1_gram13_right_eq box30251_1_gram14_checked box30251_1_gram15_checked

private def box30251_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram12_right.bind (run row30251Orientation.signs 32 0xa062a632603232a0a3503210a083a67380738753a0626032802175a03180a870765021503210a083a673807387538021502175a0318076502150a083807387536032802150212150321075a3a853a05250212150))).map Grid.toRows)
private def box30251_1_gram16_run0 : Option (Grid 12) := box30251_1_gram16_run0Rows.map Grid.ofRows
private theorem box30251_1_gram16_run0_eq : (box30251_1_gram12_right.bind (run row30251Orientation.signs 32 0xa062a632603232a0a3503210a083a67380738753a0626032802175a03180a870765021503210a083a673807387538021502175a0318076502150a083807387536032802150212150321075a3a853a05250212150)) = box30251_1_gram16_run0 := by decide +kernel

private def box30251_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram16_run0.bind (run row30251Orientation.signs 10 0xa062a632603232a0a3503210a083a67380738753))).map Grid.toRows)
private def box30251_1_gram16_run32 : Option (Grid 12) := box30251_1_gram16_run32Rows.map Grid.ofRows
private theorem box30251_1_gram16_run32_eq : (box30251_1_gram16_run0.bind (run row30251Orientation.signs 10 0xa062a632603232a0a3503210a083a67380738753)) = box30251_1_gram16_run32 := by decide +kernel

private theorem box30251_1_gram16_run : box30251_1_gram12_right.bind (run row30251Orientation.signs 42 0xa062a632603232a0a3503210a083a67380738753a0626032802175a03180a870765021503210a083a673807387538021502175a0318076502150a083807387536032802150212150321075a3a853a05250212150) = box30251_1_gram16_run32 :=
  run_from_eq row30251Orientation.signs 32 10 0xa062a632603232a0a3503210a083a67380738753a0626032802175a03180a870765021503210a083a673807387538021502175a0318076502150a083807387536032802150212150321075a3a853a05250212150 box30251_1_gram16_run0_eq (box30251_1_gram16_run32_eq)

def box30251_1_gram16 : Tree 12 := .close 42 0xa062a632603232a0a3503210a083a67380738753a0626032802175a03180a870765021503210a083a673807387538021502175a0318076502150a083807387536032802150212150321075a3a853a05250212150
private theorem box30251_1_gram16_checked : box30251_1_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram16_run (by decide +kernel)

def box30251_1_gram12 : Tree 12 := .split 2 0x50212150 3 10 (-157065249771695) box30251_1_gram13 box30251_1_gram16
private theorem box30251_1_gram12_checked : box30251_1_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram12_run box30251_1_gram12_left_eq box30251_1_gram12_right_eq box30251_1_gram13_checked box30251_1_gram16_checked

private def box30251_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram11_right.bind (run row30251Orientation.signs 3 0x612080536053))).map Grid.toRows)
private def box30251_1_gram17_run0 : Option (Grid 12) := box30251_1_gram17_run0Rows.map Grid.ofRows
private theorem box30251_1_gram17_run0_eq : (box30251_1_gram11_right.bind (run row30251Orientation.signs 3 0x612080536053)) = box30251_1_gram17_run0 := by decide +kernel

private theorem box30251_1_gram17_run : box30251_1_gram11_right.bind (run row30251Orientation.signs 3 0x612080536053) = box30251_1_gram17_run0 :=
  box30251_1_gram17_run0_eq

private def box30251_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram17_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box30251_1_gram17_left : Option (Grid 12) := box30251_1_gram17_leftRows.map Grid.ofRows
private theorem box30251_1_gram17_left_eq : splitChild? row30251Orientation.signs box30251_1_gram17_run0 0 0 3 10 (-157065249771695) false = box30251_1_gram17_left := by decide +kernel

private def box30251_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram17_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box30251_1_gram17_right : Option (Grid 12) := box30251_1_gram17_rightRows.map Grid.ofRows
private theorem box30251_1_gram17_right_eq : splitChild? row30251Orientation.signs box30251_1_gram17_run0 0 0 3 10 (-157065249771695) true = box30251_1_gram17_right := by decide +kernel

private def box30251_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram17_left.bind (run row30251Orientation.signs 8 0x7130a67331807683807387a375a3a853))).map Grid.toRows)
private def box30251_1_gram18_run0 : Option (Grid 12) := box30251_1_gram18_run0Rows.map Grid.ofRows
private theorem box30251_1_gram18_run0_eq : (box30251_1_gram17_left.bind (run row30251Orientation.signs 8 0x7130a67331807683807387a375a3a853)) = box30251_1_gram18_run0 := by decide +kernel

private theorem box30251_1_gram18_run : box30251_1_gram17_left.bind (run row30251Orientation.signs 8 0x7130a67331807683807387a375a3a853) = box30251_1_gram18_run0 :=
  box30251_1_gram18_run0_eq

private def box30251_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram18_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box30251_1_gram18_left : Option (Grid 12) := box30251_1_gram18_leftRows.map Grid.ofRows
private theorem box30251_1_gram18_left_eq : splitChild? row30251Orientation.signs box30251_1_gram18_run0 0 0 0 5 (85872992000666) false = box30251_1_gram18_left := by decide +kernel

private def box30251_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram18_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box30251_1_gram18_right : Option (Grid 12) := box30251_1_gram18_rightRows.map Grid.ofRows
private theorem box30251_1_gram18_right_eq : splitChild? row30251Orientation.signs box30251_1_gram18_run0 0 0 0 5 (85872992000666) true = box30251_1_gram18_right := by decide +kernel

private theorem box30251_1_gram19_run : box30251_1_gram18_left.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram18_left :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram18_left

private def box30251_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram18_left 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box30251_1_gram19_left : Option (Grid 12) := box30251_1_gram19_leftRows.map Grid.ofRows
private theorem box30251_1_gram19_left_eq : splitChild? row30251Orientation.signs box30251_1_gram18_left 0 0 3 5 (-85872992000668) false = box30251_1_gram19_left := by decide +kernel

private def box30251_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram18_left 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box30251_1_gram19_right : Option (Grid 12) := box30251_1_gram19_rightRows.map Grid.ofRows
private theorem box30251_1_gram19_right_eq : splitChild? row30251Orientation.signs box30251_1_gram18_left 0 0 3 5 (-85872992000668) true = box30251_1_gram19_right := by decide +kernel

private def box30251_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram19_left.bind (run row30251Orientation.signs 27 0x86a2a682a8628652a62082a6a8758265a083a673657380738753a0627681a0517530612053a7a18671a575a3a8538753615360537530))).map Grid.toRows)
private def box30251_1_gram20_run0 : Option (Grid 12) := box30251_1_gram20_run0Rows.map Grid.ofRows
private theorem box30251_1_gram20_run0_eq : (box30251_1_gram19_left.bind (run row30251Orientation.signs 27 0x86a2a682a8628652a62082a6a8758265a083a673657380738753a0627681a0517530612053a7a18671a575a3a8538753615360537530)) = box30251_1_gram20_run0 := by decide +kernel

private theorem box30251_1_gram20_run : box30251_1_gram19_left.bind (run row30251Orientation.signs 27 0x86a2a682a8628652a62082a6a8758265a083a673657380738753a0627681a0517530612053a7a18671a575a3a8538753615360537530) = box30251_1_gram20_run0 :=
  box30251_1_gram20_run0_eq

def box30251_1_gram20 : Tree 12 := .close 27 0x86a2a682a8628652a62082a6a8758265a083a673657380738753a0627681a0517530612053a7a18671a575a3a8538753615360537530
private theorem box30251_1_gram20_checked : box30251_1_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram20_run (by decide +kernel)

private def box30251_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram19_right.bind (run row30251Orientation.signs 32 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0a6506530a086a083a6736573615380536053a062615260527681713061206087a6736573807387537681a05131806120a18671a575a3a8538753615380536053))).map Grid.toRows)
private def box30251_1_gram21_run0 : Option (Grid 12) := box30251_1_gram21_run0Rows.map Grid.ofRows
private theorem box30251_1_gram21_run0_eq : (box30251_1_gram19_right.bind (run row30251Orientation.signs 32 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0a6506530a086a083a6736573615380536053a062615260527681713061206087a6736573807387537681a05131806120a18671a575a3a8538753615380536053)) = box30251_1_gram21_run0 := by decide +kernel

private def box30251_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram21_run0.bind (run row30251Orientation.signs 14 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0))).map Grid.toRows)
private def box30251_1_gram21_run32 : Option (Grid 12) := box30251_1_gram21_run32Rows.map Grid.ofRows
private theorem box30251_1_gram21_run32_eq : (box30251_1_gram21_run0.bind (run row30251Orientation.signs 14 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0)) = box30251_1_gram21_run32 := by decide +kernel

private theorem box30251_1_gram21_run : box30251_1_gram19_right.bind (run row30251Orientation.signs 46 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0a6506530a086a083a6736573615380536053a062615260527681713061206087a6736573807387537681a05131806120a18671a575a3a8538753615380536053) = box30251_1_gram21_run32 :=
  run_from_eq row30251Orientation.signs 32 14 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0a6506530a086a083a6736573615380536053a062615260527681713061206087a6736573807387537681a05131806120a18671a575a3a8538753615380536053 box30251_1_gram21_run0_eq (box30251_1_gram21_run32_eq)

def box30251_1_gram21 : Tree 12 := .close 46 0x812082a680a6a286a0868265a67365736053a06260527681a86175a0a6506530a086a083a6736573615380536053a062615260527681713061206087a6736573807387537681a05131806120a18671a575a3a8538753615380536053
private theorem box30251_1_gram21_checked : box30251_1_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram21_run (by decide +kernel)

def box30251_1_gram19 : Tree 12 := .split 0 0x0 3 5 (-85872992000668) box30251_1_gram20 box30251_1_gram21
private theorem box30251_1_gram19_checked : box30251_1_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram19_run box30251_1_gram19_left_eq box30251_1_gram19_right_eq box30251_1_gram20_checked box30251_1_gram21_checked

private def box30251_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram18_right.bind (run row30251Orientation.signs 32 0x86a5a685a865a873867376818761a65171a065206120a18671a5706361536053a062615260527681a051a18671a5a673657376816120a18671a5605321507530))).map Grid.toRows)
private def box30251_1_gram22_run0 : Option (Grid 12) := box30251_1_gram22_run0Rows.map Grid.ofRows
private theorem box30251_1_gram22_run0_eq : (box30251_1_gram18_right.bind (run row30251Orientation.signs 32 0x86a5a685a865a873867376818761a65171a065206120a18671a5706361536053a062615260527681a051a18671a5a673657376816120a18671a5605321507530)) = box30251_1_gram22_run0 := by decide +kernel

private theorem box30251_1_gram22_run : box30251_1_gram18_right.bind (run row30251Orientation.signs 32 0x86a5a685a865a873867376818761a65171a065206120a18671a5706361536053a062615260527681a051a18671a5a673657376816120a18671a5605321507530) = box30251_1_gram22_run0 :=
  box30251_1_gram22_run0_eq

def box30251_1_gram22 : Tree 12 := .close 32 0x86a5a685a865a873867376818761a65171a065206120a18671a5706361536053a062615260527681a051a18671a5a673657376816120a18671a5605321507530
private theorem box30251_1_gram22_checked : box30251_1_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram22_run (by decide +kernel)

def box30251_1_gram18 : Tree 12 := .split 8 0x7130a67331807683807387a375a3a853 0 5 (85872992000666) box30251_1_gram19 box30251_1_gram22
private theorem box30251_1_gram18_checked : box30251_1_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram18_run box30251_1_gram18_left_eq box30251_1_gram18_right_eq box30251_1_gram19_checked box30251_1_gram22_checked

private def box30251_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram17_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853))).map Grid.toRows)
private def box30251_1_gram23_run0 : Option (Grid 12) := box30251_1_gram23_run0Rows.map Grid.ofRows
private theorem box30251_1_gram23_run0_eq : (box30251_1_gram17_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853)) = box30251_1_gram23_run0 := by decide +kernel

private theorem box30251_1_gram23_run : box30251_1_gram17_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853) = box30251_1_gram23_run0 :=
  box30251_1_gram23_run0_eq

private def box30251_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram23_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box30251_1_gram23_left : Option (Grid 12) := box30251_1_gram23_leftRows.map Grid.ofRows
private theorem box30251_1_gram23_left_eq : splitChild? row30251Orientation.signs box30251_1_gram23_run0 0 0 0 5 (85872992000666) false = box30251_1_gram23_left := by decide +kernel

private def box30251_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram23_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box30251_1_gram23_right : Option (Grid 12) := box30251_1_gram23_rightRows.map Grid.ofRows
private theorem box30251_1_gram23_right_eq : splitChild? row30251Orientation.signs box30251_1_gram23_run0 0 0 0 5 (85872992000666) true = box30251_1_gram23_right := by decide +kernel

private def box30251_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram23_left.bind (run row30251Orientation.signs 3 0xa673a0527650))).map Grid.toRows)
private def box30251_1_gram24_run0 : Option (Grid 12) := box30251_1_gram24_run0Rows.map Grid.ofRows
private theorem box30251_1_gram24_run0_eq : (box30251_1_gram23_left.bind (run row30251Orientation.signs 3 0xa673a0527650)) = box30251_1_gram24_run0 := by decide +kernel

private theorem box30251_1_gram24_run : box30251_1_gram23_left.bind (run row30251Orientation.signs 3 0xa673a0527650) = box30251_1_gram24_run0 :=
  box30251_1_gram24_run0_eq

private def box30251_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram24_run0 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box30251_1_gram24_left : Option (Grid 12) := box30251_1_gram24_leftRows.map Grid.ofRows
private theorem box30251_1_gram24_left_eq : splitChild? row30251Orientation.signs box30251_1_gram24_run0 0 0 3 5 (-85872992000668) false = box30251_1_gram24_left := by decide +kernel

private def box30251_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram24_run0 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box30251_1_gram24_right : Option (Grid 12) := box30251_1_gram24_rightRows.map Grid.ofRows
private theorem box30251_1_gram24_right_eq : splitChild? row30251Orientation.signs box30251_1_gram24_run0 0 0 3 5 (-85872992000668) true = box30251_1_gram24_right := by decide +kernel

private def box30251_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram24_left.bind (run row30251Orientation.signs 7 0xa0838053a0628073a85387536053))).map Grid.toRows)
private def box30251_1_gram25_run0 : Option (Grid 12) := box30251_1_gram25_run0Rows.map Grid.ofRows
private theorem box30251_1_gram25_run0_eq : (box30251_1_gram24_left.bind (run row30251Orientation.signs 7 0xa0838053a0628073a85387536053)) = box30251_1_gram25_run0 := by decide +kernel

private theorem box30251_1_gram25_run : box30251_1_gram24_left.bind (run row30251Orientation.signs 7 0xa0838053a0628073a85387536053) = box30251_1_gram25_run0 :=
  box30251_1_gram25_run0_eq

def box30251_1_gram25 : Tree 12 := .close 7 0xa0838053a0628073a85387536053
private theorem box30251_1_gram25_checked : box30251_1_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram25_run (by decide +kernel)

private def box30251_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram24_right.bind (run row30251Orientation.signs 21 0xa620608780a5a083a67387538053a0627681a05175a0a120612071a575a3a0838073a853875361536053))).map Grid.toRows)
private def box30251_1_gram26_run0 : Option (Grid 12) := box30251_1_gram26_run0Rows.map Grid.ofRows
private theorem box30251_1_gram26_run0_eq : (box30251_1_gram24_right.bind (run row30251Orientation.signs 21 0xa620608780a5a083a67387538053a0627681a05175a0a120612071a575a3a0838073a853875361536053)) = box30251_1_gram26_run0 := by decide +kernel

private theorem box30251_1_gram26_run : box30251_1_gram24_right.bind (run row30251Orientation.signs 21 0xa620608780a5a083a67387538053a0627681a05175a0a120612071a575a3a0838073a853875361536053) = box30251_1_gram26_run0 :=
  box30251_1_gram26_run0_eq

def box30251_1_gram26 : Tree 12 := .close 21 0xa620608780a5a083a67387538053a0627681a05175a0a120612071a575a3a0838073a853875361536053
private theorem box30251_1_gram26_checked : box30251_1_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram26_run (by decide +kernel)

def box30251_1_gram24 : Tree 12 := .split 3 0xa673a0527650 3 5 (-85872992000668) box30251_1_gram25 box30251_1_gram26
private theorem box30251_1_gram24_checked : box30251_1_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram24_run box30251_1_gram24_left_eq box30251_1_gram24_right_eq box30251_1_gram25_checked box30251_1_gram26_checked

private def box30251_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram23_right.bind (run row30251Orientation.signs 19 0xa083806360a2a0626052a870a850a6736573a0627681a051612071a580536053a18221507530))).map Grid.toRows)
private def box30251_1_gram27_run0 : Option (Grid 12) := box30251_1_gram27_run0Rows.map Grid.ofRows
private theorem box30251_1_gram27_run0_eq : (box30251_1_gram23_right.bind (run row30251Orientation.signs 19 0xa083806360a2a0626052a870a850a6736573a0627681a051612071a580536053a18221507530)) = box30251_1_gram27_run0 := by decide +kernel

private theorem box30251_1_gram27_run : box30251_1_gram23_right.bind (run row30251Orientation.signs 19 0xa083806360a2a0626052a870a850a6736573a0627681a051612071a580536053a18221507530) = box30251_1_gram27_run0 :=
  box30251_1_gram27_run0_eq

def box30251_1_gram27 : Tree 12 := .close 19 0xa083806360a2a0626052a870a850a6736573a0627681a051612071a580536053a18221507530
private theorem box30251_1_gram27_checked : box30251_1_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram27_run (by decide +kernel)

def box30251_1_gram23 : Tree 12 := .split 8 0xa67371307683a0838073875375a3a853 0 5 (85872992000666) box30251_1_gram24 box30251_1_gram27
private theorem box30251_1_gram23_checked : box30251_1_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram23_run box30251_1_gram23_left_eq box30251_1_gram23_right_eq box30251_1_gram24_checked box30251_1_gram27_checked

def box30251_1_gram17 : Tree 12 := .split 3 0x612080536053 3 10 (-157065249771695) box30251_1_gram18 box30251_1_gram23
private theorem box30251_1_gram17_checked : box30251_1_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram17_run box30251_1_gram17_left_eq box30251_1_gram17_right_eq box30251_1_gram18_checked box30251_1_gram23_checked

def box30251_1_gram11 : Tree 12 := .split 0 0x0 0 5 (62142239410324) box30251_1_gram12 box30251_1_gram17
private theorem box30251_1_gram11_checked : box30251_1_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram11_run box30251_1_gram11_left_eq box30251_1_gram11_right_eq box30251_1_gram12_checked box30251_1_gram17_checked

private def box30251_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram10_right.bind (run row30251Orientation.signs 1 0x8753))).map Grid.toRows)
private def box30251_1_gram28_run0 : Option (Grid 12) := box30251_1_gram28_run0Rows.map Grid.ofRows
private theorem box30251_1_gram28_run0_eq : (box30251_1_gram10_right.bind (run row30251Orientation.signs 1 0x8753)) = box30251_1_gram28_run0 := by decide +kernel

private theorem box30251_1_gram28_run : box30251_1_gram10_right.bind (run row30251Orientation.signs 1 0x8753) = box30251_1_gram28_run0 :=
  box30251_1_gram28_run0_eq

private def box30251_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram28_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box30251_1_gram28_left : Option (Grid 12) := box30251_1_gram28_leftRows.map Grid.ofRows
private theorem box30251_1_gram28_left_eq : splitChild? row30251Orientation.signs box30251_1_gram28_run0 0 0 0 5 (62142239410324) false = box30251_1_gram28_left := by decide +kernel

private def box30251_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram28_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box30251_1_gram28_right : Option (Grid 12) := box30251_1_gram28_rightRows.map Grid.ofRows
private theorem box30251_1_gram28_right_eq : splitChild? row30251Orientation.signs box30251_1_gram28_run0 0 0 0 5 (62142239410324) true = box30251_1_gram28_right := by decide +kernel

private def box30251_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram28_left.bind (run row30251Orientation.signs 11 0x50213180215080215021215050212150a05250212150))).map Grid.toRows)
private def box30251_1_gram29_run0 : Option (Grid 12) := box30251_1_gram29_run0Rows.map Grid.ofRows
private theorem box30251_1_gram29_run0_eq : (box30251_1_gram28_left.bind (run row30251Orientation.signs 11 0x50213180215080215021215050212150a05250212150)) = box30251_1_gram29_run0 := by decide +kernel

private theorem box30251_1_gram29_run : box30251_1_gram28_left.bind (run row30251Orientation.signs 11 0x50213180215080215021215050212150a05250212150) = box30251_1_gram29_run0 :=
  box30251_1_gram29_run0_eq

private def box30251_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram29_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box30251_1_gram29_left : Option (Grid 12) := box30251_1_gram29_leftRows.map Grid.ofRows
private theorem box30251_1_gram29_left_eq : splitChild? row30251Orientation.signs box30251_1_gram29_run0 0 0 3 10 (-157065249771695) false = box30251_1_gram29_left := by decide +kernel

private def box30251_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram29_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box30251_1_gram29_right : Option (Grid 12) := box30251_1_gram29_rightRows.map Grid.ofRows
private theorem box30251_1_gram29_right_eq : splitChild? row30251Orientation.signs box30251_1_gram29_run0 0 0 3 10 (-157065249771695) true = box30251_1_gram29_right := by decide +kernel

private def box30251_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram29_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853))).map Grid.toRows)
private def box30251_1_gram30_run0 : Option (Grid 12) := box30251_1_gram30_run0Rows.map Grid.ofRows
private theorem box30251_1_gram30_run0_eq : (box30251_1_gram29_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853)) = box30251_1_gram30_run0 := by decide +kernel

private theorem box30251_1_gram30_run : box30251_1_gram29_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853) = box30251_1_gram30_run0 :=
  box30251_1_gram30_run0_eq

def box30251_1_gram30 : Tree 12 := .close 8 0x53203210325131503180807387a3a853
private theorem box30251_1_gram30_checked : box30251_1_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram30_run (by decide +kernel)

private def box30251_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram29_right.bind (run row30251Orientation.signs 32 0xa230a320321032a77285a06587a3a083a673657372638063a85360a2603275a0318032607650a350a08380636582a0626052603280215021215032108265a67365735021318076502150a68575a3a85360328021502121503210))).map Grid.toRows)
private def box30251_1_gram31_run0 : Option (Grid 12) := box30251_1_gram31_run0Rows.map Grid.ofRows
private theorem box30251_1_gram31_run0_eq : (box30251_1_gram29_right.bind (run row30251Orientation.signs 32 0xa230a320321032a77285a06587a3a083a673657372638063a85360a2603275a0318032607650a350a08380636582a0626052603280215021215032108265a67365735021318076502150a68575a3a85360328021502121503210)) = box30251_1_gram31_run0 := by decide +kernel

private def box30251_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram31_run0.bind (run row30251Orientation.signs 13 0xa230a320321032a77285a06587a3a083a673657372638063a853))).map Grid.toRows)
private def box30251_1_gram31_run32 : Option (Grid 12) := box30251_1_gram31_run32Rows.map Grid.ofRows
private theorem box30251_1_gram31_run32_eq : (box30251_1_gram31_run0.bind (run row30251Orientation.signs 13 0xa230a320321032a77285a06587a3a083a673657372638063a853)) = box30251_1_gram31_run32 := by decide +kernel

private theorem box30251_1_gram31_run : box30251_1_gram29_right.bind (run row30251Orientation.signs 45 0xa230a320321032a77285a06587a3a083a673657372638063a85360a2603275a0318032607650a350a08380636582a0626052603280215021215032108265a67365735021318076502150a68575a3a85360328021502121503210) = box30251_1_gram31_run32 :=
  run_from_eq row30251Orientation.signs 32 13 0xa230a320321032a77285a06587a3a083a673657372638063a85360a2603275a0318032607650a350a08380636582a0626052603280215021215032108265a67365735021318076502150a68575a3a85360328021502121503210 box30251_1_gram31_run0_eq (box30251_1_gram31_run32_eq)

def box30251_1_gram31 : Tree 12 := .close 45 0xa230a320321032a77285a06587a3a083a673657372638063a85360a2603275a0318032607650a350a08380636582a0626052603280215021215032108265a67365735021318076502150a68575a3a85360328021502121503210
private theorem box30251_1_gram31_checked : box30251_1_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram31_run (by decide +kernel)

def box30251_1_gram29 : Tree 12 := .split 11 0x50213180215080215021215050212150a05250212150 3 10 (-157065249771695) box30251_1_gram30 box30251_1_gram31
private theorem box30251_1_gram29_checked : box30251_1_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram29_run box30251_1_gram29_left_eq box30251_1_gram29_right_eq box30251_1_gram30_checked box30251_1_gram31_checked

private def box30251_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram28_right.bind (run row30251Orientation.signs 3 0x318080536053))).map Grid.toRows)
private def box30251_1_gram32_run0 : Option (Grid 12) := box30251_1_gram32_run0Rows.map Grid.ofRows
private theorem box30251_1_gram32_run0_eq : (box30251_1_gram28_right.bind (run row30251Orientation.signs 3 0x318080536053)) = box30251_1_gram32_run0 := by decide +kernel

private theorem box30251_1_gram32_run : box30251_1_gram28_right.bind (run row30251Orientation.signs 3 0x318080536053) = box30251_1_gram32_run0 :=
  box30251_1_gram32_run0_eq

private def box30251_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram32_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box30251_1_gram32_left : Option (Grid 12) := box30251_1_gram32_leftRows.map Grid.ofRows
private theorem box30251_1_gram32_left_eq : splitChild? row30251Orientation.signs box30251_1_gram32_run0 0 0 3 10 (-157065249771695) false = box30251_1_gram32_left := by decide +kernel

private def box30251_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram32_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box30251_1_gram32_right : Option (Grid 12) := box30251_1_gram32_rightRows.map Grid.ofRows
private theorem box30251_1_gram32_right_eq : splitChild? row30251Orientation.signs box30251_1_gram32_run0 0 0 3 10 (-157065249771695) true = box30251_1_gram32_right := by decide +kernel

private def box30251_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram32_left.bind (run row30251Orientation.signs 9 0x7130615353a7768375837183807387a3a853))).map Grid.toRows)
private def box30251_1_gram33_run0 : Option (Grid 12) := box30251_1_gram33_run0Rows.map Grid.ofRows
private theorem box30251_1_gram33_run0_eq : (box30251_1_gram32_left.bind (run row30251Orientation.signs 9 0x7130615353a7768375837183807387a3a853)) = box30251_1_gram33_run0 := by decide +kernel

private theorem box30251_1_gram33_run : box30251_1_gram32_left.bind (run row30251Orientation.signs 9 0x7130615353a7768375837183807387a3a853) = box30251_1_gram33_run0 :=
  box30251_1_gram33_run0_eq

private def box30251_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram33_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box30251_1_gram33_left : Option (Grid 12) := box30251_1_gram33_leftRows.map Grid.ofRows
private theorem box30251_1_gram33_left_eq : splitChild? row30251Orientation.signs box30251_1_gram33_run0 0 0 0 5 (85872992000666) false = box30251_1_gram33_left := by decide +kernel

private def box30251_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram33_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box30251_1_gram33_right : Option (Grid 12) := box30251_1_gram33_rightRows.map Grid.ofRows
private theorem box30251_1_gram33_right_eq : splitChild? row30251Orientation.signs box30251_1_gram33_run0 0 0 0 5 (85872992000666) true = box30251_1_gram33_right := by decide +kernel

private def box30251_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram33_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_1_gram34_run0 : Option (Grid 12) := box30251_1_gram34_run0Rows.map Grid.ofRows
private theorem box30251_1_gram34_run0_eq : (box30251_1_gram33_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_1_gram34_run0 := by decide +kernel

private theorem box30251_1_gram34_run : box30251_1_gram33_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_1_gram34_run0 :=
  box30251_1_gram34_run0_eq

private def box30251_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram34_run0 0 0 3 10 (-180796002362037) false).map Grid.toRows)
private def box30251_1_gram34_left : Option (Grid 12) := box30251_1_gram34_leftRows.map Grid.ofRows
private theorem box30251_1_gram34_left_eq : splitChild? row30251Orientation.signs box30251_1_gram34_run0 0 0 3 10 (-180796002362037) false = box30251_1_gram34_left := by decide +kernel

private def box30251_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram34_run0 0 0 3 10 (-180796002362037) true).map Grid.toRows)
private def box30251_1_gram34_right : Option (Grid 12) := box30251_1_gram34_rightRows.map Grid.ofRows
private theorem box30251_1_gram34_right_eq : splitChild? row30251Orientation.signs box30251_1_gram34_run0 0 0 3 10 (-180796002362037) true = box30251_1_gram34_right := by decide +kernel

private def box30251_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram34_left.bind (run row30251Orientation.signs 32 0x50a3a083807370637653805360a26582a0626052768171a0612053a7608782a6a18671a5a375826575a3a67365738073875380537681612053a7608787a375a3a083a073))).map Grid.toRows)
private def box30251_1_gram35_run0 : Option (Grid 12) := box30251_1_gram35_run0Rows.map Grid.ofRows
private theorem box30251_1_gram35_run0_eq : (box30251_1_gram34_left.bind (run row30251Orientation.signs 32 0x50a3a083807370637653805360a26582a0626052768171a0612053a7608782a6a18671a5a375826575a3a67365738073875380537681612053a7608787a375a3a083a073)) = box30251_1_gram35_run0 := by decide +kernel

private def box30251_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram35_run0.bind (run row30251Orientation.signs 2 0x50a3a083))).map Grid.toRows)
private def box30251_1_gram35_run32 : Option (Grid 12) := box30251_1_gram35_run32Rows.map Grid.ofRows
private theorem box30251_1_gram35_run32_eq : (box30251_1_gram35_run0.bind (run row30251Orientation.signs 2 0x50a3a083)) = box30251_1_gram35_run32 := by decide +kernel

private theorem box30251_1_gram35_run : box30251_1_gram34_left.bind (run row30251Orientation.signs 34 0x50a3a083807370637653805360a26582a0626052768171a0612053a7608782a6a18671a5a375826575a3a67365738073875380537681612053a7608787a375a3a083a073) = box30251_1_gram35_run32 :=
  run_from_eq row30251Orientation.signs 32 2 0x50a3a083807370637653805360a26582a0626052768171a0612053a7608782a6a18671a5a375826575a3a67365738073875380537681612053a7608787a375a3a083a073 box30251_1_gram35_run0_eq (box30251_1_gram35_run32_eq)

def box30251_1_gram35 : Tree 12 := .close 34 0x50a3a083807370637653805360a26582a0626052768171a0612053a7608782a6a18671a5a375826575a3a67365738073875380537681612053a7608787a375a3a083a073
private theorem box30251_1_gram35_checked : box30251_1_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram35_run (by decide +kernel)

private def box30251_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram34_right.bind (run row30251Orientation.signs 12 0x306260523210657376813180612053a7608771a587a375a3))).map Grid.toRows)
private def box30251_1_gram36_run0 : Option (Grid 12) := box30251_1_gram36_run0Rows.map Grid.ofRows
private theorem box30251_1_gram36_run0_eq : (box30251_1_gram34_right.bind (run row30251Orientation.signs 12 0x306260523210657376813180612053a7608771a587a375a3)) = box30251_1_gram36_run0 := by decide +kernel

private theorem box30251_1_gram36_run : box30251_1_gram34_right.bind (run row30251Orientation.signs 12 0x306260523210657376813180612053a7608771a587a375a3) = box30251_1_gram36_run0 :=
  box30251_1_gram36_run0_eq

def box30251_1_gram36 : Tree 12 := .close 12 0x306260523210657376813180612053a7608771a587a375a3
private theorem box30251_1_gram36_checked : box30251_1_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram36_run (by decide +kernel)

def box30251_1_gram34 : Tree 12 := .split 1 0x2150 3 10 (-180796002362037) box30251_1_gram35 box30251_1_gram36
private theorem box30251_1_gram34_checked : box30251_1_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram34_run box30251_1_gram34_left_eq box30251_1_gram34_right_eq box30251_1_gram35_checked box30251_1_gram36_checked

private def box30251_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram33_right.bind (run row30251Orientation.signs 8 0xa051a186a67376816120608780532150))).map Grid.toRows)
private def box30251_1_gram37_run0 : Option (Grid 12) := box30251_1_gram37_run0Rows.map Grid.ofRows
private theorem box30251_1_gram37_run0_eq : (box30251_1_gram33_right.bind (run row30251Orientation.signs 8 0xa051a186a67376816120608780532150)) = box30251_1_gram37_run0 := by decide +kernel

private theorem box30251_1_gram37_run : box30251_1_gram33_right.bind (run row30251Orientation.signs 8 0xa051a186a67376816120608780532150) = box30251_1_gram37_run0 :=
  box30251_1_gram37_run0_eq

private def box30251_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram37_run0 0 0 3 10 (-180796002362037) false).map Grid.toRows)
private def box30251_1_gram37_left : Option (Grid 12) := box30251_1_gram37_leftRows.map Grid.ofRows
private theorem box30251_1_gram37_left_eq : splitChild? row30251Orientation.signs box30251_1_gram37_run0 0 0 3 10 (-180796002362037) false = box30251_1_gram37_left := by decide +kernel

private def box30251_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram37_run0 0 0 3 10 (-180796002362037) true).map Grid.toRows)
private def box30251_1_gram37_right : Option (Grid 12) := box30251_1_gram37_rightRows.map Grid.ofRows
private theorem box30251_1_gram37_right_eq : splitChild? row30251Orientation.signs box30251_1_gram37_run0 0 0 3 10 (-180796002362037) true = box30251_1_gram37_right := by decide +kernel

private def box30251_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram37_left.bind (run row30251Orientation.signs 9 0xa37575a3756376816520612053a7608787a3))).map Grid.toRows)
private def box30251_1_gram38_run0 : Option (Grid 12) := box30251_1_gram38_run0Rows.map Grid.ofRows
private theorem box30251_1_gram38_run0_eq : (box30251_1_gram37_left.bind (run row30251Orientation.signs 9 0xa37575a3756376816520612053a7608787a3)) = box30251_1_gram38_run0 := by decide +kernel

private theorem box30251_1_gram38_run : box30251_1_gram37_left.bind (run row30251Orientation.signs 9 0xa37575a3756376816520612053a7608787a3) = box30251_1_gram38_run0 :=
  box30251_1_gram38_run0_eq

def box30251_1_gram38 : Tree 12 := .close 9 0xa37575a3756376816520612053a7608787a3
private theorem box30251_1_gram38_checked : box30251_1_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram38_run (by decide +kernel)

private def box30251_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram37_right.bind (run row30251Orientation.signs 19 0xa0868076a673805360a2a062768171a0a620a120612053a7608771a5a68587a375a3a083a673))).map Grid.toRows)
private def box30251_1_gram39_run0 : Option (Grid 12) := box30251_1_gram39_run0Rows.map Grid.ofRows
private theorem box30251_1_gram39_run0_eq : (box30251_1_gram37_right.bind (run row30251Orientation.signs 19 0xa0868076a673805360a2a062768171a0a620a120612053a7608771a5a68587a375a3a083a673)) = box30251_1_gram39_run0 := by decide +kernel

private theorem box30251_1_gram39_run : box30251_1_gram37_right.bind (run row30251Orientation.signs 19 0xa0868076a673805360a2a062768171a0a620a120612053a7608771a5a68587a375a3a083a673) = box30251_1_gram39_run0 :=
  box30251_1_gram39_run0_eq

def box30251_1_gram39 : Tree 12 := .close 19 0xa0868076a673805360a2a062768171a0a620a120612053a7608771a5a68587a375a3a083a673
private theorem box30251_1_gram39_checked : box30251_1_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram39_run (by decide +kernel)

def box30251_1_gram37 : Tree 12 := .split 8 0xa051a186a67376816120608780532150 3 10 (-180796002362037) box30251_1_gram38 box30251_1_gram39
private theorem box30251_1_gram37_checked : box30251_1_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram37_run box30251_1_gram37_left_eq box30251_1_gram37_right_eq box30251_1_gram38_checked box30251_1_gram39_checked

def box30251_1_gram33 : Tree 12 := .split 9 0x7130615353a7768375837183807387a3a853 0 5 (85872992000666) box30251_1_gram34 box30251_1_gram37
private theorem box30251_1_gram33_checked : box30251_1_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram33_run box30251_1_gram33_left_eq box30251_1_gram33_right_eq box30251_1_gram34_checked box30251_1_gram37_checked

private def box30251_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853))).map Grid.toRows)
private def box30251_1_gram40_run0 : Option (Grid 12) := box30251_1_gram40_run0Rows.map Grid.ofRows
private theorem box30251_1_gram40_run0_eq : (box30251_1_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853)) = box30251_1_gram40_run0 := by decide +kernel

private theorem box30251_1_gram40_run : box30251_1_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853) = box30251_1_gram40_run0 :=
  box30251_1_gram40_run0_eq

private def box30251_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram40_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box30251_1_gram40_left : Option (Grid 12) := box30251_1_gram40_leftRows.map Grid.ofRows
private theorem box30251_1_gram40_left_eq : splitChild? row30251Orientation.signs box30251_1_gram40_run0 0 0 0 5 (85872992000666) false = box30251_1_gram40_left := by decide +kernel

private def box30251_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram40_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box30251_1_gram40_right : Option (Grid 12) := box30251_1_gram40_rightRows.map Grid.ofRows
private theorem box30251_1_gram40_right_eq : splitChild? row30251Orientation.signs box30251_1_gram40_run0 0 0 0 5 (85872992000666) true = box30251_1_gram40_right := by decide +kernel

private def box30251_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram40_left.bind (run row30251Orientation.signs 32 0xa062a632a03232a03260a083806360a2a062806260526032a0513260a186a6856185a083a6736573806361526052765065736052765065736582605260327650321082656573605276502150))).map Grid.toRows)
private def box30251_1_gram41_run0 : Option (Grid 12) := box30251_1_gram41_run0Rows.map Grid.ofRows
private theorem box30251_1_gram41_run0_eq : (box30251_1_gram40_left.bind (run row30251Orientation.signs 32 0xa062a632a03232a03260a083806360a2a062806260526032a0513260a186a6856185a083a6736573806361526052765065736052765065736582605260327650321082656573605276502150)) = box30251_1_gram41_run0 := by decide +kernel

private def box30251_1_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram41_run0.bind (run row30251Orientation.signs 6 0xa062a632a03232a03260a083))).map Grid.toRows)
private def box30251_1_gram41_run32 : Option (Grid 12) := box30251_1_gram41_run32Rows.map Grid.ofRows
private theorem box30251_1_gram41_run32_eq : (box30251_1_gram41_run0.bind (run row30251Orientation.signs 6 0xa062a632a03232a03260a083)) = box30251_1_gram41_run32 := by decide +kernel

private theorem box30251_1_gram41_run : box30251_1_gram40_left.bind (run row30251Orientation.signs 38 0xa062a632a03232a03260a083806360a2a062806260526032a0513260a186a6856185a083a6736573806361526052765065736052765065736582605260327650321082656573605276502150) = box30251_1_gram41_run32 :=
  run_from_eq row30251Orientation.signs 32 6 0xa062a632a03232a03260a083806360a2a062806260526032a0513260a186a6856185a083a6736573806361526052765065736052765065736582605260327650321082656573605276502150 box30251_1_gram41_run0_eq (box30251_1_gram41_run32_eq)

def box30251_1_gram41 : Tree 12 := .close 38 0xa062a632a03232a03260a083806360a2a062806260526032a0513260a186a6856185a083a6736573806361526052765065736052765065736582605260327650321082656573605276502150
private theorem box30251_1_gram41_checked : box30251_1_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram41_run (by decide +kernel)

private def box30251_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram40_right.bind (run row30251Orientation.signs 4 0xa0513210a1822150))).map Grid.toRows)
private def box30251_1_gram42_run0 : Option (Grid 12) := box30251_1_gram42_run0Rows.map Grid.ofRows
private theorem box30251_1_gram42_run0_eq : (box30251_1_gram40_right.bind (run row30251Orientation.signs 4 0xa0513210a1822150)) = box30251_1_gram42_run0 := by decide +kernel

private theorem box30251_1_gram42_run : box30251_1_gram40_right.bind (run row30251Orientation.signs 4 0xa0513210a1822150) = box30251_1_gram42_run0 :=
  box30251_1_gram42_run0_eq

private def box30251_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram42_run0 0 0 3 5 (-38411486819983) false).map Grid.toRows)
private def box30251_1_gram42_left : Option (Grid 12) := box30251_1_gram42_leftRows.map Grid.ofRows
private theorem box30251_1_gram42_left_eq : splitChild? row30251Orientation.signs box30251_1_gram42_run0 0 0 3 5 (-38411486819983) false = box30251_1_gram42_left := by decide +kernel

private def box30251_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram42_run0 0 0 3 5 (-38411486819983) true).map Grid.toRows)
private def box30251_1_gram42_right : Option (Grid 12) := box30251_1_gram42_rightRows.map Grid.ofRows
private theorem box30251_1_gram42_right_eq : splitChild? row30251Orientation.signs box30251_1_gram42_run0 0 0 3 5 (-38411486819983) true = box30251_1_gram42_right := by decide +kernel

private def box30251_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram42_left.bind (run row30251Orientation.signs 16 0x321032a731a57263327076507250a120728575a3a0838073a853875380536053))).map Grid.toRows)
private def box30251_1_gram43_run0 : Option (Grid 12) := box30251_1_gram43_run0Rows.map Grid.ofRows
private theorem box30251_1_gram43_run0_eq : (box30251_1_gram42_left.bind (run row30251Orientation.signs 16 0x321032a731a57263327076507250a120728575a3a0838073a853875380536053)) = box30251_1_gram43_run0 := by decide +kernel

private theorem box30251_1_gram43_run : box30251_1_gram42_left.bind (run row30251Orientation.signs 16 0x321032a731a57263327076507250a120728575a3a0838073a853875380536053) = box30251_1_gram43_run0 :=
  box30251_1_gram43_run0_eq

def box30251_1_gram43 : Tree 12 := .close 16 0x321032a731a57263327076507250a120728575a3a0838073a853875380536053
private theorem box30251_1_gram43_checked : box30251_1_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram43_run (by decide +kernel)

private def box30251_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753))).map Grid.toRows)
private def box30251_1_gram44_run0 : Option (Grid 12) := box30251_1_gram44_run0Rows.map Grid.ofRows
private theorem box30251_1_gram44_run0_eq : (box30251_1_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753)) = box30251_1_gram44_run0 := by decide +kernel

private theorem box30251_1_gram44_run : box30251_1_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753) = box30251_1_gram44_run0 :=
  box30251_1_gram44_run0_eq

def box30251_1_gram44 : Tree 12 := .close 8 0x32707250325032107285318575a38753
private theorem box30251_1_gram44_checked : box30251_1_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram44_run (by decide +kernel)

def box30251_1_gram42 : Tree 12 := .split 4 0xa0513210a1822150 3 5 (-38411486819983) box30251_1_gram43 box30251_1_gram44
private theorem box30251_1_gram42_checked : box30251_1_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram42_run box30251_1_gram42_left_eq box30251_1_gram42_right_eq box30251_1_gram43_checked box30251_1_gram44_checked

def box30251_1_gram40 : Tree 12 := .split 3 0x87a375a3a853 0 5 (85872992000666) box30251_1_gram41 box30251_1_gram42
private theorem box30251_1_gram40_checked : box30251_1_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram40_run box30251_1_gram40_left_eq box30251_1_gram40_right_eq box30251_1_gram41_checked box30251_1_gram42_checked

def box30251_1_gram32 : Tree 12 := .split 3 0x318080536053 3 10 (-157065249771695) box30251_1_gram33 box30251_1_gram40
private theorem box30251_1_gram32_checked : box30251_1_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram32_run box30251_1_gram32_left_eq box30251_1_gram32_right_eq box30251_1_gram33_checked box30251_1_gram40_checked

def box30251_1_gram28 : Tree 12 := .split 1 0x8753 0 5 (62142239410324) box30251_1_gram29 box30251_1_gram32
private theorem box30251_1_gram28_checked : box30251_1_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram28_run box30251_1_gram28_left_eq box30251_1_gram28_right_eq box30251_1_gram29_checked box30251_1_gram32_checked

def box30251_1_gram10 : Tree 12 := .split 0 0x0 3 5 (-62142239410325) box30251_1_gram11 box30251_1_gram28
private theorem box30251_1_gram10_checked : box30251_1_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram10_run box30251_1_gram10_left_eq box30251_1_gram10_right_eq box30251_1_gram11_checked box30251_1_gram28_checked

private def box30251_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram9_right.bind (run row30251Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30251_1_gram45_run0 : Option (Grid 12) := box30251_1_gram45_run0Rows.map Grid.ofRows
private theorem box30251_1_gram45_run0_eq : (box30251_1_gram9_right.bind (run row30251Orientation.signs 1 0xa073)) = box30251_1_gram45_run0 := by decide +kernel

private theorem box30251_1_gram45_run : box30251_1_gram9_right.bind (run row30251Orientation.signs 1 0xa073) = box30251_1_gram45_run0 :=
  box30251_1_gram45_run0_eq

private def box30251_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram45_run0 0 0 3 5 (-62142239410325) false).map Grid.toRows)
private def box30251_1_gram45_left : Option (Grid 12) := box30251_1_gram45_leftRows.map Grid.ofRows
private theorem box30251_1_gram45_left_eq : splitChild? row30251Orientation.signs box30251_1_gram45_run0 0 0 3 5 (-62142239410325) false = box30251_1_gram45_left := by decide +kernel

private def box30251_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram45_run0 0 0 3 5 (-62142239410325) true).map Grid.toRows)
private def box30251_1_gram45_right : Option (Grid 12) := box30251_1_gram45_rightRows.map Grid.ofRows
private theorem box30251_1_gram45_right_eq : splitChild? row30251Orientation.signs box30251_1_gram45_run0 0 0 3 5 (-62142239410325) true = box30251_1_gram45_right := by decide +kernel

private def box30251_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram45_left.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_1_gram46_run0 : Option (Grid 12) := box30251_1_gram46_run0Rows.map Grid.ofRows
private theorem box30251_1_gram46_run0_eq : (box30251_1_gram45_left.bind (run row30251Orientation.signs 1 0x6053)) = box30251_1_gram46_run0 := by decide +kernel

private theorem box30251_1_gram46_run : box30251_1_gram45_left.bind (run row30251Orientation.signs 1 0x6053) = box30251_1_gram46_run0 :=
  box30251_1_gram46_run0_eq

private def box30251_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram46_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box30251_1_gram46_left : Option (Grid 12) := box30251_1_gram46_leftRows.map Grid.ofRows
private theorem box30251_1_gram46_left_eq : splitChild? row30251Orientation.signs box30251_1_gram46_run0 0 0 3 10 (-62142239410325) false = box30251_1_gram46_left := by decide +kernel

private def box30251_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram46_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box30251_1_gram46_right : Option (Grid 12) := box30251_1_gram46_rightRows.map Grid.ofRows
private theorem box30251_1_gram46_right_eq : splitChild? row30251Orientation.signs box30251_1_gram46_run0 0 0 3 10 (-62142239410325) true = box30251_1_gram46_right := by decide +kernel

private def box30251_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram46_left.bind (run row30251Orientation.signs 32 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681803161303210a18671a531a56032713061303210a18631a5a67361536582a182a852a652603231806130321031a58265768380736582a18282a587a375a3a853))).map Grid.toRows)
private def box30251_1_gram47_run0 : Option (Grid 12) := box30251_1_gram47_run0Rows.map Grid.ofRows
private theorem box30251_1_gram47_run0_eq : (box30251_1_gram46_left.bind (run row30251Orientation.signs 32 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681803161303210a18671a531a56032713061303210a18631a5a67361536582a182a852a652603231806130321031a58265768380736582a18282a587a375a3a853)) = box30251_1_gram47_run0 := by decide +kernel

private def box30251_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram47_run0.bind (run row30251Orientation.signs 32 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681))).map Grid.toRows)
private def box30251_1_gram47_run32 : Option (Grid 12) := box30251_1_gram47_run32Rows.map Grid.ofRows
private theorem box30251_1_gram47_run32_eq : (box30251_1_gram47_run0.bind (run row30251Orientation.signs 32 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681)) = box30251_1_gram47_run32 := by decide +kernel

private def box30251_1_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram47_run32.bind (run row30251Orientation.signs 32 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a861))).map Grid.toRows)
private def box30251_1_gram47_run64 : Option (Grid 12) := box30251_1_gram47_run64Rows.map Grid.ofRows
private theorem box30251_1_gram47_run64_eq : (box30251_1_gram47_run32.bind (run row30251Orientation.signs 32 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a861)) = box30251_1_gram47_run64 := by decide +kernel

private def box30251_1_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram47_run64.bind (run row30251Orientation.signs 21 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5))).map Grid.toRows)
private def box30251_1_gram47_run96 : Option (Grid 12) := box30251_1_gram47_run96Rows.map Grid.ofRows
private theorem box30251_1_gram47_run96_eq : (box30251_1_gram47_run64.bind (run row30251Orientation.signs 21 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5)) = box30251_1_gram47_run96 := by decide +kernel

private theorem box30251_1_gram47_run : box30251_1_gram46_left.bind (run row30251Orientation.signs 117 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681803161303210a18671a531a56032713061303210a18631a5a67361536582a182a852a652603231806130321031a58265768380736582a18282a587a375a3a853) = box30251_1_gram47_run96 :=
  run_from_eq row30251Orientation.signs 32 85 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681803161303210a18671a531a56032713061303210a18631a5a67361536582a182a852a652603231806130321031a58265768380736582a18282a587a375a3a853 box30251_1_gram47_run0_eq (run_from_eq row30251Orientation.signs 32 53 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681 box30251_1_gram47_run32_eq (run_from_eq row30251Orientation.signs 32 21 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a861 box30251_1_gram47_run64_eq (box30251_1_gram47_run96_eq)))

def box30251_1_gram47 : Tree 12 := .close 117 0xa681a6516531613061203120a18681a5a685a67360a2a6527681a86165313260613061203120a18681a5a68587a3a083a67360a2a6527681a8616531318032606120a18687a3a083a67360a2a6527681a861653180313180713061306120a083a67360a2a6527681a86165318031318071306130a186a083a673615360327681a86180313180713061303210a18671a531a5a67361537681803131806130a18631a5a673a65260327681803161303210a18671a531a56032713061303210a18631a5a67361536582a182a852a652603231806130321031a58265768380736582a18282a587a375a3a853
private theorem box30251_1_gram47_checked : box30251_1_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram47_run (by decide +kernel)

private def box30251_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram46_right.bind (run row30251Orientation.signs 24 0xa86386a1a681a861613061a831a5316565a3a681a620a186a0636153a6526531613031a56032a12032a5a673a073a853))).map Grid.toRows)
private def box30251_1_gram48_run0 : Option (Grid 12) := box30251_1_gram48_run0Rows.map Grid.ofRows
private theorem box30251_1_gram48_run0_eq : (box30251_1_gram46_right.bind (run row30251Orientation.signs 24 0xa86386a1a681a861613061a831a5316565a3a681a620a186a0636153a6526531613031a56032a12032a5a673a073a853)) = box30251_1_gram48_run0 := by decide +kernel

private theorem box30251_1_gram48_run : box30251_1_gram46_right.bind (run row30251Orientation.signs 24 0xa86386a1a681a861613061a831a5316565a3a681a620a186a0636153a6526531613031a56032a12032a5a673a073a853) = box30251_1_gram48_run0 :=
  box30251_1_gram48_run0_eq

def box30251_1_gram48 : Tree 12 := .close 24 0xa86386a1a681a861613061a831a5316565a3a681a620a186a0636153a6526531613031a56032a12032a5a673a073a853
private theorem box30251_1_gram48_checked : box30251_1_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram48_run (by decide +kernel)

def box30251_1_gram46 : Tree 12 := .split 1 0x6053 3 10 (-62142239410325) box30251_1_gram47 box30251_1_gram48
private theorem box30251_1_gram46_checked : box30251_1_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram46_run box30251_1_gram46_left_eq box30251_1_gram46_right_eq box30251_1_gram47_checked box30251_1_gram48_checked

private theorem box30251_1_gram49_run : box30251_1_gram45_right.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram45_right :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram45_right

private def box30251_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram45_right 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box30251_1_gram49_left : Option (Grid 12) := box30251_1_gram49_leftRows.map Grid.ofRows
private theorem box30251_1_gram49_left_eq : splitChild? row30251Orientation.signs box30251_1_gram45_right 0 0 3 10 (-62142239410325) false = box30251_1_gram49_left := by decide +kernel

private def box30251_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram45_right 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box30251_1_gram49_right : Option (Grid 12) := box30251_1_gram49_rightRows.map Grid.ofRows
private theorem box30251_1_gram49_right_eq : splitChild? row30251Orientation.signs box30251_1_gram45_right 0 0 3 10 (-62142239410325) true = box30251_1_gram49_right := by decide +kernel

private def box30251_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram49_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_1_gram50_run0 : Option (Grid 12) := box30251_1_gram50_run0Rows.map Grid.ofRows
private theorem box30251_1_gram50_run0_eq : (box30251_1_gram49_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_1_gram50_run0 := by decide +kernel

private theorem box30251_1_gram50_run : box30251_1_gram49_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_1_gram50_run0 :=
  box30251_1_gram50_run0_eq

private def box30251_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram50_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box30251_1_gram50_left : Option (Grid 12) := box30251_1_gram50_leftRows.map Grid.ofRows
private theorem box30251_1_gram50_left_eq : splitChild? row30251Orientation.signs box30251_1_gram50_run0 0 0 0 5 (62142239410324) false = box30251_1_gram50_left := by decide +kernel

private def box30251_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram50_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box30251_1_gram50_right : Option (Grid 12) := box30251_1_gram50_rightRows.map Grid.ofRows
private theorem box30251_1_gram50_right_eq : splitChild? row30251Orientation.signs box30251_1_gram50_run0 0 0 0 5 (62142239410324) true = box30251_1_gram50_right := by decide +kernel

private def box30251_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram50_left.bind (run row30251Orientation.signs 8 0xa073a05353a0a370a35070a3a053a052))).map Grid.toRows)
private def box30251_1_gram51_run0 : Option (Grid 12) := box30251_1_gram51_run0Rows.map Grid.ofRows
private theorem box30251_1_gram51_run0_eq : (box30251_1_gram50_left.bind (run row30251Orientation.signs 8 0xa073a05353a0a370a35070a3a053a052)) = box30251_1_gram51_run0 := by decide +kernel

private theorem box30251_1_gram51_run : box30251_1_gram50_left.bind (run row30251Orientation.signs 8 0xa073a05353a0a370a35070a3a053a052) = box30251_1_gram51_run0 :=
  box30251_1_gram51_run0_eq

def box30251_1_gram51 : Tree 12 := .close 8 0xa073a05353a0a370a35070a3a053a052
private theorem box30251_1_gram51_checked : box30251_1_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram51_run (by decide +kernel)

private theorem box30251_1_gram52_run : box30251_1_gram50_right.bind (run row30251Orientation.signs 0 0x0) = box30251_1_gram50_right :=
  run_from_zero row30251Orientation.signs 0 box30251_1_gram50_right

private def box30251_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram50_right 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box30251_1_gram52_left : Option (Grid 12) := box30251_1_gram52_leftRows.map Grid.ofRows
private theorem box30251_1_gram52_left_eq : splitChild? row30251Orientation.signs box30251_1_gram50_right 0 0 0 5 (85872992000666) false = box30251_1_gram52_left := by decide +kernel

private def box30251_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram50_right 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box30251_1_gram52_right : Option (Grid 12) := box30251_1_gram52_rightRows.map Grid.ofRows
private theorem box30251_1_gram52_right_eq : splitChild? row30251Orientation.signs box30251_1_gram50_right 0 0 0 5 (85872992000666) true = box30251_1_gram52_right := by decide +kernel

private def box30251_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram52_left.bind (run row30251Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30251_1_gram53_run0 : Option (Grid 12) := box30251_1_gram53_run0Rows.map Grid.ofRows
private theorem box30251_1_gram53_run0_eq : (box30251_1_gram52_left.bind (run row30251Orientation.signs 1 0xa052)) = box30251_1_gram53_run0 := by decide +kernel

private theorem box30251_1_gram53_run : box30251_1_gram52_left.bind (run row30251Orientation.signs 1 0xa052) = box30251_1_gram53_run0 :=
  box30251_1_gram53_run0_eq

private def box30251_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram53_run0 0 0 3 5 (-38411486819983) false).map Grid.toRows)
private def box30251_1_gram53_left : Option (Grid 12) := box30251_1_gram53_leftRows.map Grid.ofRows
private theorem box30251_1_gram53_left_eq : splitChild? row30251Orientation.signs box30251_1_gram53_run0 0 0 3 5 (-38411486819983) false = box30251_1_gram53_left := by decide +kernel

private def box30251_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_1_gram53_run0 0 0 3 5 (-38411486819983) true).map Grid.toRows)
private def box30251_1_gram53_right : Option (Grid 12) := box30251_1_gram53_rightRows.map Grid.ofRows
private theorem box30251_1_gram53_right_eq : splitChild? row30251Orientation.signs box30251_1_gram53_run0 0 0 3 5 (-38411486819983) true = box30251_1_gram53_right := by decide +kernel

private def box30251_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram53_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053))).map Grid.toRows)
private def box30251_1_gram54_run0 : Option (Grid 12) := box30251_1_gram54_run0Rows.map Grid.ofRows
private theorem box30251_1_gram54_run0_eq : (box30251_1_gram53_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053)) = box30251_1_gram54_run0 := by decide +kernel

private theorem box30251_1_gram54_run : box30251_1_gram53_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053) = box30251_1_gram54_run0 :=
  box30251_1_gram54_run0_eq

def box30251_1_gram54 : Tree 12 := .close 11 0xa08380738753a053a05175a0a12075a3a083a8538053
private theorem box30251_1_gram54_checked : box30251_1_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box30251_1_gram54_run (by decide +kernel)

private def box30251_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram53_right.bind (run row30251Orientation.signs 5 0x60323250321031856053))).map Grid.toRows)
private def box30251_1_gram55_run0 : Option (Grid 12) := box30251_1_gram55_run0Rows.map Grid.ofRows
private theorem box30251_1_gram55_run0_eq : (box30251_1_gram53_right.bind (run row30251Orientation.signs 5 0x60323250321031856053)) = box30251_1_gram55_run0 := by decide +kernel

private theorem box30251_1_gram55_run : box30251_1_gram53_right.bind (run row30251Orientation.signs 5 0x60323250321031856053) = box30251_1_gram55_run0 :=
  box30251_1_gram55_run0_eq

def box30251_1_gram55 : Tree 12 := .close 5 0x60323250321031856053
private theorem box30251_1_gram55_checked : box30251_1_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram55_run (by decide +kernel)

def box30251_1_gram53 : Tree 12 := .split 1 0xa052 3 5 (-38411486819983) box30251_1_gram54 box30251_1_gram55
private theorem box30251_1_gram53_checked : box30251_1_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram53_run box30251_1_gram53_left_eq box30251_1_gram53_right_eq box30251_1_gram54_checked box30251_1_gram55_checked

private def box30251_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram52_right.bind (run row30251Orientation.signs 9 0x6530652060323250321031a5a120a0838053))).map Grid.toRows)
private def box30251_1_gram56_run0 : Option (Grid 12) := box30251_1_gram56_run0Rows.map Grid.ofRows
private theorem box30251_1_gram56_run0_eq : (box30251_1_gram52_right.bind (run row30251Orientation.signs 9 0x6530652060323250321031a5a120a0838053)) = box30251_1_gram56_run0 := by decide +kernel

private theorem box30251_1_gram56_run : box30251_1_gram52_right.bind (run row30251Orientation.signs 9 0x6530652060323250321031a5a120a0838053) = box30251_1_gram56_run0 :=
  box30251_1_gram56_run0_eq

def box30251_1_gram56 : Tree 12 := .close 9 0x6530652060323250321031a5a120a0838053
private theorem box30251_1_gram56_checked : box30251_1_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram56_run (by decide +kernel)

def box30251_1_gram52 : Tree 12 := .split 0 0x0 0 5 (85872992000666) box30251_1_gram53 box30251_1_gram56
private theorem box30251_1_gram52_checked : box30251_1_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram50_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram52_run box30251_1_gram52_left_eq box30251_1_gram52_right_eq box30251_1_gram53_checked box30251_1_gram56_checked

def box30251_1_gram50 : Tree 12 := .split 1 0xa853 0 5 (62142239410324) box30251_1_gram51 box30251_1_gram52
private theorem box30251_1_gram50_checked : box30251_1_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_1_gram50_run box30251_1_gram50_left_eq box30251_1_gram50_right_eq box30251_1_gram51_checked box30251_1_gram52_checked

private def box30251_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_1_gram49_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073))).map Grid.toRows)
private def box30251_1_gram57_run0 : Option (Grid 12) := box30251_1_gram57_run0Rows.map Grid.ofRows
private theorem box30251_1_gram57_run0_eq : (box30251_1_gram49_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073)) = box30251_1_gram57_run0 := by decide +kernel

private theorem box30251_1_gram57_run : box30251_1_gram49_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073) = box30251_1_gram57_run0 :=
  box30251_1_gram57_run0_eq

def box30251_1_gram57 : Tree 12 := .close 5 0x6320321031a5a120a073
private theorem box30251_1_gram57_checked : box30251_1_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box30251_1_gram57_run (by decide +kernel)

def box30251_1_gram49 : Tree 12 := .split 0 0x0 3 10 (-62142239410325) box30251_1_gram50 box30251_1_gram57
private theorem box30251_1_gram49_checked : box30251_1_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram49_run box30251_1_gram49_left_eq box30251_1_gram49_right_eq box30251_1_gram50_checked box30251_1_gram57_checked

def box30251_1_gram45 : Tree 12 := .split 1 0xa073 3 5 (-62142239410325) box30251_1_gram46 box30251_1_gram49
private theorem box30251_1_gram45_checked : box30251_1_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram45_run box30251_1_gram45_left_eq box30251_1_gram45_right_eq box30251_1_gram46_checked box30251_1_gram49_checked

def box30251_1_gram9 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box30251_1_gram10 box30251_1_gram45
theorem box30251_1_gram9_checked : box30251_1_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30251_1_gram9_run box30251_1_gram9_left_eq box30251_1_gram9_right_eq box30251_1_gram10_checked box30251_1_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
