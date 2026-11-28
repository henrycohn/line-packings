module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2305_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_28_gram2306_run0 : Option (Grid 12) := box27686_28_gram2306_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2306_run0_eq : (box27686_28_gram2305_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram2306_run0 := by decide +kernel

private theorem box27686_28_gram2306_run : box27686_28_gram2305_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram2306_run0 :=
  box27686_28_gram2306_run0_eq

private def box27686_28_gram2306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2306_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2306_left : Option (Grid 12) := box27686_28_gram2306_leftRows.map Grid.ofRows
private theorem box27686_28_gram2306_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2306_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2306_left := by decide +kernel

private def box27686_28_gram2306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2306_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2306_right : Option (Grid 12) := box27686_28_gram2306_rightRows.map Grid.ofRows
private theorem box27686_28_gram2306_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2306_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2306_right := by decide +kernel

private def box27686_28_gram2307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2306_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371))).map Grid.toRows)
private def box27686_28_gram2307_run0 : Option (Grid 12) := box27686_28_gram2307_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2307_run0_eq : (box27686_28_gram2306_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371)) = box27686_28_gram2307_run0 := by decide +kernel

private theorem box27686_28_gram2307_run : box27686_28_gram2306_left.bind (run row27686Orientation.signs 4 0x43a787a1a471a371) = box27686_28_gram2307_run0 :=
  box27686_28_gram2307_run0_eq

private def box27686_28_gram2307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2307_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2307_left : Option (Grid 12) := box27686_28_gram2307_leftRows.map Grid.ofRows
private theorem box27686_28_gram2307_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2307_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2307_left := by decide +kernel

private def box27686_28_gram2307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2307_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2307_right : Option (Grid 12) := box27686_28_gram2307_rightRows.map Grid.ofRows
private theorem box27686_28_gram2307_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2307_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2307_right := by decide +kernel

private def box27686_28_gram2308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2307_left.bind (run row27686Orientation.signs 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2308_run0 : Option (Grid 12) := box27686_28_gram2308_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2308_run0_eq : (box27686_28_gram2307_left.bind (run row27686Orientation.signs 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031)) = box27686_28_gram2308_run0 := by decide +kernel

private theorem box27686_28_gram2308_run : box27686_28_gram2307_left.bind (run row27686Orientation.signs 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031) = box27686_28_gram2308_run0 :=
  box27686_28_gram2308_run0_eq

private def box27686_28_gram2308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2308_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2308_left : Option (Grid 12) := box27686_28_gram2308_leftRows.map Grid.ofRows
private theorem box27686_28_gram2308_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2308_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2308_left := by decide +kernel

private def box27686_28_gram2308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2308_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2308_right : Option (Grid 12) := box27686_28_gram2308_rightRows.map Grid.ofRows
private theorem box27686_28_gram2308_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2308_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2308_right := by decide +kernel

private def box27686_28_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2308_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270a94098409740914061a59783a2732173a0738073a65376539043635287a18471705150314031327087a38493a983527381739143a37153714371973170313270))).map Grid.toRows)
private def box27686_28_gram2309_run0 : Option (Grid 12) := box27686_28_gram2309_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2309_run0_eq : (box27686_28_gram2308_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270a94098409740914061a59783a2732173a0738073a65376539043635287a18471705150314031327087a38493a983527381739143a37153714371973170313270)) = box27686_28_gram2309_run0 := by decide +kernel

private def box27686_28_gram2309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2309_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270))).map Grid.toRows)
private def box27686_28_gram2309_run32 : Option (Grid 12) := box27686_28_gram2309_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2309_run32_eq : (box27686_28_gram2309_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270)) = box27686_28_gram2309_run32 := by decide +kernel

private theorem box27686_28_gram2309_run : box27686_28_gram2308_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270a94098409740914061a59783a2732173a0738073a65376539043635287a18471705150314031327087a38493a983527381739143a37153714371973170313270) = box27686_28_gram2309_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270a94098409740914061a59783a2732173a0738073a65376539043635287a18471705150314031327087a38493a983527381739143a37153714371973170313270 box27686_28_gram2309_run0_eq (box27686_28_gram2309_run32_eq)

def box27686_28_gram2309 : Tree 12 := .close 56 0x63b996b8b39898b696718621762186b996b861a581938273635287a19671a621862161a598a3819382735273a6213270a94098409740914061a59783a2732173a0738073a65376539043635287a18471705150314031327087a38493a983527381739143a37153714371973170313270
private theorem box27686_28_gram2309_checked : box27686_28_gram2309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2308_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2309_run (by decide +kernel)

private def box27686_28_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2308_right.bind (run row27686Orientation.signs 32 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a62161a598a392a3a62192a0a9409840974061a59783a27321738073a653635284719731403184a0327087a38493a9835273a07391439043a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2310_run0 : Option (Grid 12) := box27686_28_gram2310_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2310_run0_eq : (box27686_28_gram2308_right.bind (run row27686Orientation.signs 32 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a62161a598a392a3a62192a0a9409840974061a59783a27321738073a653635284719731403184a0327087a38493a9835273a07391439043a3715371437170313270)) = box27686_28_gram2310_run0 := by decide +kernel

private def box27686_28_gram2310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2310_run0.bind (run row27686Orientation.signs 17 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a621))).map Grid.toRows)
private def box27686_28_gram2310_run32 : Option (Grid 12) := box27686_28_gram2310_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2310_run32_eq : (box27686_28_gram2310_run0.bind (run row27686Orientation.signs 17 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a621)) = box27686_28_gram2310_run32 := by decide +kernel

private theorem box27686_28_gram2310_run : box27686_28_gram2308_right.bind (run row27686Orientation.signs 49 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a62161a598a392a3a62192a0a9409840974061a59783a27321738073a653635284719731403184a0327087a38493a9835273a07391439043a3715371437170313270) = box27686_28_gram2310_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a62161a598a392a3a62192a0a9409840974061a59783a27321738073a653635284719731403184a0327087a38493a9835273a07391439043a3715371437170313270 box27686_28_gram2310_run0_eq (box27686_28_gram2310_run32_eq)

def box27686_28_gram2310 : Tree 12 := .close 49 0x98b698a3a38296718261862186b996b8617596718621762161a5819382737692a62161a598a392a3a62192a0a9409840974061a59783a27321738073a653635284719731403184a0327087a38493a9835273a07391439043a3715371437170313270
private theorem box27686_28_gram2310_checked : box27686_28_gram2310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2308_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2310_run (by decide +kernel)

def box27686_28_gram2308 : Tree 12 := .split 21 0x6372705150313270984084938073507353714031984084a787a380a3a073914375a1a471a37143717031 3 7 (50360198565897) box27686_28_gram2309 box27686_28_gram2310
private theorem box27686_28_gram2308_checked : box27686_28_gram2308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2307_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2308_run box27686_28_gram2308_left_eq box27686_28_gram2308_right_eq box27686_28_gram2309_checked box27686_28_gram2310_checked

private def box27686_28_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2307_right.bind (run row27686Orientation.signs 14 0x87a1705181735073637253714031327087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2311_run0 : Option (Grid 12) := box27686_28_gram2311_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2311_run0_eq : (box27686_28_gram2307_right.bind (run row27686Orientation.signs 14 0x87a1705181735073637253714031327087a375a1a471a37143717031)) = box27686_28_gram2311_run0 := by decide +kernel

private theorem box27686_28_gram2311_run : box27686_28_gram2307_right.bind (run row27686Orientation.signs 14 0x87a1705181735073637253714031327087a375a1a471a37143717031) = box27686_28_gram2311_run0 :=
  box27686_28_gram2311_run0_eq

private def box27686_28_gram2311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2311_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2311_left : Option (Grid 12) := box27686_28_gram2311_leftRows.map Grid.ofRows
private theorem box27686_28_gram2311_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2311_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2311_left := by decide +kernel

private def box27686_28_gram2311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2311_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2311_right : Option (Grid 12) := box27686_28_gram2311_rightRows.map Grid.ofRows
private theorem box27686_28_gram2311_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2311_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2311_right := by decide +kernel

private def box27686_28_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2311_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984086b996b86175967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2312_run0 : Option (Grid 12) := box27686_28_gram2312_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2312_run0_eq : (box27686_28_gram2311_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984086b996b86175967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270)) = box27686_28_gram2312_run0 := by decide +kernel

private def box27686_28_gram2312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2312_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b898b66175967186217621984086b996b8617596718471))).map Grid.toRows)
private def box27686_28_gram2312_run32 : Option (Grid 12) := box27686_28_gram2312_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2312_run32_eq : (box27686_28_gram2312_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b898b66175967186217621984086b996b8617596718471)) = box27686_28_gram2312_run32 := by decide +kernel

private theorem box27686_28_gram2312_run : box27686_28_gram2311_left.bind (run row27686Orientation.signs 48 0x70627681608186b996b898b66175967186217621984086b996b86175967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270) = box27686_28_gram2312_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x70627681608186b996b898b66175967186217621984086b996b86175967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270 box27686_28_gram2312_run0_eq (box27686_28_gram2312_run32_eq)

def box27686_28_gram2312 : Tree 12 := .close 48 0x70627681608186b996b898b66175967186217621984086b996b86175967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270
private theorem box27686_28_gram2312_checked : box27686_28_gram2312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2311_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2312_run (by decide +kernel)

private def box27686_28_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2311_right.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073984387a18471973186217621914061a584939783827381732173a653765391439043635287a140313270984084a743a787a3527381738073a371537170313270))).map Grid.toRows)
private def box27686_28_gram2313_run0 : Option (Grid 12) := box27686_28_gram2313_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2313_run0_eq : (box27686_28_gram2311_right.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073984387a18471973186217621914061a584939783827381732173a653765391439043635287a140313270984084a743a787a3527381738073a371537170313270)) = box27686_28_gram2313_run0 := by decide +kernel

private def box27686_28_gram2313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2313_run0.bind (run row27686Orientation.signs 19 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073))).map Grid.toRows)
private def box27686_28_gram2313_run32 : Option (Grid 12) := box27686_28_gram2313_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2313_run32_eq : (box27686_28_gram2313_run0.bind (run row27686Orientation.signs 19 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073)) = box27686_28_gram2313_run32 := by decide +kernel

private theorem box27686_28_gram2313_run : box27686_28_gram2311_right.bind (run row27686Orientation.signs 51 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073984387a18471973186217621914061a584939783827381732173a653765391439043635287a140313270984084a743a787a3527381738073a371537170313270) = box27686_28_gram2313_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073984387a18471973186217621914061a584939783827381732173a653765391439043635287a140313270984084a743a787a3527381738073a371537170313270 box27686_28_gram2313_run0_eq (box27686_28_gram2313_run32_eq)

def box27686_28_gram2313 : Tree 12 := .close 51 0x10838173807281628732826186b996b898b66175967186217621984096b86175827381738073984387a18471973186217621914061a584939783827381732173a653765391439043635287a140313270984084a743a787a3527381738073a371537170313270
private theorem box27686_28_gram2313_checked : box27686_28_gram2313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2311_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2313_run (by decide +kernel)

def box27686_28_gram2311 : Tree 12 := .split 14 0x87a1705181735073637253714031327087a375a1a471a37143717031 3 7 (50360198565897) box27686_28_gram2312 box27686_28_gram2313
private theorem box27686_28_gram2311_checked : box27686_28_gram2311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2307_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2311_run box27686_28_gram2311_left_eq box27686_28_gram2311_right_eq box27686_28_gram2312_checked box27686_28_gram2313_checked

def box27686_28_gram2307 : Tree 12 := .split 4 0x43a787a1a471a371 1 7 (-62104447762052) box27686_28_gram2308 box27686_28_gram2311
private theorem box27686_28_gram2307_checked : box27686_28_gram2307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2306_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2307_run box27686_28_gram2307_left_eq box27686_28_gram2307_right_eq box27686_28_gram2308_checked box27686_28_gram2311_checked

private def box27686_28_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2306_right.bind (run row27686Orientation.signs 4 0x43a787a1a471a371))).map Grid.toRows)
private def box27686_28_gram2314_run0 : Option (Grid 12) := box27686_28_gram2314_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2314_run0_eq : (box27686_28_gram2306_right.bind (run row27686Orientation.signs 4 0x43a787a1a471a371)) = box27686_28_gram2314_run0 := by decide +kernel

private theorem box27686_28_gram2314_run : box27686_28_gram2306_right.bind (run row27686Orientation.signs 4 0x43a787a1a471a371) = box27686_28_gram2314_run0 :=
  box27686_28_gram2314_run0_eq

private def box27686_28_gram2314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2314_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2314_left : Option (Grid 12) := box27686_28_gram2314_leftRows.map Grid.ofRows
private theorem box27686_28_gram2314_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2314_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2314_left := by decide +kernel

private def box27686_28_gram2314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2314_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2314_right : Option (Grid 12) := box27686_28_gram2314_rightRows.map Grid.ofRows
private theorem box27686_28_gram2314_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2314_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2314_right := by decide +kernel

private def box27686_28_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2314_left.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_28_gram2315_run0 : Option (Grid 12) := box27686_28_gram2315_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2315_run0_eq : (box27686_28_gram2314_left.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_28_gram2315_run0 := by decide +kernel

private theorem box27686_28_gram2315_run : box27686_28_gram2314_left.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_28_gram2315_run0 :=
  box27686_28_gram2315_run0_eq

private def box27686_28_gram2315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2315_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2315_left : Option (Grid 12) := box27686_28_gram2315_leftRows.map Grid.ofRows
private theorem box27686_28_gram2315_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2315_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2315_left := by decide +kernel

private def box27686_28_gram2315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2315_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2315_right : Option (Grid 12) := box27686_28_gram2315_rightRows.map Grid.ofRows
private theorem box27686_28_gram2315_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2315_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2315_right := by decide +kernel

private def box27686_28_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2315_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731a6219740914061a5a2738273817321738073a6537653914390436352974140313270984084a743a787a380a35273a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2316_run0 : Option (Grid 12) := box27686_28_gram2316_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2316_run0_eq : (box27686_28_gram2315_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731a6219740914061a5a2738273817321738073a6537653914390436352974140313270984084a743a787a380a35273a073807391436372a3715371437170313270)) = box27686_28_gram2316_run0 := by decide +kernel

private def box27686_28_gram2316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2316_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731))).map Grid.toRows)
private def box27686_28_gram2316_run32 : Option (Grid 12) := box27686_28_gram2316_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2316_run32_eq : (box27686_28_gram2316_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731)) = box27686_28_gram2316_run32 := by decide +kernel

private def box27686_28_gram2316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2316_run32.bind (run row27686Orientation.signs 8 0x86b996b898b698738732967182618621))).map Grid.toRows)
private def box27686_28_gram2316_run64 : Option (Grid 12) := box27686_28_gram2316_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2316_run64_eq : (box27686_28_gram2316_run32.bind (run row27686Orientation.signs 8 0x86b996b898b698738732967182618621)) = box27686_28_gram2316_run64 := by decide +kernel

private theorem box27686_28_gram2316_run : box27686_28_gram2315_left.bind (run row27686Orientation.signs 72 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731a6219740914061a5a2738273817321738073a6537653914390436352974140313270984084a743a787a380a35273a073807391436372a3715371437170313270) = box27686_28_gram2316_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731a6219740914061a5a2738273817321738073a6537653914390436352974140313270984084a743a787a380a35273a073807391436372a3715371437170313270 box27686_28_gram2316_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731 box27686_28_gram2316_run32_eq (box27686_28_gram2316_run64_eq))

def box27686_28_gram2316 : Tree 12 := .close 72 0x86b996b898b69873873296718261862186b996b898b661a596718261a6218621762186b998b661a596718261a6218621762186b961a581739671a6217621984084a761a5a62161a5849387a182a19731a6219740914061a5a2738273817321738073a6537653914390436352974140313270984084a743a787a380a35273a073807391436372a3715371437170313270
private theorem box27686_28_gram2316_checked : box27686_28_gram2316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2315_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2316_run (by decide +kernel)

private def box27686_28_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2315_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5849376a287a182a1a62198409740914061a5a2738273817321738073a65391439043635297414031327084a743a787a3527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2317_run0 : Option (Grid 12) := box27686_28_gram2317_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2317_run0_eq : (box27686_28_gram2315_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5849376a287a182a1a62198409740914061a5a2738273817321738073a65391439043635297414031327084a743a787a3527391436372a3715371437170313270)) = box27686_28_gram2317_run0 := by decide +kernel

private def box27686_28_gram2317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2317_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5))).map Grid.toRows)
private def box27686_28_gram2317_run32 : Option (Grid 12) := box27686_28_gram2317_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2317_run32_eq : (box27686_28_gram2317_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5)) = box27686_28_gram2317_run32 := by decide +kernel

private def box27686_28_gram2317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2317_run32.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_28_gram2317_run64 : Option (Grid 12) := box27686_28_gram2317_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2317_run64_eq : (box27686_28_gram2317_run32.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_28_gram2317_run64 := by decide +kernel

private theorem box27686_28_gram2317_run : box27686_28_gram2315_right.bind (run row27686Orientation.signs 66 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5849376a287a182a1a62198409740914061a5a2738273817321738073a65391439043635297414031327084a743a787a3527391436372a3715371437170313270) = box27686_28_gram2317_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5849376a287a182a1a62198409740914061a5a2738273817321738073a65391439043635297414031327084a743a787a3527391436372a3715371437170313270 box27686_28_gram2317_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5 box27686_28_gram2317_run32_eq (box27686_28_gram2317_run64_eq))

def box27686_28_gram2317 : Tree 12 := .close 66 0x826186b996b898b661a59671a6218621762186b996b861a5819396718261a62186217621984086b961a5807387a196718471a621762161a581939873a621984084a761a5849376a287a182a1a62198409740914061a5a2738273817321738073a65391439043635297414031327084a743a787a3527391436372a3715371437170313270
private theorem box27686_28_gram2317_checked : box27686_28_gram2317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2315_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2317_run (by decide +kernel)

def box27686_28_gram2315 : Tree 12 := .split 3 0x75a1a4717031 3 7 (50360198565897) box27686_28_gram2316 box27686_28_gram2317
private theorem box27686_28_gram2315_checked : box27686_28_gram2315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2314_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2315_run box27686_28_gram2315_left_eq box27686_28_gram2315_right_eq box27686_28_gram2316_checked box27686_28_gram2317_checked

private def box27686_28_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2314_right.bind (run row27686Orientation.signs 7 0x52736372327075a1a47143717031))).map Grid.toRows)
private def box27686_28_gram2318_run0 : Option (Grid 12) := box27686_28_gram2318_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2318_run0_eq : (box27686_28_gram2314_right.bind (run row27686Orientation.signs 7 0x52736372327075a1a47143717031)) = box27686_28_gram2318_run0 := by decide +kernel

private theorem box27686_28_gram2318_run : box27686_28_gram2314_right.bind (run row27686Orientation.signs 7 0x52736372327075a1a47143717031) = box27686_28_gram2318_run0 :=
  box27686_28_gram2318_run0_eq

private def box27686_28_gram2318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2318_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2318_left : Option (Grid 12) := box27686_28_gram2318_leftRows.map Grid.ofRows
private theorem box27686_28_gram2318_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2318_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2318_left := by decide +kernel

private def box27686_28_gram2318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2318_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2318_right : Option (Grid 12) := box27686_28_gram2318_rightRows.map Grid.ofRows
private theorem box27686_28_gram2318_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2318_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2318_right := by decide +kernel

private def box27686_28_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2318_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270a94061a5a273a07350737051a621327021735073765391439043a0517051973150314031327043a761a587a3a2735073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2319_run0 : Option (Grid 12) := box27686_28_gram2319_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2319_run0_eq : (box27686_28_gram2318_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270a94061a5a273a07350737051a621327021735073765391439043a0517051973150314031327043a761a587a3a2735073a65391436352a3715371437170313270)) = box27686_28_gram2319_run0 := by decide +kernel

private def box27686_28_gram2319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2319_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270))).map Grid.toRows)
private def box27686_28_gram2319_run32 : Option (Grid 12) := box27686_28_gram2319_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2319_run32_eq : (box27686_28_gram2319_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270)) = box27686_28_gram2319_run32 := by decide +kernel

private theorem box27686_28_gram2319_run : box27686_28_gram2318_left.bind (run row27686Orientation.signs 45 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270a94061a5a273a07350737051a621327021735073765391439043a0517051973150314031327043a761a587a3a2735073a65391436352a3715371437170313270) = box27686_28_gram2319_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270a94061a5a273a07350737051a621327021735073765391439043a0517051973150314031327043a761a587a3a2735073a65391436352a3715371437170313270 box27686_28_gram2319_run0_eq (box27686_28_gram2319_run32_eq)

private def box27686_28_gram2319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2319_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2319_left : Option (Grid 12) := box27686_28_gram2319_leftRows.map Grid.ofRows
private theorem box27686_28_gram2319_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2319_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2319_left := by decide +kernel

private def box27686_28_gram2319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2319_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2319_right : Option (Grid 12) := box27686_28_gram2319_rightRows.map Grid.ofRows
private theorem box27686_28_gram2319_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2319_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2319_right := by decide +kernel

private def box27686_28_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2319_left.bind (run row27686Orientation.signs 30 0x409898b68073967184717051973186219840914086b984938273817396718471984084a761a587a380a3807387a175a182a1a471a371a051a6217621))).map Grid.toRows)
private def box27686_28_gram2320_run0 : Option (Grid 12) := box27686_28_gram2320_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2320_run0_eq : (box27686_28_gram2319_left.bind (run row27686Orientation.signs 30 0x409898b68073967184717051973186219840914086b984938273817396718471984084a761a587a380a3807387a175a182a1a471a371a051a6217621)) = box27686_28_gram2320_run0 := by decide +kernel

private theorem box27686_28_gram2320_run : box27686_28_gram2319_left.bind (run row27686Orientation.signs 30 0x409898b68073967184717051973186219840914086b984938273817396718471984084a761a587a380a3807387a175a182a1a471a371a051a6217621) = box27686_28_gram2320_run0 :=
  box27686_28_gram2320_run0_eq

def box27686_28_gram2320 : Tree 12 := .close 30 0x409898b68073967184717051973186219840914086b984938273817396718471984084a761a587a380a3807387a175a182a1a471a371a051a6217621
private theorem box27686_28_gram2320_checked : box27686_28_gram2320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2319_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2320_run (by decide +kernel)

private def box27686_28_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2319_right.bind (run row27686Orientation.signs 32 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a0738073914387a164a1967164715371705197314031a621762132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a154a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_28_gram2321_run0 : Option (Grid 12) := box27686_28_gram2321_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2321_run0_eq : (box27686_28_gram2319_right.bind (run row27686Orientation.signs 32 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a0738073914387a164a1967164715371705197314031a621762132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a154a182a1a471a371a051a621)) = box27686_28_gram2321_run0 := by decide +kernel

private def box27686_28_gram2321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2321_run0.bind (run row27686Orientation.signs 32 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a07380739143))).map Grid.toRows)
private def box27686_28_gram2321_run32 : Option (Grid 12) := box27686_28_gram2321_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2321_run32_eq : (box27686_28_gram2321_run0.bind (run row27686Orientation.signs 32 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a07380739143)) = box27686_28_gram2321_run32 := by decide +kernel

private def box27686_28_gram2321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2321_run32.bind (run row27686Orientation.signs 7 0x76327691768197617641649086b9))).map Grid.toRows)
private def box27686_28_gram2321_run64 : Option (Grid 12) := box27686_28_gram2321_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2321_run64_eq : (box27686_28_gram2321_run32.bind (run row27686Orientation.signs 7 0x76327691768197617641649086b9)) = box27686_28_gram2321_run64 := by decide +kernel

private theorem box27686_28_gram2321_run : box27686_28_gram2319_right.bind (run row27686Orientation.signs 71 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a0738073914387a164a1967164715371705197314031a621762132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a154a182a1a471a371a051a621) = box27686_28_gram2321_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a0738073914387a164a1967164715371705197314031a621762132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a154a182a1a471a371a051a621 box27686_28_gram2321_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a07380739143 box27686_28_gram2321_run32_eq (box27686_28_gram2321_run64_eq))

def box27686_28_gram2321 : Tree 12 := .close 71 0x76327691768197617641649086b963b996b8b39898b661a590a36072605296716471a051705197315031a62186217621a9409840914086b984a761a5647590a38273527381732173a0738073914387a164a1967164715371705197314031a621762132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a154a182a1a471a371a051a621
private theorem box27686_28_gram2321_checked : box27686_28_gram2321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2319_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2321_run (by decide +kernel)

def box27686_28_gram2319 : Tree 12 := .split 45 0x61a5a62161a5a62161a52173a621327061a5a2737051a6213270a94061a5a273a07350737051a621327021735073765391439043a0517051973150314031327043a761a587a3a2735073a65391436352a3715371437170313270 1 10 (135870877542342) box27686_28_gram2320 box27686_28_gram2321
private theorem box27686_28_gram2319_checked : box27686_28_gram2319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2318_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2319_run box27686_28_gram2319_left_eq box27686_28_gram2319_right_eq box27686_28_gram2320_checked box27686_28_gram2321_checked

private def box27686_28_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2318_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a58493a27382738173217387a19731a621327098402173807391439043705150314031327084a743a761a587a3a2735073a65376536352a371537170313270))).map Grid.toRows)
private def box27686_28_gram2322_run0 : Option (Grid 12) := box27686_28_gram2322_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2322_run0_eq : (box27686_28_gram2318_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a58493a27382738173217387a19731a621327098402173807391439043705150314031327084a743a761a587a3a2735073a65376536352a371537170313270)) = box27686_28_gram2322_run0 := by decide +kernel

private def box27686_28_gram2322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2322_run0.bind (run row27686Orientation.signs 8 0x61a5a62161a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_28_gram2322_run32 : Option (Grid 12) := box27686_28_gram2322_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2322_run32_eq : (box27686_28_gram2322_run0.bind (run row27686Orientation.signs 8 0x61a5a62161a5a62161a5a62161a5a621)) = box27686_28_gram2322_run32 := by decide +kernel

private theorem box27686_28_gram2322_run : box27686_28_gram2318_right.bind (run row27686Orientation.signs 40 0x61a5a62161a5a62161a5a62161a5a62161a58493a27382738173217387a19731a621327098402173807391439043705150314031327084a743a761a587a3a2735073a65376536352a371537170313270) = box27686_28_gram2322_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a62161a5a62161a5a62161a5a62161a58493a27382738173217387a19731a621327098402173807391439043705150314031327084a743a761a587a3a2735073a65376536352a371537170313270 box27686_28_gram2322_run0_eq (box27686_28_gram2322_run32_eq)

private def box27686_28_gram2322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2322_run32 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2322_left : Option (Grid 12) := box27686_28_gram2322_leftRows.map Grid.ofRows
private theorem box27686_28_gram2322_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2322_run32 0 0 1 10 (135870877542342) false = box27686_28_gram2322_left := by decide +kernel

private def box27686_28_gram2322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2322_run32 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2322_right : Option (Grid 12) := box27686_28_gram2322_rightRows.map Grid.ofRows
private theorem box27686_28_gram2322_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2322_run32 0 0 1 10 (135870877542342) true = box27686_28_gram2322_right := by decide +kernel

private def box27686_28_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2322_left.bind (run row27686Orientation.signs 31 0x218682a3a2738173a38287328261862186b996b898b661a58273817396718671a6217621984084a761a587a380a3a2738173a073807387a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2323_run0 : Option (Grid 12) := box27686_28_gram2323_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2323_run0_eq : (box27686_28_gram2322_left.bind (run row27686Orientation.signs 31 0x218682a3a2738173a38287328261862186b996b898b661a58273817396718671a6217621984084a761a587a380a3a2738173a073807387a1a471a371a621)) = box27686_28_gram2323_run0 := by decide +kernel

private theorem box27686_28_gram2323_run : box27686_28_gram2322_left.bind (run row27686Orientation.signs 31 0x218682a3a2738173a38287328261862186b996b898b661a58273817396718671a6217621984084a761a587a380a3a2738173a073807387a1a471a371a621) = box27686_28_gram2323_run0 :=
  box27686_28_gram2323_run0_eq

def box27686_28_gram2323 : Tree 12 := .close 31 0x218682a3a2738173a38287328261862186b996b898b661a58273817396718671a6217621984084a761a587a380a3a2738173a073807387a1a471a371a621
private theorem box27686_28_gram2323_checked : box27686_28_gram2323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2322_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2323_run (by decide +kernel)

private def box27686_28_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2322_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984086b998b661a582738173217380739143904387a19671847153714031a6218621762132a0984084a743a761a587a3a2738173a073807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_28_gram2324_run0 : Option (Grid 12) := box27686_28_gram2324_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2324_run0_eq : (box27686_28_gram2322_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984086b998b661a582738173217380739143904387a19671847153714031a6218621762132a0984084a743a761a587a3a2738173a073807387a175a182a1a471a371a051a621)) = box27686_28_gram2324_run0 := by decide +kernel

private def box27686_28_gram2324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2324_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b663759671973186217621984086b998b6))).map Grid.toRows)
private def box27686_28_gram2324_run32 : Option (Grid 12) := box27686_28_gram2324_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2324_run32_eq : (box27686_28_gram2324_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b663759671973186217621984086b998b6)) = box27686_28_gram2324_run32 := by decide +kernel

private theorem box27686_28_gram2324_run : box27686_28_gram2322_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b663759671973186217621984086b998b661a582738173217380739143904387a19671847153714031a6218621762132a0984084a743a761a587a3a2738173a073807387a175a182a1a471a371a051a621) = box27686_28_gram2324_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b663759671973186217621984086b998b661a582738173217380739143904387a19671847153714031a6218621762132a0984084a743a761a587a3a2738173a073807387a175a182a1a471a371a051a621 box27686_28_gram2324_run0_eq (box27686_28_gram2324_run32_eq)

def box27686_28_gram2324 : Tree 12 := .close 44 0x63b996b8b39898b663759671973186217621984086b998b661a582738173217380739143904387a19671847153714031a6218621762132a0984084a743a761a587a3a2738173a073807387a175a182a1a471a371a051a621
private theorem box27686_28_gram2324_checked : box27686_28_gram2324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2322_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2324_run (by decide +kernel)

def box27686_28_gram2322 : Tree 12 := .split 40 0x61a5a62161a5a62161a5a62161a5a62161a58493a27382738173217387a19731a621327098402173807391439043705150314031327084a743a761a587a3a2735073a65376536352a371537170313270 1 10 (135870877542342) box27686_28_gram2323 box27686_28_gram2324
private theorem box27686_28_gram2322_checked : box27686_28_gram2322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2318_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2322_run box27686_28_gram2322_left_eq box27686_28_gram2322_right_eq box27686_28_gram2323_checked box27686_28_gram2324_checked

def box27686_28_gram2318 : Tree 12 := .split 7 0x52736372327075a1a47143717031 3 7 (50360198565897) box27686_28_gram2319 box27686_28_gram2322
private theorem box27686_28_gram2318_checked : box27686_28_gram2318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2314_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2318_run box27686_28_gram2318_left_eq box27686_28_gram2318_right_eq box27686_28_gram2319_checked box27686_28_gram2322_checked

def box27686_28_gram2314 : Tree 12 := .split 4 0x43a787a1a471a371 1 7 (-62104447762052) box27686_28_gram2315 box27686_28_gram2318
private theorem box27686_28_gram2314_checked : box27686_28_gram2314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2306_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2314_run box27686_28_gram2314_left_eq box27686_28_gram2314_right_eq box27686_28_gram2315_checked box27686_28_gram2318_checked

def box27686_28_gram2306 : Tree 12 := .split 3 0x923032707031 1 10 (130234429369519) box27686_28_gram2307 box27686_28_gram2314
theorem box27686_28_gram2306_checked : box27686_28_gram2306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2305_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2306_run box27686_28_gram2306_left_eq box27686_28_gram2306_right_eq box27686_28_gram2307_checked box27686_28_gram2314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
