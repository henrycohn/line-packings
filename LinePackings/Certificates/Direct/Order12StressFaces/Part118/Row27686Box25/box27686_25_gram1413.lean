module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1395_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_25_gram1413_run0 : Option (Grid 12) := box27686_25_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1413_run0_eq : (box27686_25_gram1395_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_25_gram1413_run0 := by decide +kernel

private theorem box27686_25_gram1413_run : box27686_25_gram1395_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_25_gram1413_run0 :=
  box27686_25_gram1413_run0_eq

private def box27686_25_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1413_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1413_left : Option (Grid 12) := box27686_25_gram1413_leftRows.map Grid.ofRows
private theorem box27686_25_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1413_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1413_left := by decide +kernel

private def box27686_25_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1413_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1413_right : Option (Grid 12) := box27686_25_gram1413_rightRows.map Grid.ofRows
private theorem box27686_25_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1413_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1413_right := by decide +kernel

private def box27686_25_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1413_left.bind (run row27686Orientation.signs 5 0x4371403143a7a471a371))).map Grid.toRows)
private def box27686_25_gram1414_run0 : Option (Grid 12) := box27686_25_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1414_run0_eq : (box27686_25_gram1413_left.bind (run row27686Orientation.signs 5 0x4371403143a7a471a371)) = box27686_25_gram1414_run0 := by decide +kernel

private theorem box27686_25_gram1414_run : box27686_25_gram1413_left.bind (run row27686Orientation.signs 5 0x4371403143a7a471a371) = box27686_25_gram1414_run0 :=
  box27686_25_gram1414_run0_eq

private def box27686_25_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1414_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1414_left : Option (Grid 12) := box27686_25_gram1414_leftRows.map Grid.ofRows
private theorem box27686_25_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1414_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1414_left := by decide +kernel

private def box27686_25_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1414_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1414_right : Option (Grid 12) := box27686_25_gram1414_rightRows.map Grid.ofRows
private theorem box27686_25_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1414_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1414_right := by decide +kernel

private def box27686_25_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1414_left.bind (run row27686Orientation.signs 7 0x5471984084a7807387a175a1a471))).map Grid.toRows)
private def box27686_25_gram1415_run0 : Option (Grid 12) := box27686_25_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1415_run0_eq : (box27686_25_gram1414_left.bind (run row27686Orientation.signs 7 0x5471984084a7807387a175a1a471)) = box27686_25_gram1415_run0 := by decide +kernel

private theorem box27686_25_gram1415_run : box27686_25_gram1414_left.bind (run row27686Orientation.signs 7 0x5471984084a7807387a175a1a471) = box27686_25_gram1415_run0 :=
  box27686_25_gram1415_run0_eq

private def box27686_25_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1415_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1415_left : Option (Grid 12) := box27686_25_gram1415_leftRows.map Grid.ofRows
private theorem box27686_25_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1415_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1415_left := by decide +kernel

private def box27686_25_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1415_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1415_right : Option (Grid 12) := box27686_25_gram1415_rightRows.map Grid.ofRows
private theorem box27686_25_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1415_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1415_right := by decide +kernel

private def box27686_25_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1415_left.bind (run row27686Orientation.signs 25 0x862161a58273a653635287a1819352732173914363725341403184a0327098408493a073807376536372a371537143717031))).map Grid.toRows)
private def box27686_25_gram1416_run0 : Option (Grid 12) := box27686_25_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1416_run0_eq : (box27686_25_gram1415_left.bind (run row27686Orientation.signs 25 0x862161a58273a653635287a1819352732173914363725341403184a0327098408493a073807376536372a371537143717031)) = box27686_25_gram1416_run0 := by decide +kernel

private theorem box27686_25_gram1416_run : box27686_25_gram1415_left.bind (run row27686Orientation.signs 25 0x862161a58273a653635287a1819352732173914363725341403184a0327098408493a073807376536372a371537143717031) = box27686_25_gram1416_run0 :=
  box27686_25_gram1416_run0_eq

private def box27686_25_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1416_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1416_left : Option (Grid 12) := box27686_25_gram1416_leftRows.map Grid.ofRows
private theorem box27686_25_gram1416_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1416_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1416_left := by decide +kernel

private def box27686_25_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1416_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1416_right : Option (Grid 12) := box27686_25_gram1416_rightRows.map Grid.ofRows
private theorem box27686_25_gram1416_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1416_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1416_right := by decide +kernel

private def box27686_25_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1416_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a1967195718571537195419731762184a096b861a581932173a0738073a653765398439143635287a175a1a47184715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1417_run0 : Option (Grid 12) := box27686_25_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1417_run0_eq : (box27686_25_gram1416_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a1967195718571537195419731762184a096b861a581932173a0738073a653765398439143635287a175a1a47184715471a371537143717031)) = box27686_25_gram1417_run0 := by decide +kernel

private def box27686_25_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1417_run0.bind (run row27686Orientation.signs 3 0x98b696758675))).map Grid.toRows)
private def box27686_25_gram1417_run32 : Option (Grid 12) := box27686_25_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1417_run32_eq : (box27686_25_gram1417_run0.bind (run row27686Orientation.signs 3 0x98b696758675)) = box27686_25_gram1417_run32 := by decide +kernel

private theorem box27686_25_gram1417_run : box27686_25_gram1416_left.bind (run row27686Orientation.signs 35 0x98b69675867597838573984387a1967195718571537195419731762184a096b861a581932173a0738073a653765398439143635287a175a1a47184715471a371537143717031) = box27686_25_gram1417_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69675867597838573984387a1967195718571537195419731762184a096b861a581932173a0738073a653765398439143635287a175a1a47184715471a371537143717031 box27686_25_gram1417_run0_eq (box27686_25_gram1417_run32_eq)

def box27686_25_gram1417 : Tree 12 := .close 35 0x98b69675867597838573984387a1967195718571537195419731762184a096b861a581932173a0738073a653765398439143635287a175a1a47184715471a371537143717031
private theorem box27686_25_gram1417_checked : box27686_25_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1416_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1417_run (by decide +kernel)

private def box27686_25_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1416_right.bind (run row27686Orientation.signs 29 0x86b996b898b6967586759783984387a1967185718471954185419731762161a587a3849381932173a65376539143635275a15471a37153714371))).map Grid.toRows)
private def box27686_25_gram1418_run0 : Option (Grid 12) := box27686_25_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1418_run0_eq : (box27686_25_gram1416_right.bind (run row27686Orientation.signs 29 0x86b996b898b6967586759783984387a1967185718471954185419731762161a587a3849381932173a65376539143635275a15471a37153714371)) = box27686_25_gram1418_run0 := by decide +kernel

private theorem box27686_25_gram1418_run : box27686_25_gram1416_right.bind (run row27686Orientation.signs 29 0x86b996b898b6967586759783984387a1967185718471954185419731762161a587a3849381932173a65376539143635275a15471a37153714371) = box27686_25_gram1418_run0 :=
  box27686_25_gram1418_run0_eq

def box27686_25_gram1418 : Tree 12 := .close 29 0x86b996b898b6967586759783984387a1967185718471954185419731762161a587a3849381932173a65376539143635275a15471a37153714371
private theorem box27686_25_gram1418_checked : box27686_25_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1416_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1418_run (by decide +kernel)

def box27686_25_gram1416 : Tree 12 := .split 25 0x862161a58273a653635287a1819352732173914363725341403184a0327098408493a073807376536372a371537143717031 1 7 (-44146443623975) box27686_25_gram1417 box27686_25_gram1418
private theorem box27686_25_gram1416_checked : box27686_25_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1415_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1416_run box27686_25_gram1416_left_eq box27686_25_gram1416_right_eq box27686_25_gram1417_checked box27686_25_gram1418_checked

private def box27686_25_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1415_right.bind (run row27686Orientation.signs 12 0x637298408193403132709840807376539143637243717031))).map Grid.toRows)
private def box27686_25_gram1419_run0 : Option (Grid 12) := box27686_25_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1419_run0_eq : (box27686_25_gram1415_right.bind (run row27686Orientation.signs 12 0x637298408193403132709840807376539143637243717031)) = box27686_25_gram1419_run0 := by decide +kernel

private theorem box27686_25_gram1419_run : box27686_25_gram1415_right.bind (run row27686Orientation.signs 12 0x637298408193403132709840807376539143637243717031) = box27686_25_gram1419_run0 :=
  box27686_25_gram1419_run0_eq

private def box27686_25_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1419_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1419_left : Option (Grid 12) := box27686_25_gram1419_leftRows.map Grid.ofRows
private theorem box27686_25_gram1419_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1419_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1419_left := by decide +kernel

private def box27686_25_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1419_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1419_right : Option (Grid 12) := box27686_25_gram1419_rightRows.map Grid.ofRows
private theorem box27686_25_gram1419_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1419_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1419_right := by decide +kernel

private def box27686_25_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1419_left.bind (run row27686Orientation.signs 32 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a195718571537195419731403184a092a03270a94042a784938193a9839783a27352734273a073807391439043607287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1420_run0 : Option (Grid 12) := box27686_25_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1420_run0_eq : (box27686_25_gram1419_left.bind (run row27686Orientation.signs 32 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a195718571537195419731403184a092a03270a94042a784938193a9839783a27352734273a073807391439043607287a175a1a4715471a3716371537143717031)) = box27686_25_gram1420_run0 := by decide +kernel

private def box27686_25_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1420_run0.bind (run row27686Orientation.signs 24 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a1))).map Grid.toRows)
private def box27686_25_gram1420_run32 : Option (Grid 12) := box27686_25_gram1420_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1420_run32_eq : (box27686_25_gram1420_run0.bind (run row27686Orientation.signs 24 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a1)) = box27686_25_gram1420_run32 := by decide +kernel

private theorem box27686_25_gram1420_run : box27686_25_gram1419_left.bind (run row27686Orientation.signs 56 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a195718571537195419731403184a092a03270a94042a784938193a9839783a27352734273a073807391439043607287a175a1a4715471a3716371537143717031) = box27686_25_gram1420_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a195718571537195419731403184a092a03270a94042a784938193a9839783a27352734273a073807391439043607287a175a1a4715471a3716371537143717031 box27686_25_gram1420_run0_eq (box27686_25_gram1420_run32_eq)

def box27686_25_gram1420 : Tree 12 := .close 56 0x84626471826186217621648086b960a996b896a564a561a5a68586738573827321738073a653984376929672635287a195718571537195419731403184a092a03270a94042a784938193a9839783a27352734273a073807391439043607287a175a1a4715471a3716371537143717031
private theorem box27686_25_gram1420_checked : box27686_25_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1419_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1420_run (by decide +kernel)

private def box27686_25_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1419_right.bind (run row27686Orientation.signs 32 0x98b6967586759783984385719541762184a096b861a5867321738073a65376539843635287a1403184a0327081935273a073914375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram1421_run0 : Option (Grid 12) := box27686_25_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1421_run0_eq : (box27686_25_gram1419_right.bind (run row27686Orientation.signs 32 0x98b6967586759783984385719541762184a096b861a5867321738073a65376539843635287a1403184a0327081935273a073914375a1a4715471a3716371537143717031)) = box27686_25_gram1421_run0 := by decide +kernel

private def box27686_25_gram1421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1421_run0.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_25_gram1421_run32 : Option (Grid 12) := box27686_25_gram1421_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1421_run32_eq : (box27686_25_gram1421_run0.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_25_gram1421_run32 := by decide +kernel

private theorem box27686_25_gram1421_run : box27686_25_gram1419_right.bind (run row27686Orientation.signs 34 0x98b6967586759783984385719541762184a096b861a5867321738073a65376539843635287a1403184a0327081935273a073914375a1a4715471a3716371537143717031) = box27686_25_gram1421_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b6967586759783984385719541762184a096b861a5867321738073a65376539843635287a1403184a0327081935273a073914375a1a4715471a3716371537143717031 box27686_25_gram1421_run0_eq (box27686_25_gram1421_run32_eq)

def box27686_25_gram1421 : Tree 12 := .close 34 0x98b6967586759783984385719541762184a096b861a5867321738073a65376539843635287a1403184a0327081935273a073914375a1a4715471a3716371537143717031
private theorem box27686_25_gram1421_checked : box27686_25_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1419_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1421_run (by decide +kernel)

def box27686_25_gram1419 : Tree 12 := .split 12 0x637298408193403132709840807376539143637243717031 1 7 (-44146443623975) box27686_25_gram1420 box27686_25_gram1421
private theorem box27686_25_gram1419_checked : box27686_25_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1415_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1419_run box27686_25_gram1419_left_eq box27686_25_gram1419_right_eq box27686_25_gram1420_checked box27686_25_gram1421_checked

def box27686_25_gram1415 : Tree 12 := .split 7 0x5471984084a7807387a175a1a471 3 7 (84620895400745) box27686_25_gram1416 box27686_25_gram1419
private theorem box27686_25_gram1415_checked : box27686_25_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1414_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1415_run box27686_25_gram1415_left_eq box27686_25_gram1415_right_eq box27686_25_gram1416_checked box27686_25_gram1419_checked

private def box27686_25_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1414_right.bind (run row27686Orientation.signs 4 0x403187a375a1a471))).map Grid.toRows)
private def box27686_25_gram1422_run0 : Option (Grid 12) := box27686_25_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1422_run0_eq : (box27686_25_gram1414_right.bind (run row27686Orientation.signs 4 0x403187a375a1a471)) = box27686_25_gram1422_run0 := by decide +kernel

private theorem box27686_25_gram1422_run : box27686_25_gram1414_right.bind (run row27686Orientation.signs 4 0x403187a375a1a471) = box27686_25_gram1422_run0 :=
  box27686_25_gram1422_run0_eq

private def box27686_25_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1422_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1422_left : Option (Grid 12) := box27686_25_gram1422_leftRows.map Grid.ofRows
private theorem box27686_25_gram1422_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1422_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1422_left := by decide +kernel

private def box27686_25_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1422_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1422_right : Option (Grid 12) := box27686_25_gram1422_rightRows.map Grid.ofRows
private theorem box27686_25_gram1422_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1422_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1422_right := by decide +kernel

private def box27686_25_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1422_left.bind (run row27686Orientation.signs 28 0x862184a061a5a6536352819382735273217380739143637284a1403198a03270a94043a787a3a073807376536372a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1423_run0 : Option (Grid 12) := box27686_25_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1423_run0_eq : (box27686_25_gram1422_left.bind (run row27686Orientation.signs 28 0x862184a061a5a6536352819382735273217380739143637284a1403198a03270a94043a787a3a073807376536372a072a371537143717031)) = box27686_25_gram1423_run0 := by decide +kernel

private theorem box27686_25_gram1423_run : box27686_25_gram1422_left.bind (run row27686Orientation.signs 28 0x862184a061a5a6536352819382735273217380739143637284a1403198a03270a94043a787a3a073807376536372a072a371537143717031) = box27686_25_gram1423_run0 :=
  box27686_25_gram1423_run0_eq

private def box27686_25_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1423_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1423_left : Option (Grid 12) := box27686_25_gram1423_leftRows.map Grid.ofRows
private theorem box27686_25_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1423_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1423_left := by decide +kernel

private def box27686_25_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1423_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1423_right : Option (Grid 12) := box27686_25_gram1423_rightRows.map Grid.ofRows
private theorem box27686_25_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1423_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1423_right := by decide +kernel

private def box27686_25_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1423_left.bind (run row27686Orientation.signs 32 0x409898b696758675978380739843904387a19571857184719541854197314031762196b861a587a3849381932173a653765398439143635275a184715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1424_run0 : Option (Grid 12) := box27686_25_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1424_run0_eq : (box27686_25_gram1423_left.bind (run row27686Orientation.signs 32 0x409898b696758675978380739843904387a19571857184719541854197314031762196b861a587a3849381932173a653765398439143635275a184715471a371537143717031)) = box27686_25_gram1424_run0 := by decide +kernel

private def box27686_25_gram1424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1424_run0.bind (run row27686Orientation.signs 3 0x409898b69675))).map Grid.toRows)
private def box27686_25_gram1424_run32 : Option (Grid 12) := box27686_25_gram1424_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1424_run32_eq : (box27686_25_gram1424_run0.bind (run row27686Orientation.signs 3 0x409898b69675)) = box27686_25_gram1424_run32 := by decide +kernel

private theorem box27686_25_gram1424_run : box27686_25_gram1423_left.bind (run row27686Orientation.signs 35 0x409898b696758675978380739843904387a19571857184719541854197314031762196b861a587a3849381932173a653765398439143635275a184715471a371537143717031) = box27686_25_gram1424_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b696758675978380739843904387a19571857184719541854197314031762196b861a587a3849381932173a653765398439143635275a184715471a371537143717031 box27686_25_gram1424_run0_eq (box27686_25_gram1424_run32_eq)

def box27686_25_gram1424 : Tree 12 := .close 35 0x409898b696758675978380739843904387a19571857184719541854197314031762196b861a587a3849381932173a653765398439143635275a184715471a371537143717031
private theorem box27686_25_gram1424_checked : box27686_25_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1423_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1424_run (by decide +kernel)

private def box27686_25_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1423_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a385739843537195419731762184a0a94061a587a32173a073a653765391439043a072635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1425_run0 : Option (Grid 12) := box27686_25_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1425_run0_eq : (box27686_25_gram1423_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a385739843537195419731762184a0a94061a587a32173a073a653765391439043a072635287a175a1a4715471a371537143717031)) = box27686_25_gram1425_run0 := by decide +kernel

private theorem box27686_25_gram1425_run : box27686_25_gram1423_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a385739843537195419731762184a0a94061a587a32173a073a653765391439043a072635287a175a1a4715471a371537143717031) = box27686_25_gram1425_run0 :=
  box27686_25_gram1425_run0_eq

def box27686_25_gram1425 : Tree 12 := .close 32 0x86b996b898b69675867598a385739843537195419731762184a0a94061a587a32173a073a653765391439043a072635287a175a1a4715471a371537143717031
private theorem box27686_25_gram1425_checked : box27686_25_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1423_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1425_run (by decide +kernel)

def box27686_25_gram1423 : Tree 12 := .split 28 0x862184a061a5a6536352819382735273217380739143637284a1403198a03270a94043a787a3a073807376536372a072a371537143717031 1 7 (-44146443623975) box27686_25_gram1424 box27686_25_gram1425
private theorem box27686_25_gram1423_checked : box27686_25_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1422_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1423_run box27686_25_gram1423_left_eq box27686_25_gram1423_right_eq box27686_25_gram1424_checked box27686_25_gram1425_checked

private def box27686_25_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1422_right.bind (run row27686Orientation.signs 10 0x637298a03270a940a073807376536372a3717031))).map Grid.toRows)
private def box27686_25_gram1426_run0 : Option (Grid 12) := box27686_25_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1426_run0_eq : (box27686_25_gram1422_right.bind (run row27686Orientation.signs 10 0x637298a03270a940a073807376536372a3717031)) = box27686_25_gram1426_run0 := by decide +kernel

private theorem box27686_25_gram1426_run : box27686_25_gram1422_right.bind (run row27686Orientation.signs 10 0x637298a03270a940a073807376536372a3717031) = box27686_25_gram1426_run0 :=
  box27686_25_gram1426_run0_eq

private def box27686_25_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1426_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1426_left : Option (Grid 12) := box27686_25_gram1426_leftRows.map Grid.ofRows
private theorem box27686_25_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1426_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1426_left := by decide +kernel

private def box27686_25_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1426_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1426_right : Option (Grid 12) := box27686_25_gram1426_rightRows.map Grid.ofRows
private theorem box27686_25_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1426_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1426_right := by decide +kernel

private def box27686_25_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1426_left.bind (run row27686Orientation.signs 32 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391437692635287a15471537192a032a03270a94043a78193a9839783a2735273a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1427_run0 : Option (Grid 12) := box27686_25_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1427_run0_eq : (box27686_25_gram1426_left.bind (run row27686Orientation.signs 32 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391437692635287a15471537192a032a03270a94043a78193a9839783a2735273a0739143a07275a1a471a371537143717031)) = box27686_25_gram1427_run0 := by decide +kernel

private def box27686_25_gram1427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1427_run0.bind (run row27686Orientation.signs 13 0x98b6967586759783984387a18671957185719541854197317621))).map Grid.toRows)
private def box27686_25_gram1427_run32 : Option (Grid 12) := box27686_25_gram1427_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1427_run32_eq : (box27686_25_gram1427_run0.bind (run row27686Orientation.signs 13 0x98b6967586759783984387a18671957185719541854197317621)) = box27686_25_gram1427_run32 := by decide +kernel

private theorem box27686_25_gram1427_run : box27686_25_gram1426_left.bind (run row27686Orientation.signs 45 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391437692635287a15471537192a032a03270a94043a78193a9839783a2735273a0739143a07275a1a471a371537143717031) = box27686_25_gram1427_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391437692635287a15471537192a032a03270a94043a78193a9839783a2735273a0739143a07275a1a471a371537143717031 box27686_25_gram1427_run0_eq (box27686_25_gram1427_run32_eq)

def box27686_25_gram1427 : Tree 12 := .close 45 0x98b6967586759783984387a1867195718571954185419731762184a061a58493819321738073a65391437692635287a15471537192a032a03270a94043a78193a9839783a2735273a0739143a07275a1a471a371537143717031
private theorem box27686_25_gram1427_checked : box27686_25_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1426_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1427_run (by decide +kernel)

private def box27686_25_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1426_right.bind (run row27686Orientation.signs 32 0x409898b696759843867195419731762184a096b886a561a598a38193857321738073a653984391437692635254715371403184a092a03270a94087a38493a2735273a073a07275a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_25_gram1428_run0 : Option (Grid 12) := box27686_25_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1428_run0_eq : (box27686_25_gram1426_right.bind (run row27686Orientation.signs 32 0x409898b696759843867195419731762184a096b886a561a598a38193857321738073a653984391437692635254715371403184a092a03270a94087a38493a2735273a073a07275a1a471a3715371437197317031)) = box27686_25_gram1428_run0 := by decide +kernel

private def box27686_25_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1428_run0.bind (run row27686Orientation.signs 10 0x409898b696759843867195419731762184a096b8))).map Grid.toRows)
private def box27686_25_gram1428_run32 : Option (Grid 12) := box27686_25_gram1428_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1428_run32_eq : (box27686_25_gram1428_run0.bind (run row27686Orientation.signs 10 0x409898b696759843867195419731762184a096b8)) = box27686_25_gram1428_run32 := by decide +kernel

private theorem box27686_25_gram1428_run : box27686_25_gram1426_right.bind (run row27686Orientation.signs 42 0x409898b696759843867195419731762184a096b886a561a598a38193857321738073a653984391437692635254715371403184a092a03270a94087a38493a2735273a073a07275a1a471a3715371437197317031) = box27686_25_gram1428_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b696759843867195419731762184a096b886a561a598a38193857321738073a653984391437692635254715371403184a092a03270a94087a38493a2735273a073a07275a1a471a3715371437197317031 box27686_25_gram1428_run0_eq (box27686_25_gram1428_run32_eq)

def box27686_25_gram1428 : Tree 12 := .close 42 0x409898b696759843867195419731762184a096b886a561a598a38193857321738073a653984391437692635254715371403184a092a03270a94087a38493a2735273a073a07275a1a471a3715371437197317031
private theorem box27686_25_gram1428_checked : box27686_25_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1426_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1428_run (by decide +kernel)

def box27686_25_gram1426 : Tree 12 := .split 10 0x637298a03270a940a073807376536372a3717031 1 7 (-44146443623975) box27686_25_gram1427 box27686_25_gram1428
private theorem box27686_25_gram1426_checked : box27686_25_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1422_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1426_run box27686_25_gram1426_left_eq box27686_25_gram1426_right_eq box27686_25_gram1427_checked box27686_25_gram1428_checked

def box27686_25_gram1422 : Tree 12 := .split 4 0x403187a375a1a471 3 7 (84620895400745) box27686_25_gram1423 box27686_25_gram1426
private theorem box27686_25_gram1422_checked : box27686_25_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1414_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1422_run box27686_25_gram1422_left_eq box27686_25_gram1422_right_eq box27686_25_gram1423_checked box27686_25_gram1426_checked

def box27686_25_gram1414 : Tree 12 := .split 5 0x4371403143a7a471a371 1 10 (106521794291261) box27686_25_gram1415 box27686_25_gram1422
private theorem box27686_25_gram1414_checked : box27686_25_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1413_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1414_run box27686_25_gram1414_left_eq box27686_25_gram1414_right_eq box27686_25_gram1415_checked box27686_25_gram1422_checked

private def box27686_25_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1413_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_25_gram1429_run0 : Option (Grid 12) := box27686_25_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1429_run0_eq : (box27686_25_gram1413_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram1429_run0 := by decide +kernel

private theorem box27686_25_gram1429_run : box27686_25_gram1413_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram1429_run0 :=
  box27686_25_gram1429_run0_eq

private def box27686_25_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1429_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1429_left : Option (Grid 12) := box27686_25_gram1429_leftRows.map Grid.ofRows
private theorem box27686_25_gram1429_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1429_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1429_left := by decide +kernel

private def box27686_25_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1429_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1429_right : Option (Grid 12) := box27686_25_gram1429_rightRows.map Grid.ofRows
private theorem box27686_25_gram1429_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1429_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1429_right := by decide +kernel

private def box27686_25_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1429_left.bind (run row27686Orientation.signs 6 0x8173547187a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram1430_run0 : Option (Grid 12) := box27686_25_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1430_run0_eq : (box27686_25_gram1429_left.bind (run row27686Orientation.signs 6 0x8173547187a175a154a1a471)) = box27686_25_gram1430_run0 := by decide +kernel

private theorem box27686_25_gram1430_run : box27686_25_gram1429_left.bind (run row27686Orientation.signs 6 0x8173547187a175a154a1a471) = box27686_25_gram1430_run0 :=
  box27686_25_gram1430_run0_eq

private def box27686_25_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1430_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1430_left : Option (Grid 12) := box27686_25_gram1430_leftRows.map Grid.ofRows
private theorem box27686_25_gram1430_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1430_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1430_left := by decide +kernel

private def box27686_25_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1430_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1430_right : Option (Grid 12) := box27686_25_gram1430_rightRows.map Grid.ofRows
private theorem box27686_25_gram1430_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1430_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1430_right := by decide +kernel

private def box27686_25_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1430_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270))).map Grid.toRows)
private def box27686_25_gram1431_run0 : Option (Grid 12) := box27686_25_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1431_run0_eq : (box27686_25_gram1430_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270)) = box27686_25_gram1431_run0 := by decide +kernel

private def box27686_25_gram1431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1431_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b861759783))).map Grid.toRows)
private def box27686_25_gram1431_run32 : Option (Grid 12) := box27686_25_gram1431_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1431_run32_eq : (box27686_25_gram1431_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b861759783)) = box27686_25_gram1431_run32 := by decide +kernel

private def box27686_25_gram1431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1431_run32.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b8))).map Grid.toRows)
private def box27686_25_gram1431_run64 : Option (Grid 12) := box27686_25_gram1431_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1431_run64_eq : (box27686_25_gram1431_run32.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b8)) = box27686_25_gram1431_run64 := by decide +kernel

private theorem box27686_25_gram1431_run : box27686_25_gram1430_left.bind (run row27686Orientation.signs 82 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270) = box27686_25_gram1431_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270 box27686_25_gram1431_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b861759783 box27686_25_gram1431_run32_eq (box27686_25_gram1431_run64_eq))

def box27686_25_gram1431 : Tree 12 := .close 82 0x70627681608186b996b898b69671918086b996b898b66175978396718671762186b996b898b661759783967186717621983096b898b6617597838173807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270
private theorem box27686_25_gram1431_checked : box27686_25_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1430_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1431_run (by decide +kernel)

private def box27686_25_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1430_right.bind (run row27686Orientation.signs 28 0x807387a184a08490983061a581738073a6537653635287a15273817321736372405150313270a073507376536372a072a371537170313270))).map Grid.toRows)
private def box27686_25_gram1432_run0 : Option (Grid 12) := box27686_25_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1432_run0_eq : (box27686_25_gram1430_right.bind (run row27686Orientation.signs 28 0x807387a184a08490983061a581738073a6537653635287a15273817321736372405150313270a073507376536372a072a371537170313270)) = box27686_25_gram1432_run0 := by decide +kernel

private theorem box27686_25_gram1432_run : box27686_25_gram1430_right.bind (run row27686Orientation.signs 28 0x807387a184a08490983061a581738073a6537653635287a15273817321736372405150313270a073507376536372a072a371537170313270) = box27686_25_gram1432_run0 :=
  box27686_25_gram1432_run0_eq

private def box27686_25_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1432_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1432_left : Option (Grid 12) := box27686_25_gram1432_leftRows.map Grid.ofRows
private theorem box27686_25_gram1432_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1432_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1432_left := by decide +kernel

private def box27686_25_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1432_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1432_right : Option (Grid 12) := box27686_25_gram1432_rightRows.map Grid.ofRows
private theorem box27686_25_gram1432_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1432_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1432_right := by decide +kernel

private def box27686_25_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1432_left.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978386738573827381732173984395435471537143719541762184a03270983043a761a587a32173a0738073a653a072635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_25_gram1433_run0 : Option (Grid 12) := box27686_25_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1433_run0_eq : (box27686_25_gram1432_left.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978386738573827381732173984395435471537143719541762184a03270983043a761a587a32173a0738073a653a072635275a1a471a371637153717031)) = box27686_25_gram1433_run0 := by decide +kernel

private def box27686_25_gram1433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1433_run0.bind (run row27686Orientation.signs 5 0x826186b996b896758675))).map Grid.toRows)
private def box27686_25_gram1433_run32 : Option (Grid 12) := box27686_25_gram1433_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1433_run32_eq : (box27686_25_gram1433_run0.bind (run row27686Orientation.signs 5 0x826186b996b896758675)) = box27686_25_gram1433_run32 := by decide +kernel

private theorem box27686_25_gram1433_run : box27686_25_gram1432_left.bind (run row27686Orientation.signs 37 0x826186b996b8967586756175978386738573827381732173984395435471537143719541762184a03270983043a761a587a32173a0738073a653a072635275a1a471a371637153717031) = box27686_25_gram1433_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b8967586756175978386738573827381732173984395435471537143719541762184a03270983043a761a587a32173a0738073a653a072635275a1a471a371637153717031 box27686_25_gram1433_run0_eq (box27686_25_gram1433_run32_eq)

def box27686_25_gram1433 : Tree 12 := .close 37 0x826186b996b8967586756175978386738573827381732173984395435471537143719541762184a03270983043a761a587a32173a0738073a653a072635275a1a471a371637153717031
private theorem box27686_25_gram1433_checked : box27686_25_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1432_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1433_run (by decide +kernel)

private def box27686_25_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1432_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675617597838173807397538671537195417621984096b88675617587a386738573817321738073914387a175a184a1a4715471a371637153714371703176219840))).map Grid.toRows)
private def box27686_25_gram1434_run0 : Option (Grid 12) := box27686_25_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1434_run0_eq : (box27686_25_gram1432_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675617597838173807397538671537195417621984096b88675617587a386738573817321738073914387a175a184a1a4715471a371637153714371703176219840)) = box27686_25_gram1434_run0 := by decide +kernel

private def box27686_25_gram1434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1434_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b898b69675))).map Grid.toRows)
private def box27686_25_gram1434_run32 : Option (Grid 12) := box27686_25_gram1434_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1434_run32_eq : (box27686_25_gram1434_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b898b69675)) = box27686_25_gram1434_run32 := by decide +kernel

private theorem box27686_25_gram1434_run : box27686_25_gram1432_right.bind (run row27686Orientation.signs 39 0x70627681608186b996b898b69675617597838173807397538671537195417621984096b88675617587a386738573817321738073914387a175a184a1a4715471a371637153714371703176219840) = box27686_25_gram1434_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70627681608186b996b898b69675617597838173807397538671537195417621984096b88675617587a386738573817321738073914387a175a184a1a4715471a371637153714371703176219840 box27686_25_gram1434_run0_eq (box27686_25_gram1434_run32_eq)

def box27686_25_gram1434 : Tree 12 := .close 39 0x70627681608186b996b898b69675617597838173807397538671537195417621984096b88675617587a386738573817321738073914387a175a184a1a4715471a371637153714371703176219840
private theorem box27686_25_gram1434_checked : box27686_25_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1432_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1434_run (by decide +kernel)

def box27686_25_gram1432 : Tree 12 := .split 28 0x807387a184a08490983061a581738073a6537653635287a15273817321736372405150313270a073507376536372a072a371537170313270 1 7 (-32805470775377) box27686_25_gram1433 box27686_25_gram1434
private theorem box27686_25_gram1432_checked : box27686_25_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1430_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1432_run box27686_25_gram1432_left_eq box27686_25_gram1432_right_eq box27686_25_gram1433_checked box27686_25_gram1434_checked

def box27686_25_gram1430 : Tree 12 := .split 6 0x8173547187a175a154a1a471 3 7 (84620895400745) box27686_25_gram1431 box27686_25_gram1432
private theorem box27686_25_gram1430_checked : box27686_25_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1429_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1430_run box27686_25_gram1430_left_eq box27686_25_gram1430_right_eq box27686_25_gram1431_checked box27686_25_gram1432_checked

private def box27686_25_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1429_right.bind (run row27686Orientation.signs 4 0x547175a154a1a471))).map Grid.toRows)
private def box27686_25_gram1435_run0 : Option (Grid 12) := box27686_25_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1435_run0_eq : (box27686_25_gram1429_right.bind (run row27686Orientation.signs 4 0x547175a154a1a471)) = box27686_25_gram1435_run0 := by decide +kernel

private theorem box27686_25_gram1435_run : box27686_25_gram1429_right.bind (run row27686Orientation.signs 4 0x547175a154a1a471) = box27686_25_gram1435_run0 :=
  box27686_25_gram1435_run0_eq

private def box27686_25_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1435_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1435_left : Option (Grid 12) := box27686_25_gram1435_leftRows.map Grid.ofRows
private theorem box27686_25_gram1435_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1435_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1435_left := by decide +kernel

private def box27686_25_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1435_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1435_right : Option (Grid 12) := box27686_25_gram1435_rightRows.map Grid.ofRows
private theorem box27686_25_gram1435_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1435_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1435_right := by decide +kernel

private def box27686_25_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1435_left.bind (run row27686Orientation.signs 32 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b861758273867176219840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_25_gram1436_run0 : Option (Grid 12) := box27686_25_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1436_run0_eq : (box27686_25_gram1435_left.bind (run row27686Orientation.signs 32 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b861758273867176219840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270)) = box27686_25_gram1436_run0 := by decide +kernel

private def box27686_25_gram1436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1436_run0.bind (run row27686Orientation.signs 32 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b86175827386717621984061758173))).map Grid.toRows)
private def box27686_25_gram1436_run32 : Option (Grid 12) := box27686_25_gram1436_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1436_run32_eq : (box27686_25_gram1436_run0.bind (run row27686Orientation.signs 32 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b86175827386717621984061758173)) = box27686_25_gram1436_run32 := by decide +kernel

private def box27686_25_gram1436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1436_run32.bind (run row27686Orientation.signs 17 0x608280726072706276816081826186b996b898b69671867186b996b898b697839671))).map Grid.toRows)
private def box27686_25_gram1436_run64 : Option (Grid 12) := box27686_25_gram1436_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1436_run64_eq : (box27686_25_gram1436_run32.bind (run row27686Orientation.signs 17 0x608280726072706276816081826186b996b898b69671867186b996b898b697839671)) = box27686_25_gram1436_run64 := by decide +kernel

private theorem box27686_25_gram1436_run : box27686_25_gram1435_left.bind (run row27686Orientation.signs 81 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b861758273867176219840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270) = box27686_25_gram1436_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b861758273867176219840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270 box27686_25_gram1436_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b86175827386717621984061758173 box27686_25_gram1436_run32_eq (box27686_25_gram1436_run64_eq))

def box27686_25_gram1436 : Tree 12 := .close 81 0x608280726072706276816081826186b996b898b69671867186b996b898b69783967186b996b898b66175978396718671762196b898b66175967186717621984096b898b66175817387a196718671762184a096b861758273867176219840617581738073975387a19541762184a0974061a5817321738073a65376539143635287a18471405150313270632043a787a35273a0735073a0726072a371537170313270
private theorem box27686_25_gram1436_checked : box27686_25_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1435_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1436_run (by decide +kernel)

private def box27686_25_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1435_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a62161a581738073a621974061a59753a6537653635287a1847140519541a273527381732173914350a13270632043a787a3a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_25_gram1437_run0 : Option (Grid 12) := box27686_25_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1437_run0_eq : (box27686_25_gram1435_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a62161a581738073a621974061a59753a6537653635287a1847140519541a273527381732173914350a13270632043a787a3a0735073a0726072a371537170313270)) = box27686_25_gram1437_run0 := by decide +kernel

private def box27686_25_gram1437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1437_run0.bind (run row27686Orientation.signs 31 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a621))).map Grid.toRows)
private def box27686_25_gram1437_run32 : Option (Grid 12) := box27686_25_gram1437_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1437_run32_eq : (box27686_25_gram1437_run0.bind (run row27686Orientation.signs 31 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a621)) = box27686_25_gram1437_run32 := by decide +kernel

private theorem box27686_25_gram1437_run : box27686_25_gram1435_right.bind (run row27686Orientation.signs 63 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a62161a581738073a621974061a59753a6537653635287a1847140519541a273527381732173914350a13270632043a787a3a0735073a0726072a371537170313270) = box27686_25_gram1437_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a62161a581738073a621974061a59753a6537653635287a1847140519541a273527381732173914350a13270632043a787a3a0735073a0726072a371537170313270 box27686_25_gram1437_run0_eq (box27686_25_gram1437_run32_eq)

private def box27686_25_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1437_run32 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1437_left : Option (Grid 12) := box27686_25_gram1437_leftRows.map Grid.ofRows
private theorem box27686_25_gram1437_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1437_run32 0 0 1 7 (-32805470775377) false = box27686_25_gram1437_left := by decide +kernel

private def box27686_25_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1437_run32 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1437_right : Option (Grid 12) := box27686_25_gram1437_rightRows.map Grid.ofRows
private theorem box27686_25_gram1437_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1437_run32 0 0 1 7 (-32805470775377) true = box27686_25_gram1437_right := by decide +kernel

private def box27686_25_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1437_left.bind (run row27686Orientation.signs 4 0x7062768160817031))).map Grid.toRows)
private def box27686_25_gram1438_run0 : Option (Grid 12) := box27686_25_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1438_run0_eq : (box27686_25_gram1437_left.bind (run row27686Orientation.signs 4 0x7062768160817031)) = box27686_25_gram1438_run0 := by decide +kernel

private theorem box27686_25_gram1438_run : box27686_25_gram1437_left.bind (run row27686Orientation.signs 4 0x7062768160817031) = box27686_25_gram1438_run0 :=
  box27686_25_gram1438_run0_eq

def box27686_25_gram1438 : Tree 12 := .close 4 0x7062768160817031
private theorem box27686_25_gram1438_checked : box27686_25_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1437_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1438_run (by decide +kernel)

private def box27686_25_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1437_right.bind (run row27686Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27686_25_gram1439_run0 : Option (Grid 12) := box27686_25_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1439_run0_eq : (box27686_25_gram1437_right.bind (run row27686Orientation.signs 3 0x706276816081)) = box27686_25_gram1439_run0 := by decide +kernel

private theorem box27686_25_gram1439_run : box27686_25_gram1437_right.bind (run row27686Orientation.signs 3 0x706276816081) = box27686_25_gram1439_run0 :=
  box27686_25_gram1439_run0_eq

def box27686_25_gram1439 : Tree 12 := .close 3 0x706276816081
private theorem box27686_25_gram1439_checked : box27686_25_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1437_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1439_run (by decide +kernel)

def box27686_25_gram1437 : Tree 12 := .split 63 0x86b996b898b696718671762186b996b898b6617596718671762196b86175867176216175762161a5a62161a5a621984061a5817387a1a62184a061a5a62161a581738073a621974061a59753a6537653635287a1847140519541a273527381732173914350a13270632043a787a3a0735073a0726072a371537170313270 1 7 (-32805470775377) box27686_25_gram1438 box27686_25_gram1439
private theorem box27686_25_gram1437_checked : box27686_25_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1435_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1437_run box27686_25_gram1437_left_eq box27686_25_gram1437_right_eq box27686_25_gram1438_checked box27686_25_gram1439_checked

def box27686_25_gram1435 : Tree 12 := .split 4 0x547175a154a1a471 3 7 (84620895400745) box27686_25_gram1436 box27686_25_gram1437
private theorem box27686_25_gram1435_checked : box27686_25_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1429_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1435_run box27686_25_gram1435_left_eq box27686_25_gram1435_right_eq box27686_25_gram1436_checked box27686_25_gram1437_checked

def box27686_25_gram1429 : Tree 12 := .split 1 0x7031 1 10 (106521794291261) box27686_25_gram1430 box27686_25_gram1435
private theorem box27686_25_gram1429_checked : box27686_25_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1413_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1429_run box27686_25_gram1429_left_eq box27686_25_gram1429_right_eq box27686_25_gram1430_checked box27686_25_gram1435_checked

def box27686_25_gram1413 : Tree 12 := .split 3 0x923032707031 1 7 (-38475957199676) box27686_25_gram1414 box27686_25_gram1429
theorem box27686_25_gram1413_checked : box27686_25_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1395_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1413_run box27686_25_gram1413_left_eq box27686_25_gram1413_right_eq box27686_25_gram1414_checked box27686_25_gram1429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
