module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram928_run : box27686_24_gram892_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram892_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram892_right

private def box27686_24_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram892_right 0 0 3 7 (42905690736319) false).map Grid.toRows)
private def box27686_24_gram928_left : Option (Grid 12) := box27686_24_gram928_leftRows.map Grid.ofRows
private theorem box27686_24_gram928_left_eq : splitChild? row27686Orientation.signs box27686_24_gram892_right 0 0 3 7 (42905690736319) false = box27686_24_gram928_left := by decide +kernel

private def box27686_24_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram892_right 0 0 3 7 (42905690736319) true).map Grid.toRows)
private def box27686_24_gram928_right : Option (Grid 12) := box27686_24_gram928_rightRows.map Grid.ofRows
private theorem box27686_24_gram928_right_eq : splitChild? row27686Orientation.signs box27686_24_gram892_right 0 0 3 7 (42905690736319) true = box27686_24_gram928_right := by decide +kernel

private theorem box27686_24_gram929_run : box27686_24_gram928_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram928_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram928_left

private def box27686_24_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram928_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram929_left : Option (Grid 12) := box27686_24_gram929_leftRows.map Grid.ofRows
private theorem box27686_24_gram929_left_eq : splitChild? row27686Orientation.signs box27686_24_gram928_left 0 0 1 7 (-94769787918477) false = box27686_24_gram929_left := by decide +kernel

private def box27686_24_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram928_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram929_right : Option (Grid 12) := box27686_24_gram929_rightRows.map Grid.ofRows
private theorem box27686_24_gram929_right_eq : splitChild? row27686Orientation.signs box27686_24_gram928_left 0 0 1 7 (-94769787918477) true = box27686_24_gram929_right := by decide +kernel

private def box27686_24_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram929_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_24_gram930_run0 : Option (Grid 12) := box27686_24_gram930_run0Rows.map Grid.ofRows
private theorem box27686_24_gram930_run0_eq : (box27686_24_gram929_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_24_gram930_run0 := by decide +kernel

private theorem box27686_24_gram930_run : box27686_24_gram929_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_24_gram930_run0 :=
  box27686_24_gram930_run0_eq

private def box27686_24_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram930_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram930_left : Option (Grid 12) := box27686_24_gram930_leftRows.map Grid.ofRows
private theorem box27686_24_gram930_left_eq : splitChild? row27686Orientation.signs box27686_24_gram930_run0 0 0 1 10 (94769787918475) false = box27686_24_gram930_left := by decide +kernel

private def box27686_24_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram930_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram930_right : Option (Grid 12) := box27686_24_gram930_rightRows.map Grid.ofRows
private theorem box27686_24_gram930_right_eq : splitChild? row27686Orientation.signs box27686_24_gram930_run0 0 0 1 10 (94769787918475) true = box27686_24_gram930_right := by decide +kernel

private def box27686_24_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram930_left.bind (run row27686Orientation.signs 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471))).map Grid.toRows)
private def box27686_24_gram931_run0 : Option (Grid 12) := box27686_24_gram931_run0Rows.map Grid.ofRows
private theorem box27686_24_gram931_run0_eq : (box27686_24_gram930_left.bind (run row27686Orientation.signs 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471)) = box27686_24_gram931_run0 := by decide +kernel

private theorem box27686_24_gram931_run : box27686_24_gram930_left.bind (run row27686Orientation.signs 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471) = box27686_24_gram931_run0 :=
  box27686_24_gram931_run0_eq

def box27686_24_gram931 : Tree 12 := .close 14 0x917497839180984084a7807387a187a3a34184934371435154a1a471
private theorem box27686_24_gram931_checked : box27686_24_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram930_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram931_run (by decide +kernel)

private def box27686_24_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram930_right.bind (run row27686Orientation.signs 8 0x87a3a3414371435175a154a1a471a941))).map Grid.toRows)
private def box27686_24_gram932_run0 : Option (Grid 12) := box27686_24_gram932_run0Rows.map Grid.ofRows
private theorem box27686_24_gram932_run0_eq : (box27686_24_gram930_right.bind (run row27686Orientation.signs 8 0x87a3a3414371435175a154a1a471a941)) = box27686_24_gram932_run0 := by decide +kernel

private theorem box27686_24_gram932_run : box27686_24_gram930_right.bind (run row27686Orientation.signs 8 0x87a3a3414371435175a154a1a471a941) = box27686_24_gram932_run0 :=
  box27686_24_gram932_run0_eq

private def box27686_24_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram932_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram932_left : Option (Grid 12) := box27686_24_gram932_leftRows.map Grid.ofRows
private theorem box27686_24_gram932_left_eq : splitChild? row27686Orientation.signs box27686_24_gram932_run0 0 0 3 7 (31084252076401) false = box27686_24_gram932_left := by decide +kernel

private def box27686_24_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram932_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram932_right : Option (Grid 12) := box27686_24_gram932_rightRows.map Grid.ofRows
private theorem box27686_24_gram932_right_eq : splitChild? row27686Orientation.signs box27686_24_gram932_run0 0 0 3 7 (31084252076401) true = box27686_24_gram932_right := by decide +kernel

private def box27686_24_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram932_left.bind (run row27686Orientation.signs 10 0x917397409741403187a391735073914343717031))).map Grid.toRows)
private def box27686_24_gram933_run0 : Option (Grid 12) := box27686_24_gram933_run0Rows.map Grid.ofRows
private theorem box27686_24_gram933_run0_eq : (box27686_24_gram932_left.bind (run row27686Orientation.signs 10 0x917397409741403187a391735073914343717031)) = box27686_24_gram933_run0 := by decide +kernel

private theorem box27686_24_gram933_run : box27686_24_gram932_left.bind (run row27686Orientation.signs 10 0x917397409741403187a391735073914343717031) = box27686_24_gram933_run0 :=
  box27686_24_gram933_run0_eq

private def box27686_24_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram933_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram933_left : Option (Grid 12) := box27686_24_gram933_leftRows.map Grid.ofRows
private theorem box27686_24_gram933_left_eq : splitChild? row27686Orientation.signs box27686_24_gram933_run0 0 0 1 10 (106133392324145) false = box27686_24_gram933_left := by decide +kernel

private def box27686_24_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram933_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram933_right : Option (Grid 12) := box27686_24_gram933_rightRows.map Grid.ofRows
private theorem box27686_24_gram933_right_eq : splitChild? row27686Orientation.signs box27686_24_gram933_run0 0 0 1 10 (106133392324145) true = box27686_24_gram933_right := by decide +kernel

private def box27686_24_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram933_left.bind (run row27686Orientation.signs 7 0x91749783987391809810807387a1))).map Grid.toRows)
private def box27686_24_gram934_run0 : Option (Grid 12) := box27686_24_gram934_run0Rows.map Grid.ofRows
private theorem box27686_24_gram934_run0_eq : (box27686_24_gram933_left.bind (run row27686Orientation.signs 7 0x91749783987391809810807387a1)) = box27686_24_gram934_run0 := by decide +kernel

private theorem box27686_24_gram934_run : box27686_24_gram933_left.bind (run row27686Orientation.signs 7 0x91749783987391809810807387a1) = box27686_24_gram934_run0 :=
  box27686_24_gram934_run0_eq

def box27686_24_gram934 : Tree 12 := .close 7 0x91749783987391809810807387a1
private theorem box27686_24_gram934_checked : box27686_24_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram933_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram934_run (by decide +kernel)

private def box27686_24_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram933_right.bind (run row27686Orientation.signs 22 0xa980a94080a940a980a790a4a0948793a9839873a073a34198a0a9409810a983a073807387a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram935_run0 : Option (Grid 12) := box27686_24_gram935_run0Rows.map Grid.ofRows
private theorem box27686_24_gram935_run0_eq : (box27686_24_gram933_right.bind (run row27686Orientation.signs 22 0xa980a94080a940a980a790a4a0948793a9839873a073a34198a0a9409810a983a073807387a1a471a051a341)) = box27686_24_gram935_run0 := by decide +kernel

private theorem box27686_24_gram935_run : box27686_24_gram933_right.bind (run row27686Orientation.signs 22 0xa980a94080a940a980a790a4a0948793a9839873a073a34198a0a9409810a983a073807387a1a471a051a341) = box27686_24_gram935_run0 :=
  box27686_24_gram935_run0_eq

def box27686_24_gram935 : Tree 12 := .close 22 0xa980a94080a940a980a790a4a0948793a9839873a073a34198a0a9409810a983a073807387a1a471a051a341
private theorem box27686_24_gram935_checked : box27686_24_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram933_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram935_run (by decide +kernel)

def box27686_24_gram933 : Tree 12 := .split 10 0x917397409741403187a391735073914343717031 1 10 (106133392324145) box27686_24_gram934 box27686_24_gram935
private theorem box27686_24_gram933_checked : box27686_24_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram932_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram933_run box27686_24_gram933_left_eq box27686_24_gram933_right_eq box27686_24_gram934_checked box27686_24_gram935_checked

private def box27686_24_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram932_right.bind (run row27686Orientation.signs 32 0x71a8879381939873917387a197318190981091749783807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031))).map Grid.toRows)
private def box27686_24_gram936_run0 : Option (Grid 12) := box27686_24_gram936_run0Rows.map Grid.ofRows
private theorem box27686_24_gram936_run0_eq : (box27686_24_gram932_right.bind (run row27686Orientation.signs 32 0x71a8879381939873917387a197318190981091749783807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031)) = box27686_24_gram936_run0 := by decide +kernel

private theorem box27686_24_gram936_run : box27686_24_gram932_right.bind (run row27686Orientation.signs 32 0x71a8879381939873917387a197318190981091749783807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031) = box27686_24_gram936_run0 :=
  box27686_24_gram936_run0_eq

def box27686_24_gram936 : Tree 12 := .close 32 0x71a8879381939873917387a197318190981091749783807387a198a09870a940974087a3a983a0738073a0519741a3414031983087a391738073507343717031
private theorem box27686_24_gram936_checked : box27686_24_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram936_run (by decide +kernel)

def box27686_24_gram932 : Tree 12 := .split 8 0x87a3a3414371435175a154a1a471a941 3 7 (31084252076401) box27686_24_gram933 box27686_24_gram936
private theorem box27686_24_gram932_checked : box27686_24_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram930_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram932_run box27686_24_gram932_left_eq box27686_24_gram932_right_eq box27686_24_gram933_checked box27686_24_gram936_checked

def box27686_24_gram930 : Tree 12 := .split 2 0xa4717031 1 10 (94769787918475) box27686_24_gram931 box27686_24_gram932
private theorem box27686_24_gram930_checked : box27686_24_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram929_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram930_run box27686_24_gram930_left_eq box27686_24_gram930_right_eq box27686_24_gram931_checked box27686_24_gram932_checked

private theorem box27686_24_gram937_run : box27686_24_gram929_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram929_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram929_right

private def box27686_24_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram929_right 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram937_left : Option (Grid 12) := box27686_24_gram937_leftRows.map Grid.ofRows
private theorem box27686_24_gram937_left_eq : splitChild? row27686Orientation.signs box27686_24_gram929_right 0 0 1 10 (94769787918475) false = box27686_24_gram937_left := by decide +kernel

private def box27686_24_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram929_right 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram937_right : Option (Grid 12) := box27686_24_gram937_rightRows.map Grid.ofRows
private theorem box27686_24_gram937_right_eq : splitChild? row27686Orientation.signs box27686_24_gram929_right 0 0 1 10 (94769787918475) true = box27686_24_gram937_right := by decide +kernel

private def box27686_24_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram937_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram938_run0 : Option (Grid 12) := box27686_24_gram938_run0Rows.map Grid.ofRows
private theorem box27686_24_gram938_run0_eq : (box27686_24_gram937_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_24_gram938_run0 := by decide +kernel

private theorem box27686_24_gram938_run : box27686_24_gram937_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_24_gram938_run0 :=
  box27686_24_gram938_run0_eq

private def box27686_24_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram938_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram938_left : Option (Grid 12) := box27686_24_gram938_leftRows.map Grid.ofRows
private theorem box27686_24_gram938_left_eq : splitChild? row27686Orientation.signs box27686_24_gram938_run0 0 0 3 7 (31084252076401) false = box27686_24_gram938_left := by decide +kernel

private def box27686_24_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram938_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram938_right : Option (Grid 12) := box27686_24_gram938_rightRows.map Grid.ofRows
private theorem box27686_24_gram938_right_eq : splitChild? row27686Orientation.signs box27686_24_gram938_run0 0 0 3 7 (31084252076401) true = box27686_24_gram938_right := by decide +kernel

private def box27686_24_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram938_left.bind (run row27686Orientation.signs 21 0x91749783917387a18190981091749783807387a1984084738173807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram939_run0 : Option (Grid 12) := box27686_24_gram939_run0Rows.map Grid.ofRows
private theorem box27686_24_gram939_run0_eq : (box27686_24_gram938_left.bind (run row27686Orientation.signs 21 0x91749783917387a18190981091749783807387a1984084738173807387a1403187a38493a37143717031)) = box27686_24_gram939_run0 := by decide +kernel

private theorem box27686_24_gram939_run : box27686_24_gram938_left.bind (run row27686Orientation.signs 21 0x91749783917387a18190981091749783807387a1984084738173807387a1403187a38493a37143717031) = box27686_24_gram939_run0 :=
  box27686_24_gram939_run0_eq

def box27686_24_gram939 : Tree 12 := .close 21 0x91749783917387a18190981091749783807387a1984084738173807387a1403187a38493a37143717031
private theorem box27686_24_gram939_checked : box27686_24_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram938_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram939_run (by decide +kernel)

private def box27686_24_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram938_right.bind (run row27686Orientation.signs 19 0x978387a19731819098109174978387a1984084738173807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram940_run0 : Option (Grid 12) := box27686_24_gram940_run0Rows.map Grid.ofRows
private theorem box27686_24_gram940_run0_eq : (box27686_24_gram938_right.bind (run row27686Orientation.signs 19 0x978387a19731819098109174978387a1984084738173807387a1403187a38493a37143717031)) = box27686_24_gram940_run0 := by decide +kernel

private theorem box27686_24_gram940_run : box27686_24_gram938_right.bind (run row27686Orientation.signs 19 0x978387a19731819098109174978387a1984084738173807387a1403187a38493a37143717031) = box27686_24_gram940_run0 :=
  box27686_24_gram940_run0_eq

def box27686_24_gram940 : Tree 12 := .close 19 0x978387a19731819098109174978387a1984084738173807387a1403187a38493a37143717031
private theorem box27686_24_gram940_checked : box27686_24_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram938_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram940_run (by decide +kernel)

def box27686_24_gram938 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (31084252076401) box27686_24_gram939 box27686_24_gram940
private theorem box27686_24_gram938_checked : box27686_24_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram937_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram938_run box27686_24_gram938_left_eq box27686_24_gram938_right_eq box27686_24_gram939_checked box27686_24_gram940_checked

private def box27686_24_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram937_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371))).map Grid.toRows)
private def box27686_24_gram941_run0 : Option (Grid 12) := box27686_24_gram941_run0Rows.map Grid.ofRows
private theorem box27686_24_gram941_run0_eq : (box27686_24_gram937_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371)) = box27686_24_gram941_run0 := by decide +kernel

private theorem box27686_24_gram941_run : box27686_24_gram937_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371) = box27686_24_gram941_run0 :=
  box27686_24_gram941_run0_eq

private def box27686_24_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram941_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram941_left : Option (Grid 12) := box27686_24_gram941_leftRows.map Grid.ofRows
private theorem box27686_24_gram941_left_eq : splitChild? row27686Orientation.signs box27686_24_gram941_run0 0 0 3 7 (31084252076401) false = box27686_24_gram941_left := by decide +kernel

private def box27686_24_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram941_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram941_right : Option (Grid 12) := box27686_24_gram941_rightRows.map Grid.ofRows
private theorem box27686_24_gram941_right_eq : splitChild? row27686Orientation.signs box27686_24_gram941_run0 0 0 3 7 (31084252076401) true = box27686_24_gram941_right := by decide +kernel

private def box27686_24_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram941_left.bind (run row27686Orientation.signs 4 0xa34187a3a3714371))).map Grid.toRows)
private def box27686_24_gram942_run0 : Option (Grid 12) := box27686_24_gram942_run0Rows.map Grid.ofRows
private theorem box27686_24_gram942_run0_eq : (box27686_24_gram941_left.bind (run row27686Orientation.signs 4 0xa34187a3a3714371)) = box27686_24_gram942_run0 := by decide +kernel

private theorem box27686_24_gram942_run : box27686_24_gram941_left.bind (run row27686Orientation.signs 4 0xa34187a3a3714371) = box27686_24_gram942_run0 :=
  box27686_24_gram942_run0_eq

private def box27686_24_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram942_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram942_left : Option (Grid 12) := box27686_24_gram942_leftRows.map Grid.ofRows
private theorem box27686_24_gram942_left_eq : splitChild? row27686Orientation.signs box27686_24_gram942_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram942_left := by decide +kernel

private def box27686_24_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram942_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram942_right : Option (Grid 12) := box27686_24_gram942_rightRows.map Grid.ofRows
private theorem box27686_24_gram942_right_eq : splitChild? row27686Orientation.signs box27686_24_gram942_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram942_right := by decide +kernel

private def box27686_24_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram942_left.bind (run row27686Orientation.signs 25 0x40a880a4a094a983a07380738091847190319140917487a384939783a3414031981087a38073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram943_run0 : Option (Grid 12) := box27686_24_gram943_run0Rows.map Grid.ofRows
private theorem box27686_24_gram943_run0_eq : (box27686_24_gram942_left.bind (run row27686Orientation.signs 25 0x40a880a4a094a983a07380738091847190319140917487a384939783a3414031981087a38073914387a1a471a37143717031)) = box27686_24_gram943_run0 := by decide +kernel

private theorem box27686_24_gram943_run : box27686_24_gram942_left.bind (run row27686Orientation.signs 25 0x40a880a4a094a983a07380738091847190319140917487a384939783a3414031981087a38073914387a1a471a37143717031) = box27686_24_gram943_run0 :=
  box27686_24_gram943_run0_eq

def box27686_24_gram943 : Tree 12 := .close 25 0x40a880a4a094a983a07380738091847190319140917487a384939783a3414031981087a38073914387a1a471a37143717031
private theorem box27686_24_gram943_checked : box27686_24_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram943_run (by decide +kernel)

private def box27686_24_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram942_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a187419840b3988173807387a1874198408493817380738471874184a0981087a384938173a07380735371a3414031981087a38073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram944_run0 : Option (Grid 12) := box27686_24_gram944_run0Rows.map Grid.ofRows
private theorem box27686_24_gram944_run0_eq : (box27686_24_gram942_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a187419840b3988173807387a1874198408493817380738471874184a0981087a384938173a07380735371a3414031981087a38073914387a175a1a471a37143717031)) = box27686_24_gram944_run0 := by decide +kernel

private def box27686_24_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram944_run0.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a18741))).map Grid.toRows)
private def box27686_24_gram944_run32 : Option (Grid 12) := box27686_24_gram944_run32Rows.map Grid.ofRows
private theorem box27686_24_gram944_run32_eq : (box27686_24_gram944_run0.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a18741)) = box27686_24_gram944_run32 := by decide +kernel

private theorem box27686_24_gram944_run : box27686_24_gram942_right.bind (run row27686Orientation.signs 56 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a187419840b3988173807387a1874198408493817380738471874184a0981087a384938173a07380735371a3414031981087a38073914387a175a1a471a37143717031) = box27686_24_gram944_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a187419840b3988173807387a1874198408493817380738471874184a0981087a384938173a07380735371a3414031981087a38073914387a175a1a471a37143717031 box27686_24_gram944_run0_eq (box27686_24_gram944_run32_eq)

def box27686_24_gram944 : Tree 12 := .close 56 0x52b6b573b2735273b753b78187413270b398b198b794b1849873b57384719731b3989174b193b7839783817387a187419840b3988173807387a1874198408493817380738471874184a0981087a384938173a07380735371a3414031981087a38073914387a175a1a471a37143717031
private theorem box27686_24_gram944_checked : box27686_24_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram944_run (by decide +kernel)

def box27686_24_gram942 : Tree 12 := .split 4 0xa34187a3a3714371 1 7 (-83406183512807) box27686_24_gram943 box27686_24_gram944
private theorem box27686_24_gram942_checked : box27686_24_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram941_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram942_run box27686_24_gram942_left_eq box27686_24_gram942_right_eq box27686_24_gram943_checked box27686_24_gram944_checked

private def box27686_24_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram941_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_24_gram945_run0 : Option (Grid 12) := box27686_24_gram945_run0Rows.map Grid.ofRows
private theorem box27686_24_gram945_run0_eq : (box27686_24_gram941_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_24_gram945_run0 := by decide +kernel

private theorem box27686_24_gram945_run : box27686_24_gram941_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_24_gram945_run0 :=
  box27686_24_gram945_run0_eq

private def box27686_24_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram945_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram945_left : Option (Grid 12) := box27686_24_gram945_leftRows.map Grid.ofRows
private theorem box27686_24_gram945_left_eq : splitChild? row27686Orientation.signs box27686_24_gram945_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram945_left := by decide +kernel

private def box27686_24_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram945_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram945_right : Option (Grid 12) := box27686_24_gram945_rightRows.map Grid.ofRows
private theorem box27686_24_gram945_right_eq : splitChild? row27686Orientation.signs box27686_24_gram945_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram945_right := by decide +kernel

private def box27686_24_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram945_left.bind (run row27686Orientation.signs 22 0xa094a084a0918091847187419031914091748493a9839783a073a341403198108073914387a1a47143717031))).map Grid.toRows)
private def box27686_24_gram946_run0 : Option (Grid 12) := box27686_24_gram946_run0Rows.map Grid.ofRows
private theorem box27686_24_gram946_run0_eq : (box27686_24_gram945_left.bind (run row27686Orientation.signs 22 0xa094a084a0918091847187419031914091748493a9839783a073a341403198108073914387a1a47143717031)) = box27686_24_gram946_run0 := by decide +kernel

private theorem box27686_24_gram946_run : box27686_24_gram945_left.bind (run row27686Orientation.signs 22 0xa094a084a0918091847187419031914091748493a9839783a073a341403198108073914387a1a47143717031) = box27686_24_gram946_run0 :=
  box27686_24_gram946_run0_eq

def box27686_24_gram946 : Tree 12 := .close 22 0xa094a084a0918091847187419031914091748493a9839783a073a341403198108073914387a1a47143717031
private theorem box27686_24_gram946_checked : box27686_24_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram946_run (by decide +kernel)

private def box27686_24_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram945_right.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731903191749783817387a18741b398819398738471874142319740914087a384935371a3419731403184a098108473a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram947_run0 : Option (Grid 12) := box27686_24_gram947_run0Rows.map Grid.ofRows
private theorem box27686_24_gram947_run0_eq : (box27686_24_gram945_right.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731903191749783817387a18741b398819398738471874142319740914087a384935371a3419731403184a098108473a0738073914387a175a1a471a37143717031)) = box27686_24_gram947_run0 := by decide +kernel

private def box27686_24_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram947_run0.bind (run row27686Orientation.signs 28 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731))).map Grid.toRows)
private def box27686_24_gram947_run32 : Option (Grid 12) := box27686_24_gram947_run32Rows.map Grid.ofRows
private theorem box27686_24_gram947_run32_eq : (box27686_24_gram947_run0.bind (run row27686Orientation.signs 28 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731)) = box27686_24_gram947_run32 := by decide +kernel

private theorem box27686_24_gram947_run : box27686_24_gram945_right.bind (run row27686Orientation.signs 60 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731903191749783817387a18741b398819398738471874142319740914087a384935371a3419731403184a098108473a0738073914387a175a1a471a37143717031) = box27686_24_gram947_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731903191749783817387a18741b398819398738471874142319740914087a384935371a3419731403184a098108473a0738073914387a175a1a471a37143717031 box27686_24_gram947_run0_eq (box27686_24_gram947_run32_eq)

def box27686_24_gram947 : Tree 12 := .close 60 0x52b6b265b284b573b2738273527387a1b781b4818471874184903270b398b1987094b1849174b1938193b783978398739173807387a19731903191749783817387a18741b398819398738471874142319740914087a384935371a3419731403184a098108473a0738073914387a175a1a471a37143717031
private theorem box27686_24_gram947_checked : box27686_24_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram947_run (by decide +kernel)

def box27686_24_gram945 : Tree 12 := .split 2 0x87a3a371 1 7 (-83406183512807) box27686_24_gram946 box27686_24_gram947
private theorem box27686_24_gram945_checked : box27686_24_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram941_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram945_run box27686_24_gram945_left_eq box27686_24_gram945_right_eq box27686_24_gram946_checked box27686_24_gram947_checked

def box27686_24_gram941 : Tree 12 := .split 5 0xa341437143a7a471a371 3 7 (31084252076401) box27686_24_gram942 box27686_24_gram945
private theorem box27686_24_gram941_checked : box27686_24_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram937_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram941_run box27686_24_gram941_left_eq box27686_24_gram941_right_eq box27686_24_gram942_checked box27686_24_gram945_checked

def box27686_24_gram937 : Tree 12 := .split 0 0x0 1 10 (94769787918475) box27686_24_gram938 box27686_24_gram941
private theorem box27686_24_gram937_checked : box27686_24_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram929_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram937_run box27686_24_gram937_left_eq box27686_24_gram937_right_eq box27686_24_gram938_checked box27686_24_gram941_checked

def box27686_24_gram929 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram930 box27686_24_gram937
private theorem box27686_24_gram929_checked : box27686_24_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram928_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram929_run box27686_24_gram929_left_eq box27686_24_gram929_right_eq box27686_24_gram930_checked box27686_24_gram937_checked

private theorem box27686_24_gram948_run : box27686_24_gram928_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram928_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram928_right

private def box27686_24_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram928_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram948_left : Option (Grid 12) := box27686_24_gram948_leftRows.map Grid.ofRows
private theorem box27686_24_gram948_left_eq : splitChild? row27686Orientation.signs box27686_24_gram928_right 0 0 1 7 (-94769787918477) false = box27686_24_gram948_left := by decide +kernel

private def box27686_24_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram928_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram948_right : Option (Grid 12) := box27686_24_gram948_rightRows.map Grid.ofRows
private theorem box27686_24_gram948_right_eq : splitChild? row27686Orientation.signs box27686_24_gram928_right 0 0 1 7 (-94769787918477) true = box27686_24_gram948_right := by decide +kernel

private def box27686_24_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram948_left.bind (run row27686Orientation.signs 3 0xa47197317031))).map Grid.toRows)
private def box27686_24_gram949_run0 : Option (Grid 12) := box27686_24_gram949_run0Rows.map Grid.ofRows
private theorem box27686_24_gram949_run0_eq : (box27686_24_gram948_left.bind (run row27686Orientation.signs 3 0xa47197317031)) = box27686_24_gram949_run0 := by decide +kernel

private theorem box27686_24_gram949_run : box27686_24_gram948_left.bind (run row27686Orientation.signs 3 0xa47197317031) = box27686_24_gram949_run0 :=
  box27686_24_gram949_run0_eq

private def box27686_24_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram949_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram949_left : Option (Grid 12) := box27686_24_gram949_leftRows.map Grid.ofRows
private theorem box27686_24_gram949_left_eq : splitChild? row27686Orientation.signs box27686_24_gram949_run0 0 0 1 10 (94769787918475) false = box27686_24_gram949_left := by decide +kernel

private def box27686_24_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram949_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram949_right : Option (Grid 12) := box27686_24_gram949_rightRows.map Grid.ofRows
private theorem box27686_24_gram949_right_eq : splitChild? row27686Orientation.signs box27686_24_gram949_run0 0 0 1 10 (94769787918475) true = box27686_24_gram949_right := by decide +kernel

private def box27686_24_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram949_left.bind (run row27686Orientation.signs 5 0xa3414371435154a1a471))).map Grid.toRows)
private def box27686_24_gram950_run0 : Option (Grid 12) := box27686_24_gram950_run0Rows.map Grid.ofRows
private theorem box27686_24_gram950_run0_eq : (box27686_24_gram949_left.bind (run row27686Orientation.signs 5 0xa3414371435154a1a471)) = box27686_24_gram950_run0 := by decide +kernel

private theorem box27686_24_gram950_run : box27686_24_gram949_left.bind (run row27686Orientation.signs 5 0xa3414371435154a1a471) = box27686_24_gram950_run0 :=
  box27686_24_gram950_run0_eq

private def box27686_24_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram950_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram950_left : Option (Grid 12) := box27686_24_gram950_leftRows.map Grid.ofRows
private theorem box27686_24_gram950_left_eq : splitChild? row27686Orientation.signs box27686_24_gram950_run0 0 0 3 7 (54727129396237) false = box27686_24_gram950_left := by decide +kernel

private def box27686_24_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram950_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram950_right : Option (Grid 12) := box27686_24_gram950_rightRows.map Grid.ofRows
private theorem box27686_24_gram950_right_eq : splitChild? row27686Orientation.signs box27686_24_gram950_run0 0 0 3 7 (54727129396237) true = box27686_24_gram950_right := by decide +kernel

private def box27686_24_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram950_left.bind (run row27686Orientation.signs 16 0x907497834081879084909740983084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram951_run0 : Option (Grid 12) := box27686_24_gram951_run0Rows.map Grid.ofRows
private theorem box27686_24_gram951_run0_eq : (box27686_24_gram950_left.bind (run row27686Orientation.signs 16 0x907497834081879084909740983084a7807387a1403187a38493a37143717031)) = box27686_24_gram951_run0 := by decide +kernel

private theorem box27686_24_gram951_run : box27686_24_gram950_left.bind (run row27686Orientation.signs 16 0x907497834081879084909740983084a7807387a1403187a38493a37143717031) = box27686_24_gram951_run0 :=
  box27686_24_gram951_run0_eq

def box27686_24_gram951 : Tree 12 := .close 16 0x907497834081879084909740983084a7807387a1403187a38493a37143717031
private theorem box27686_24_gram951_checked : box27686_24_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram950_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram951_run (by decide +kernel)

private def box27686_24_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram950_right.bind (run row27686Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27686_24_gram952_run0 : Option (Grid 12) := box27686_24_gram952_run0Rows.map Grid.ofRows
private theorem box27686_24_gram952_run0_eq : (box27686_24_gram950_right.bind (run row27686Orientation.signs 1 0x4031)) = box27686_24_gram952_run0 := by decide +kernel

private theorem box27686_24_gram952_run : box27686_24_gram950_right.bind (run row27686Orientation.signs 1 0x4031) = box27686_24_gram952_run0 :=
  box27686_24_gram952_run0_eq

private def box27686_24_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram952_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram952_left : Option (Grid 12) := box27686_24_gram952_leftRows.map Grid.ofRows
private theorem box27686_24_gram952_left_eq : splitChild? row27686Orientation.signs box27686_24_gram952_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram952_left := by decide +kernel

private def box27686_24_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram952_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram952_right : Option (Grid 12) := box27686_24_gram952_rightRows.map Grid.ofRows
private theorem box27686_24_gram952_right_eq : splitChild? row27686Orientation.signs box27686_24_gram952_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram952_right := by decide +kernel

private def box27686_24_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram952_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031))).map Grid.toRows)
private def box27686_24_gram953_run0 : Option (Grid 12) := box27686_24_gram953_run0Rows.map Grid.ofRows
private theorem box27686_24_gram953_run0_eq : (box27686_24_gram952_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031)) = box27686_24_gram953_run0 := by decide +kernel

private theorem box27686_24_gram953_run : box27686_24_gram952_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031) = box27686_24_gram953_run0 :=
  box27686_24_gram953_run0_eq

def box27686_24_gram953 : Tree 12 := .close 8 0x987387a19870974087a38073a3717031
private theorem box27686_24_gram953_checked : box27686_24_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram952_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram953_run (by decide +kernel)

private def box27686_24_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram952_right.bind (run row27686Orientation.signs 12 0x80748493807387a198714031974087a39143a37143717031))).map Grid.toRows)
private def box27686_24_gram954_run0 : Option (Grid 12) := box27686_24_gram954_run0Rows.map Grid.ofRows
private theorem box27686_24_gram954_run0_eq : (box27686_24_gram952_right.bind (run row27686Orientation.signs 12 0x80748493807387a198714031974087a39143a37143717031)) = box27686_24_gram954_run0 := by decide +kernel

private theorem box27686_24_gram954_run : box27686_24_gram952_right.bind (run row27686Orientation.signs 12 0x80748493807387a198714031974087a39143a37143717031) = box27686_24_gram954_run0 :=
  box27686_24_gram954_run0_eq

def box27686_24_gram954 : Tree 12 := .close 12 0x80748493807387a198714031974087a39143a37143717031
private theorem box27686_24_gram954_checked : box27686_24_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram952_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram954_run (by decide +kernel)

def box27686_24_gram952 : Tree 12 := .split 1 0x4031 1 7 (-106133392324147) box27686_24_gram953 box27686_24_gram954
private theorem box27686_24_gram952_checked : box27686_24_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram950_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram952_run box27686_24_gram952_left_eq box27686_24_gram952_right_eq box27686_24_gram953_checked box27686_24_gram954_checked

def box27686_24_gram950 : Tree 12 := .split 5 0xa3414371435154a1a471 3 7 (54727129396237) box27686_24_gram951 box27686_24_gram952
private theorem box27686_24_gram950_checked : box27686_24_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram949_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram950_run box27686_24_gram950_left_eq box27686_24_gram950_right_eq box27686_24_gram951_checked box27686_24_gram952_checked

private def box27686_24_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram949_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_24_gram955_run0 : Option (Grid 12) := box27686_24_gram955_run0Rows.map Grid.ofRows
private theorem box27686_24_gram955_run0_eq : (box27686_24_gram949_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_24_gram955_run0 := by decide +kernel

private theorem box27686_24_gram955_run : box27686_24_gram949_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_24_gram955_run0 :=
  box27686_24_gram955_run0_eq

private def box27686_24_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram955_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram955_left : Option (Grid 12) := box27686_24_gram955_leftRows.map Grid.ofRows
private theorem box27686_24_gram955_left_eq : splitChild? row27686Orientation.signs box27686_24_gram955_run0 0 0 3 7 (54727129396237) false = box27686_24_gram955_left := by decide +kernel

private def box27686_24_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram955_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram955_right : Option (Grid 12) := box27686_24_gram955_rightRows.map Grid.ofRows
private theorem box27686_24_gram955_right_eq : splitChild? row27686Orientation.signs box27686_24_gram955_run0 0 0 3 7 (54727129396237) true = box27686_24_gram955_right := by decide +kernel

private def box27686_24_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram955_left.bind (run row27686Orientation.signs 29 0x8174849387a1437171a88193917391749783987387a3a341a4908793a98398a09830a98380739870a940974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_24_gram956_run0 : Option (Grid 12) := box27686_24_gram956_run0Rows.map Grid.ofRows
private theorem box27686_24_gram956_run0_eq : (box27686_24_gram955_left.bind (run row27686Orientation.signs 29 0x8174849387a1437171a88193917391749783987387a3a341a4908793a98398a09830a98380739870a940974087a380a3a073a341403143717031)) = box27686_24_gram956_run0 := by decide +kernel

private theorem box27686_24_gram956_run : box27686_24_gram955_left.bind (run row27686Orientation.signs 29 0x8174849387a1437171a88193917391749783987387a3a341a4908793a98398a09830a98380739870a940974087a380a3a073a341403143717031) = box27686_24_gram956_run0 :=
  box27686_24_gram956_run0_eq

def box27686_24_gram956 : Tree 12 := .close 29 0x8174849387a1437171a88193917391749783987387a3a341a4908793a98398a09830a98380739870a940974087a380a3a073a341403143717031
private theorem box27686_24_gram956_checked : box27686_24_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram955_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram956_run (by decide +kernel)

private def box27686_24_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram955_right.bind (run row27686Orientation.signs 3 0x917343717031))).map Grid.toRows)
private def box27686_24_gram957_run0 : Option (Grid 12) := box27686_24_gram957_run0Rows.map Grid.ofRows
private theorem box27686_24_gram957_run0_eq : (box27686_24_gram955_right.bind (run row27686Orientation.signs 3 0x917343717031)) = box27686_24_gram957_run0 := by decide +kernel

private theorem box27686_24_gram957_run : box27686_24_gram955_right.bind (run row27686Orientation.signs 3 0x917343717031) = box27686_24_gram957_run0 :=
  box27686_24_gram957_run0_eq

private def box27686_24_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram957_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram957_left : Option (Grid 12) := box27686_24_gram957_leftRows.map Grid.ofRows
private theorem box27686_24_gram957_left_eq : splitChild? row27686Orientation.signs box27686_24_gram957_run0 0 0 1 10 (106133392324145) false = box27686_24_gram957_left := by decide +kernel

private def box27686_24_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram957_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram957_right : Option (Grid 12) := box27686_24_gram957_rightRows.map Grid.ofRows
private theorem box27686_24_gram957_right_eq : splitChild? row27686Orientation.signs box27686_24_gram957_run0 0 0 1 10 (106133392324145) true = box27686_24_gram957_right := by decide +kernel

private def box27686_24_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram957_left.bind (run row27686Orientation.signs 14 0x9174978387a198a0a940983087a3a983a0738073a34187a3a471a341))).map Grid.toRows)
private def box27686_24_gram958_run0 : Option (Grid 12) := box27686_24_gram958_run0Rows.map Grid.ofRows
private theorem box27686_24_gram958_run0_eq : (box27686_24_gram957_left.bind (run row27686Orientation.signs 14 0x9174978387a198a0a940983087a3a983a0738073a34187a3a471a341)) = box27686_24_gram958_run0 := by decide +kernel

private theorem box27686_24_gram958_run : box27686_24_gram957_left.bind (run row27686Orientation.signs 14 0x9174978387a198a0a940983087a3a983a0738073a34187a3a471a341) = box27686_24_gram958_run0 :=
  box27686_24_gram958_run0_eq

def box27686_24_gram958 : Tree 12 := .close 14 0x9174978387a198a0a940983087a3a983a0738073a34187a3a471a341
private theorem box27686_24_gram958_checked : box27686_24_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram958_run (by decide +kernel)

private def box27686_24_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram957_right.bind (run row27686Orientation.signs 22 0xa094a983a341a49090a8a983807398a09870a940974087a3a0738073a341403187a34351a34154a1a471a051))).map Grid.toRows)
private def box27686_24_gram959_run0 : Option (Grid 12) := box27686_24_gram959_run0Rows.map Grid.ofRows
private theorem box27686_24_gram959_run0_eq : (box27686_24_gram957_right.bind (run row27686Orientation.signs 22 0xa094a983a341a49090a8a983807398a09870a940974087a3a0738073a341403187a34351a34154a1a471a051)) = box27686_24_gram959_run0 := by decide +kernel

private theorem box27686_24_gram959_run : box27686_24_gram957_right.bind (run row27686Orientation.signs 22 0xa094a983a341a49090a8a983807398a09870a940974087a3a0738073a341403187a34351a34154a1a471a051) = box27686_24_gram959_run0 :=
  box27686_24_gram959_run0_eq

def box27686_24_gram959 : Tree 12 := .close 22 0xa094a983a341a49090a8a983807398a09870a940974087a3a0738073a341403187a34351a34154a1a471a051
private theorem box27686_24_gram959_checked : box27686_24_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram959_run (by decide +kernel)

def box27686_24_gram957 : Tree 12 := .split 3 0x917343717031 1 10 (106133392324145) box27686_24_gram958 box27686_24_gram959
private theorem box27686_24_gram957_checked : box27686_24_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram955_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram957_run box27686_24_gram957_left_eq box27686_24_gram957_right_eq box27686_24_gram958_checked box27686_24_gram959_checked

def box27686_24_gram955 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 3 7 (54727129396237) box27686_24_gram956 box27686_24_gram957
private theorem box27686_24_gram955_checked : box27686_24_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram949_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram955_run box27686_24_gram955_left_eq box27686_24_gram955_right_eq box27686_24_gram956_checked box27686_24_gram957_checked

def box27686_24_gram949 : Tree 12 := .split 3 0xa47197317031 1 10 (94769787918475) box27686_24_gram950 box27686_24_gram955
private theorem box27686_24_gram949_checked : box27686_24_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram948_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram949_run box27686_24_gram949_left_eq box27686_24_gram949_right_eq box27686_24_gram950_checked box27686_24_gram955_checked

private theorem box27686_24_gram960_run : box27686_24_gram948_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram948_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram948_right

private def box27686_24_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram948_right 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram960_left : Option (Grid 12) := box27686_24_gram960_leftRows.map Grid.ofRows
private theorem box27686_24_gram960_left_eq : splitChild? row27686Orientation.signs box27686_24_gram948_right 0 0 1 10 (94769787918475) false = box27686_24_gram960_left := by decide +kernel

private def box27686_24_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram948_right 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram960_right : Option (Grid 12) := box27686_24_gram960_rightRows.map Grid.ofRows
private theorem box27686_24_gram960_right_eq : splitChild? row27686Orientation.signs box27686_24_gram948_right 0 0 1 10 (94769787918475) true = box27686_24_gram960_right := by decide +kernel

private def box27686_24_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram960_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_24_gram961_run0 : Option (Grid 12) := box27686_24_gram961_run0Rows.map Grid.ofRows
private theorem box27686_24_gram961_run0_eq : (box27686_24_gram960_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_24_gram961_run0 := by decide +kernel

private theorem box27686_24_gram961_run : box27686_24_gram960_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_24_gram961_run0 :=
  box27686_24_gram961_run0_eq

private def box27686_24_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram961_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram961_left : Option (Grid 12) := box27686_24_gram961_leftRows.map Grid.ofRows
private theorem box27686_24_gram961_left_eq : splitChild? row27686Orientation.signs box27686_24_gram961_run0 0 0 3 7 (54727129396237) false = box27686_24_gram961_left := by decide +kernel

private def box27686_24_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram961_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram961_right : Option (Grid 12) := box27686_24_gram961_rightRows.map Grid.ofRows
private theorem box27686_24_gram961_right_eq : splitChild? row27686Orientation.signs box27686_24_gram961_run0 0 0 3 7 (54727129396237) true = box27686_24_gram961_right := by decide +kernel

private def box27686_24_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram961_left.bind (run row27686Orientation.signs 15 0xa981a971a9419731819091809810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram962_run0 : Option (Grid 12) := box27686_24_gram962_run0Rows.map Grid.ofRows
private theorem box27686_24_gram962_run0_eq : (box27686_24_gram961_left.bind (run row27686Orientation.signs 15 0xa981a971a9419731819091809810917497839830807387a187a3a3717031)) = box27686_24_gram962_run0 := by decide +kernel

private theorem box27686_24_gram962_run : box27686_24_gram961_left.bind (run row27686Orientation.signs 15 0xa981a971a9419731819091809810917497839830807387a187a3a3717031) = box27686_24_gram962_run0 :=
  box27686_24_gram962_run0_eq

def box27686_24_gram962 : Tree 12 := .close 15 0xa981a971a9419731819091809810917497839830807387a187a3a3717031
private theorem box27686_24_gram962_checked : box27686_24_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram961_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram962_run (by decide +kernel)

private def box27686_24_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram961_right.bind (run row27686Orientation.signs 15 0x71a88174874184a084909830a073807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram963_run0 : Option (Grid 12) := box27686_24_gram963_run0Rows.map Grid.ofRows
private theorem box27686_24_gram963_run0_eq : (box27686_24_gram961_right.bind (run row27686Orientation.signs 15 0x71a88174874184a084909830a073807387a1403187a38493a37143717031)) = box27686_24_gram963_run0 := by decide +kernel

private theorem box27686_24_gram963_run : box27686_24_gram961_right.bind (run row27686Orientation.signs 15 0x71a88174874184a084909830a073807387a1403187a38493a37143717031) = box27686_24_gram963_run0 :=
  box27686_24_gram963_run0_eq

def box27686_24_gram963 : Tree 12 := .close 15 0x71a88174874184a084909830a073807387a1403187a38493a37143717031
private theorem box27686_24_gram963_checked : box27686_24_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram961_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram963_run (by decide +kernel)

def box27686_24_gram961 : Tree 12 := .split 3 0x435154a1a471 3 7 (54727129396237) box27686_24_gram962 box27686_24_gram963
private theorem box27686_24_gram961_checked : box27686_24_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram960_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram961_run box27686_24_gram961_left_eq box27686_24_gram961_right_eq box27686_24_gram962_checked box27686_24_gram963_checked

private def box27686_24_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram960_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_24_gram964_run0 : Option (Grid 12) := box27686_24_gram964_run0Rows.map Grid.ofRows
private theorem box27686_24_gram964_run0_eq : (box27686_24_gram960_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_24_gram964_run0 := by decide +kernel

private theorem box27686_24_gram964_run : box27686_24_gram960_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_24_gram964_run0 :=
  box27686_24_gram964_run0_eq

private def box27686_24_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram964_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram964_left : Option (Grid 12) := box27686_24_gram964_leftRows.map Grid.ofRows
private theorem box27686_24_gram964_left_eq : splitChild? row27686Orientation.signs box27686_24_gram964_run0 0 0 3 7 (54727129396237) false = box27686_24_gram964_left := by decide +kernel

private def box27686_24_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram964_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram964_right : Option (Grid 12) := box27686_24_gram964_rightRows.map Grid.ofRows
private theorem box27686_24_gram964_right_eq : splitChild? row27686Orientation.signs box27686_24_gram964_run0 0 0 3 7 (54727129396237) true = box27686_24_gram964_right := by decide +kernel

private def box27686_24_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram964_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_24_gram965_run0 : Option (Grid 12) := box27686_24_gram965_run0Rows.map Grid.ofRows
private theorem box27686_24_gram965_run0_eq : (box27686_24_gram964_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_24_gram965_run0 := by decide +kernel

private theorem box27686_24_gram965_run : box27686_24_gram964_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_24_gram965_run0 :=
  box27686_24_gram965_run0_eq

private def box27686_24_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram965_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram965_left : Option (Grid 12) := box27686_24_gram965_leftRows.map Grid.ofRows
private theorem box27686_24_gram965_left_eq : splitChild? row27686Orientation.signs box27686_24_gram965_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram965_left := by decide +kernel

private def box27686_24_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram965_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram965_right : Option (Grid 12) := box27686_24_gram965_rightRows.map Grid.ofRows
private theorem box27686_24_gram965_right_eq : splitChild? row27686Orientation.signs box27686_24_gram965_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram965_right := by decide +kernel

private def box27686_24_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram965_left.bind (run row27686Orientation.signs 22 0xa91091a490a4a08491748493a98397839873a073807387a19871a341974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_24_gram966_run0 : Option (Grid 12) := box27686_24_gram966_run0Rows.map Grid.ofRows
private theorem box27686_24_gram966_run0_eq : (box27686_24_gram965_left.bind (run row27686Orientation.signs 22 0xa91091a490a4a08491748493a98397839873a073807387a19871a341974087a39143a471a371437197317031)) = box27686_24_gram966_run0 := by decide +kernel

private theorem box27686_24_gram966_run : box27686_24_gram965_left.bind (run row27686Orientation.signs 22 0xa91091a490a4a08491748493a98397839873a073807387a19871a341974087a39143a471a371437197317031) = box27686_24_gram966_run0 :=
  box27686_24_gram966_run0_eq

def box27686_24_gram966 : Tree 12 := .close 22 0xa91091a490a4a08491748493a98397839873a073807387a19871a341974087a39143a471a371437197317031
private theorem box27686_24_gram966_checked : box27686_24_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram965_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram966_run (by decide +kernel)

private def box27686_24_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram965_right.bind (run row27686Orientation.signs 32 0x7193978387a18190981081a7917490749783807387a18741849381939873847184a0974091408430981087a3807387a1a3419731403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_24_gram967_run0 : Option (Grid 12) := box27686_24_gram967_run0Rows.map Grid.ofRows
private theorem box27686_24_gram967_run0_eq : (box27686_24_gram965_right.bind (run row27686Orientation.signs 32 0x7193978387a18190981081a7917490749783807387a18741849381939873847184a0974091408430981087a3807387a1a3419731403187a3a0739143a471a37143717031)) = box27686_24_gram967_run0 := by decide +kernel

private def box27686_24_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram967_run0.bind (run row27686Orientation.signs 2 0x71939783))).map Grid.toRows)
private def box27686_24_gram967_run32 : Option (Grid 12) := box27686_24_gram967_run32Rows.map Grid.ofRows
private theorem box27686_24_gram967_run32_eq : (box27686_24_gram967_run0.bind (run row27686Orientation.signs 2 0x71939783)) = box27686_24_gram967_run32 := by decide +kernel

private theorem box27686_24_gram967_run : box27686_24_gram965_right.bind (run row27686Orientation.signs 34 0x7193978387a18190981081a7917490749783807387a18741849381939873847184a0974091408430981087a3807387a1a3419731403187a3a0739143a471a37143717031) = box27686_24_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7193978387a18190981081a7917490749783807387a18741849381939873847184a0974091408430981087a3807387a1a3419731403187a3a0739143a471a37143717031 box27686_24_gram967_run0_eq (box27686_24_gram967_run32_eq)

def box27686_24_gram967 : Tree 12 := .close 34 0x7193978387a18190981081a7917490749783807387a18741849381939873847184a0974091408430981087a3807387a1a3419731403187a3a0739143a471a37143717031
private theorem box27686_24_gram967_checked : box27686_24_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram967_run (by decide +kernel)

def box27686_24_gram965 : Tree 12 := .split 3 0x403191434371 1 7 (-83406183512807) box27686_24_gram966 box27686_24_gram967
private theorem box27686_24_gram965_checked : box27686_24_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram964_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram965_run box27686_24_gram965_left_eq box27686_24_gram965_right_eq box27686_24_gram966_checked box27686_24_gram967_checked

private def box27686_24_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram964_right.bind (run row27686Orientation.signs 6 0xa05140319173507343717031))).map Grid.toRows)
private def box27686_24_gram968_run0 : Option (Grid 12) := box27686_24_gram968_run0Rows.map Grid.ofRows
private theorem box27686_24_gram968_run0_eq : (box27686_24_gram964_right.bind (run row27686Orientation.signs 6 0xa05140319173507343717031)) = box27686_24_gram968_run0 := by decide +kernel

private theorem box27686_24_gram968_run : box27686_24_gram964_right.bind (run row27686Orientation.signs 6 0xa05140319173507343717031) = box27686_24_gram968_run0 :=
  box27686_24_gram968_run0_eq

private def box27686_24_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram968_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram968_left : Option (Grid 12) := box27686_24_gram968_leftRows.map Grid.ofRows
private theorem box27686_24_gram968_left_eq : splitChild? row27686Orientation.signs box27686_24_gram968_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram968_left := by decide +kernel

private def box27686_24_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram968_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram968_right : Option (Grid 12) := box27686_24_gram968_rightRows.map Grid.ofRows
private theorem box27686_24_gram968_right_eq : splitChild? row27686Orientation.signs box27686_24_gram968_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram968_right := by decide +kernel

private def box27686_24_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram968_left.bind (run row27686Orientation.signs 29 0xa194a1848193a9839173a34198a084a0a490a940a08491748493a98397838473a073807387a19871a341974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_24_gram969_run0 : Option (Grid 12) := box27686_24_gram969_run0Rows.map Grid.ofRows
private theorem box27686_24_gram969_run0_eq : (box27686_24_gram968_left.bind (run row27686Orientation.signs 29 0xa194a1848193a9839173a34198a084a0a490a940a08491748493a98397838473a073807387a19871a341974087a39143a471a371437197417031)) = box27686_24_gram969_run0 := by decide +kernel

private theorem box27686_24_gram969_run : box27686_24_gram968_left.bind (run row27686Orientation.signs 29 0xa194a1848193a9839173a34198a084a0a490a940a08491748493a98397838473a073807387a19871a341974087a39143a471a371437197417031) = box27686_24_gram969_run0 :=
  box27686_24_gram969_run0_eq

def box27686_24_gram969 : Tree 12 := .close 29 0xa194a1848193a9839173a34198a084a0a490a940a08491748493a98397838473a073807387a19871a341974087a39143a471a371437197417031
private theorem box27686_24_gram969_checked : box27686_24_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram968_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram969_run (by decide +kernel)

private def box27686_24_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram968_right.bind (run row27686Orientation.signs 32 0x978387a18791973181909810917490749783807387a18193917398438471874184a0981084939783a073807387a198714031974087a39143a371437197417031))).map Grid.toRows)
private def box27686_24_gram970_run0 : Option (Grid 12) := box27686_24_gram970_run0Rows.map Grid.ofRows
private theorem box27686_24_gram970_run0_eq : (box27686_24_gram968_right.bind (run row27686Orientation.signs 32 0x978387a18791973181909810917490749783807387a18193917398438471874184a0981084939783a073807387a198714031974087a39143a371437197417031)) = box27686_24_gram970_run0 := by decide +kernel

private theorem box27686_24_gram970_run : box27686_24_gram968_right.bind (run row27686Orientation.signs 32 0x978387a18791973181909810917490749783807387a18193917398438471874184a0981084939783a073807387a198714031974087a39143a371437197417031) = box27686_24_gram970_run0 :=
  box27686_24_gram970_run0_eq

def box27686_24_gram970 : Tree 12 := .close 32 0x978387a18791973181909810917490749783807387a18193917398438471874184a0981084939783a073807387a198714031974087a39143a371437197417031
private theorem box27686_24_gram970_checked : box27686_24_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram968_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram970_run (by decide +kernel)

def box27686_24_gram968 : Tree 12 := .split 6 0xa05140319173507343717031 1 7 (-83406183512807) box27686_24_gram969 box27686_24_gram970
private theorem box27686_24_gram968_checked : box27686_24_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram964_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram968_run box27686_24_gram968_left_eq box27686_24_gram968_right_eq box27686_24_gram969_checked box27686_24_gram970_checked

def box27686_24_gram964 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (54727129396237) box27686_24_gram965 box27686_24_gram968
private theorem box27686_24_gram964_checked : box27686_24_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram960_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram964_run box27686_24_gram964_left_eq box27686_24_gram964_right_eq box27686_24_gram965_checked box27686_24_gram968_checked

def box27686_24_gram960 : Tree 12 := .split 0 0x0 1 10 (94769787918475) box27686_24_gram961 box27686_24_gram964
private theorem box27686_24_gram960_checked : box27686_24_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram948_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram960_run box27686_24_gram960_left_eq box27686_24_gram960_right_eq box27686_24_gram961_checked box27686_24_gram964_checked

def box27686_24_gram948 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram949 box27686_24_gram960
private theorem box27686_24_gram948_checked : box27686_24_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram928_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram948_run box27686_24_gram948_left_eq box27686_24_gram948_right_eq box27686_24_gram949_checked box27686_24_gram960_checked

def box27686_24_gram928 : Tree 12 := .split 0 0x0 3 7 (42905690736319) box27686_24_gram929 box27686_24_gram948
theorem box27686_24_gram928_checked : box27686_24_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram928_run box27686_24_gram928_left_eq box27686_24_gram928_right_eq box27686_24_gram929_checked box27686_24_gram948_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
