module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1939_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_23_gram1969_run0 : Option (Grid 12) := box27686_23_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1969_run0_eq : (box27686_23_gram1939_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_23_gram1969_run0 := by decide +kernel

private theorem box27686_23_gram1969_run : box27686_23_gram1939_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_23_gram1969_run0 :=
  box27686_23_gram1969_run0_eq

private def box27686_23_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1969_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1969_left : Option (Grid 12) := box27686_23_gram1969_leftRows.map Grid.ofRows
private theorem box27686_23_gram1969_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1969_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1969_left := by decide +kernel

private def box27686_23_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1969_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1969_right : Option (Grid 12) := box27686_23_gram1969_rightRows.map Grid.ofRows
private theorem box27686_23_gram1969_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1969_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1969_right := by decide +kernel

private def box27686_23_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1969_left.bind (run row27686Orientation.signs 11 0x637232a076a2a27332a043a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_23_gram1970_run0 : Option (Grid 12) := box27686_23_gram1970_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1970_run0_eq : (box27686_23_gram1969_left.bind (run row27686Orientation.signs 11 0x637232a076a2a27332a043a7a273a073a072a3717031)) = box27686_23_gram1970_run0 := by decide +kernel

private theorem box27686_23_gram1970_run : box27686_23_gram1969_left.bind (run row27686Orientation.signs 11 0x637232a076a2a27332a043a7a273a073a072a3717031) = box27686_23_gram1970_run0 :=
  box27686_23_gram1970_run0_eq

private def box27686_23_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1970_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1970_left : Option (Grid 12) := box27686_23_gram1970_leftRows.map Grid.ofRows
private theorem box27686_23_gram1970_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1970_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1970_left := by decide +kernel

private def box27686_23_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1970_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1970_right : Option (Grid 12) := box27686_23_gram1970_rightRows.map Grid.ofRows
private theorem box27686_23_gram1970_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1970_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1970_right := by decide +kernel

private def box27686_23_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1970_left.bind (run row27686Orientation.signs 32 0x87a3a27332a0a273a073a37232a0a273a073a37232a061a5a273a6537653a372635280a15371403132a032a7a2735273a0739143a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1971_run0 : Option (Grid 12) := box27686_23_gram1971_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1971_run0_eq : (box27686_23_gram1970_left.bind (run row27686Orientation.signs 32 0x87a3a27332a0a273a073a37232a0a273a073a37232a061a5a273a6537653a372635280a15371403132a032a7a2735273a0739143a07275a15471a371537143717031)) = box27686_23_gram1971_run0 := by decide +kernel

private def box27686_23_gram1971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1971_run0.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_23_gram1971_run32 : Option (Grid 12) := box27686_23_gram1971_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1971_run32_eq : (box27686_23_gram1971_run0.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_23_gram1971_run32 := by decide +kernel

private theorem box27686_23_gram1971_run : box27686_23_gram1970_left.bind (run row27686Orientation.signs 33 0x87a3a27332a0a273a073a37232a0a273a073a37232a061a5a273a6537653a372635280a15371403132a032a7a2735273a0739143a07275a15471a371537143717031) = box27686_23_gram1971_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87a3a27332a0a273a073a37232a0a273a073a37232a061a5a273a6537653a372635280a15371403132a032a7a2735273a0739143a07275a15471a371537143717031 box27686_23_gram1971_run0_eq (box27686_23_gram1971_run32_eq)

private def box27686_23_gram1971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1971_run32 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1971_left : Option (Grid 12) := box27686_23_gram1971_leftRows.map Grid.ofRows
private theorem box27686_23_gram1971_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1971_run32 0 0 1 10 (151290085734442) false = box27686_23_gram1971_left := by decide +kernel

private def box27686_23_gram1971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1971_run32 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1971_right : Option (Grid 12) := box27686_23_gram1971_rightRows.map Grid.ofRows
private theorem box27686_23_gram1971_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1971_run32 0 0 1 10 (151290085734442) true = box27686_23_gram1971_right := by decide +kernel

private def box27686_23_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1971_left.bind (run row27686Orientation.signs 32 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3a2738173a37287a1a0517051503132a0617587a38173a0739753a37287a1537170519541762132a0213021a787a3a2738173a0735073a37287a175a154a132a0))).map Grid.toRows)
private def box27686_23_gram1972_run0 : Option (Grid 12) := box27686_23_gram1972_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1972_run0_eq : (box27686_23_gram1971_left.bind (run row27686Orientation.signs 32 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3a2738173a37287a1a0517051503132a0617587a38173a0739753a37287a1537170519541762132a0213021a787a3a2738173a0735073a37287a175a154a132a0)) = box27686_23_gram1972_run0 := by decide +kernel

private def box27686_23_gram1972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1972_run0.bind (run row27686Orientation.signs 32 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3))).map Grid.toRows)
private def box27686_23_gram1972_run32 : Option (Grid 12) := box27686_23_gram1972_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1972_run32_eq : (box27686_23_gram1972_run0.bind (run row27686Orientation.signs 32 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3)) = box27686_23_gram1972_run32 := by decide +kernel

private def box27686_23_gram1972_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1972_run32.bind (run row27686Orientation.signs 27 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3))).map Grid.toRows)
private def box27686_23_gram1972_run64 : Option (Grid 12) := box27686_23_gram1972_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1972_run64_eq : (box27686_23_gram1972_run32.bind (run row27686Orientation.signs 27 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3)) = box27686_23_gram1972_run64 := by decide +kernel

private theorem box27686_23_gram1972_run : box27686_23_gram1971_left.bind (run row27686Orientation.signs 91 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3a2738173a37287a1a0517051503132a0617587a38173a0739753a37287a1537170519541762132a0213021a787a3a2738173a0735073a37287a175a154a132a0) = box27686_23_gram1972_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3a2738173a37287a1a0517051503132a0617587a38173a0739753a37287a1537170519541762132a0213021a787a3a2738173a0735073a37287a175a154a132a0 box27686_23_gram1972_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3 box27686_23_gram1972_run32_eq (box27686_23_gram1972_run64_eq))

def box27686_23_gram1972 : Tree 12 := .close 91 0x7062603232617631603132a063b996b8b39821a798b66175a2732173a372967186217621632198a032a086b996b821a798b6617582a3a273817321738073a37287a182a196718621762132a0984084a721a7617587a382a3a2738273817321738073a37287a182a1762132a0a9409740213021a787a3a2738173a37287a1a0517051503132a0617587a38173a0739753a37287a1537170519541762132a0213021a787a3a2738173a0735073a37287a175a154a132a0
private theorem box27686_23_gram1972_checked : box27686_23_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1971_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1972_run (by decide +kernel)

private def box27686_23_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1971_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_23_gram1973_run0 : Option (Grid 12) := box27686_23_gram1973_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1973_run0_eq : (box27686_23_gram1971_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_23_gram1973_run0 := by decide +kernel

private theorem box27686_23_gram1973_run : box27686_23_gram1971_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_23_gram1973_run0 :=
  box27686_23_gram1973_run0_eq

def box27686_23_gram1973 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_23_gram1973_checked : box27686_23_gram1973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1971_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1973_run (by decide +kernel)

def box27686_23_gram1971 : Tree 12 := .split 33 0x87a3a27332a0a273a073a37232a0a273a073a37232a061a5a273a6537653a372635280a15371403132a032a7a2735273a0739143a07275a15471a371537143717031 1 10 (151290085734442) box27686_23_gram1972 box27686_23_gram1973
private theorem box27686_23_gram1971_checked : box27686_23_gram1971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1970_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1971_run box27686_23_gram1971_left_eq box27686_23_gram1971_right_eq box27686_23_gram1972_checked box27686_23_gram1973_checked

private def box27686_23_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1970_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a72173a072a3717031))).map Grid.toRows)
private def box27686_23_gram1974_run0 : Option (Grid 12) := box27686_23_gram1974_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1974_run0_eq : (box27686_23_gram1970_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a72173a072a3717031)) = box27686_23_gram1974_run0 := by decide +kernel

private theorem box27686_23_gram1974_run : box27686_23_gram1970_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a72173a072a3717031) = box27686_23_gram1974_run0 :=
  box27686_23_gram1974_run0_eq

def box27686_23_gram1974 : Tree 12 := .close 13 0x321021a7a273a37232a02130321032a721a72173a072a3717031
private theorem box27686_23_gram1974_checked : box27686_23_gram1974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1970_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1974_run (by decide +kernel)

def box27686_23_gram1970 : Tree 12 := .split 11 0x637232a076a2a27332a043a7a273a073a072a3717031 1 7 (-37428029159915) box27686_23_gram1971 box27686_23_gram1974
private theorem box27686_23_gram1970_checked : box27686_23_gram1970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1969_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1970_run box27686_23_gram1970_left_eq box27686_23_gram1970_right_eq box27686_23_gram1971_checked box27686_23_gram1974_checked

private def box27686_23_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1969_right.bind (run row27686Orientation.signs 26 0x312032a721a7a273a372a3212130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_23_gram1975_run0 : Option (Grid 12) := box27686_23_gram1975_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1975_run0_eq : (box27686_23_gram1969_right.bind (run row27686Orientation.signs 26 0x312032a721a7a273a372a3212130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031)) = box27686_23_gram1975_run0 := by decide +kernel

private theorem box27686_23_gram1975_run : box27686_23_gram1969_right.bind (run row27686Orientation.signs 26 0x312032a721a7a273a372a3212130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031) = box27686_23_gram1975_run0 :=
  box27686_23_gram1975_run0_eq

def box27686_23_gram1975 : Tree 12 := .close 26 0x312032a721a7a273a372a3212130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031
private theorem box27686_23_gram1975_checked : box27686_23_gram1975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1969_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1975_run (by decide +kernel)

def box27686_23_gram1969 : Tree 12 := .split 2 0x75a1a471 3 7 (78023174260863) box27686_23_gram1970 box27686_23_gram1975
theorem box27686_23_gram1969_checked : box27686_23_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1939_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1969_run box27686_23_gram1969_left_eq box27686_23_gram1969_right_eq box27686_23_gram1970_checked box27686_23_gram1975_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
