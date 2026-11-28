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
private def box27686_25_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2178_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_25_gram2196_run0 : Option (Grid 12) := box27686_25_gram2196_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2196_run0_eq : (box27686_25_gram2178_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_25_gram2196_run0 := by decide +kernel

private theorem box27686_25_gram2196_run : box27686_25_gram2178_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_25_gram2196_run0 :=
  box27686_25_gram2196_run0_eq

private def box27686_25_gram2196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2196_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2196_left : Option (Grid 12) := box27686_25_gram2196_leftRows.map Grid.ofRows
private theorem box27686_25_gram2196_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2196_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2196_left := by decide +kernel

private def box27686_25_gram2196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2196_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2196_right : Option (Grid 12) := box27686_25_gram2196_rightRows.map Grid.ofRows
private theorem box27686_25_gram2196_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2196_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2196_right := by decide +kernel

private def box27686_25_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2196_left.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_25_gram2197_run0 : Option (Grid 12) := box27686_25_gram2197_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2197_run0_eq : (box27686_25_gram2196_left.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_25_gram2197_run0 := by decide +kernel

private theorem box27686_25_gram2197_run : box27686_25_gram2196_left.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_25_gram2197_run0 :=
  box27686_25_gram2197_run0_eq

private def box27686_25_gram2197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2197_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2197_left : Option (Grid 12) := box27686_25_gram2197_leftRows.map Grid.ofRows
private theorem box27686_25_gram2197_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2197_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2197_left := by decide +kernel

private def box27686_25_gram2197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2197_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2197_right : Option (Grid 12) := box27686_25_gram2197_rightRows.map Grid.ofRows
private theorem box27686_25_gram2197_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2197_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2197_right := by decide +kernel

private def box27686_25_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2197_left.bind (run row27686Orientation.signs 14 0x765363723270507354715341403184a743a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram2198_run0 : Option (Grid 12) := box27686_25_gram2198_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2198_run0_eq : (box27686_25_gram2197_left.bind (run row27686Orientation.signs 14 0x765363723270507354715341403184a743a787a375a154a1a471a371)) = box27686_25_gram2198_run0 := by decide +kernel

private theorem box27686_25_gram2198_run : box27686_25_gram2197_left.bind (run row27686Orientation.signs 14 0x765363723270507354715341403184a743a787a375a154a1a471a371) = box27686_25_gram2198_run0 :=
  box27686_25_gram2198_run0_eq

private def box27686_25_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2198_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2198_left : Option (Grid 12) := box27686_25_gram2198_leftRows.map Grid.ofRows
private theorem box27686_25_gram2198_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2198_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2198_left := by decide +kernel

private def box27686_25_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2198_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2198_right : Option (Grid 12) := box27686_25_gram2198_rightRows.map Grid.ofRows
private theorem box27686_25_gram2198_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2198_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2198_right := by decide +kernel

private def box27686_25_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2198_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b6617596718671762198406175762184a061a582738073a62161a58193a27321739753a65376536352954197313270984052739143637270515031403184a0327043a787a3a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2199_run0 : Option (Grid 12) := box27686_25_gram2199_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2199_run0_eq : (box27686_25_gram2198_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b6617596718671762198406175762184a061a582738073a62161a58193a27321739753a65376536352954197313270984052739143637270515031403184a0327043a787a3a0738073a072a371537143717031)) = box27686_25_gram2199_run0 := by decide +kernel

private def box27686_25_gram2199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2199_run0.bind (run row27686Orientation.signs 15 0x71a3a382826186b996b898b6617596718671762198406175762184a061a5))).map Grid.toRows)
private def box27686_25_gram2199_run32 : Option (Grid 12) := box27686_25_gram2199_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2199_run32_eq : (box27686_25_gram2199_run0.bind (run row27686Orientation.signs 15 0x71a3a382826186b996b898b6617596718671762198406175762184a061a5)) = box27686_25_gram2199_run32 := by decide +kernel

private theorem box27686_25_gram2199_run : box27686_25_gram2198_left.bind (run row27686Orientation.signs 47 0x71a3a382826186b996b898b6617596718671762198406175762184a061a582738073a62161a58193a27321739753a65376536352954197313270984052739143637270515031403184a0327043a787a3a0738073a072a371537143717031) = box27686_25_gram2199_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x71a3a382826186b996b898b6617596718671762198406175762184a061a582738073a62161a58193a27321739753a65376536352954197313270984052739143637270515031403184a0327043a787a3a0738073a072a371537143717031 box27686_25_gram2199_run0_eq (box27686_25_gram2199_run32_eq)

def box27686_25_gram2199 : Tree 12 := .close 47 0x71a3a382826186b996b898b6617596718671762198406175762184a061a582738073a62161a58193a27321739753a65376536352954197313270984052739143637270515031403184a0327043a787a3a0738073a072a371537143717031
private theorem box27686_25_gram2199_checked : box27686_25_gram2199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2198_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2199_run (by decide +kernel)

private def box27686_25_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2198_right.bind (run row27686Orientation.signs 14 0x984084a052736372327032a7a073807376536372a371537170313270))).map Grid.toRows)
private def box27686_25_gram2200_run0 : Option (Grid 12) := box27686_25_gram2200_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2200_run0_eq : (box27686_25_gram2198_right.bind (run row27686Orientation.signs 14 0x984084a052736372327032a7a073807376536372a371537170313270)) = box27686_25_gram2200_run0 := by decide +kernel

private theorem box27686_25_gram2200_run : box27686_25_gram2198_right.bind (run row27686Orientation.signs 14 0x984084a052736372327032a7a073807376536372a371537170313270) = box27686_25_gram2200_run0 :=
  box27686_25_gram2200_run0_eq

private def box27686_25_gram2200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2200_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram2200_left : Option (Grid 12) := box27686_25_gram2200_leftRows.map Grid.ofRows
private theorem box27686_25_gram2200_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2200_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram2200_left := by decide +kernel

private def box27686_25_gram2200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2200_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram2200_right : Option (Grid 12) := box27686_25_gram2200_rightRows.map Grid.ofRows
private theorem box27686_25_gram2200_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2200_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram2200_right := by decide +kernel

private def box27686_25_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2200_left.bind (run row27686Orientation.signs 32 0x64a06490a680648086b960a996b898b69675867598a3807385719541973190314031a6218621762198a084a082a021a0a94021a764a561a5a67587a38193a273a073a65376539143a0726072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram2201_run0 : Option (Grid 12) := box27686_25_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2201_run0_eq : (box27686_25_gram2200_left.bind (run row27686Orientation.signs 32 0x64a06490a680648086b960a996b898b69675867598a3807385719541973190314031a6218621762198a084a082a021a0a94021a764a561a5a67587a38193a273a073a65376539143a0726072635275a1a4715471a371537143717031)) = box27686_25_gram2201_run0 := by decide +kernel

private def box27686_25_gram2201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2201_run0.bind (run row27686Orientation.signs 14 0x64a06490a680648086b960a996b898b69675867598a3807385719541))).map Grid.toRows)
private def box27686_25_gram2201_run32 : Option (Grid 12) := box27686_25_gram2201_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2201_run32_eq : (box27686_25_gram2201_run0.bind (run row27686Orientation.signs 14 0x64a06490a680648086b960a996b898b69675867598a3807385719541)) = box27686_25_gram2201_run32 := by decide +kernel

private theorem box27686_25_gram2201_run : box27686_25_gram2200_left.bind (run row27686Orientation.signs 46 0x64a06490a680648086b960a996b898b69675867598a3807385719541973190314031a6218621762198a084a082a021a0a94021a764a561a5a67587a38193a273a073a65376539143a0726072635275a1a4715471a371537143717031) = box27686_25_gram2201_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x64a06490a680648086b960a996b898b69675867598a3807385719541973190314031a6218621762198a084a082a021a0a94021a764a561a5a67587a38193a273a073a65376539143a0726072635275a1a4715471a371537143717031 box27686_25_gram2201_run0_eq (box27686_25_gram2201_run32_eq)

def box27686_25_gram2201 : Tree 12 := .close 46 0x64a06490a680648086b960a996b898b69675867598a3807385719541973190314031a6218621762198a084a082a021a0a94021a764a561a5a67587a38193a273a073a65376539143a0726072635275a1a4715471a371537143717031
private theorem box27686_25_gram2201_checked : box27686_25_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2200_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2201_run (by decide +kernel)

private def box27686_25_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2200_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a38573957185715371954197318621762198a082a0a940213032a721a761a587a38193a273a65376539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram2202_run0 : Option (Grid 12) := box27686_25_gram2202_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2202_run0_eq : (box27686_25_gram2200_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a38573957185715371954197318621762198a082a0a940213032a721a761a587a38193a273a65376539143a072635275a1a4715471a371537143717031)) = box27686_25_gram2202_run0 := by decide +kernel

private def box27686_25_gram2202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2202_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_25_gram2202_run32 : Option (Grid 12) := box27686_25_gram2202_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2202_run32_eq : (box27686_25_gram2202_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_25_gram2202_run32 := by decide +kernel

private theorem box27686_25_gram2202_run : box27686_25_gram2200_right.bind (run row27686Orientation.signs 36 0x86b996b898b69675867598a38573957185715371954197318621762198a082a0a940213032a721a761a587a38193a273a65376539143a072635275a1a4715471a371537143717031) = box27686_25_gram2202_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675867598a38573957185715371954197318621762198a082a0a940213032a721a761a587a38193a273a65376539143a072635275a1a4715471a371537143717031 box27686_25_gram2202_run0_eq (box27686_25_gram2202_run32_eq)

def box27686_25_gram2202 : Tree 12 := .close 36 0x86b996b898b69675867598a38573957185715371954197318621762198a082a0a940213032a721a761a587a38193a273a65376539143a072635275a1a4715471a371537143717031
private theorem box27686_25_gram2202_checked : box27686_25_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2200_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2202_run (by decide +kernel)

def box27686_25_gram2200 : Tree 12 := .split 14 0x984084a052736372327032a7a073807376536372a371537170313270 1 7 (-44146443623975) box27686_25_gram2201 box27686_25_gram2202
private theorem box27686_25_gram2200_checked : box27686_25_gram2200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2198_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2200_run box27686_25_gram2200_left_eq box27686_25_gram2200_right_eq box27686_25_gram2201_checked box27686_25_gram2202_checked

def box27686_25_gram2198 : Tree 12 := .split 14 0x765363723270507354715341403184a743a787a375a154a1a471a371 3 7 (84620895400745) box27686_25_gram2199 box27686_25_gram2200
private theorem box27686_25_gram2198_checked : box27686_25_gram2198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2197_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2198_run box27686_25_gram2198_left_eq box27686_25_gram2198_right_eq box27686_25_gram2199_checked box27686_25_gram2200_checked

private def box27686_25_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2197_right.bind (run row27686Orientation.signs 17 0x32a0a2736372a051503132a0a2735471537132a032a7a273a073507375a1a471a371))).map Grid.toRows)
private def box27686_25_gram2203_run0 : Option (Grid 12) := box27686_25_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2203_run0_eq : (box27686_25_gram2197_right.bind (run row27686Orientation.signs 17 0x32a0a2736372a051503132a0a2735471537132a032a7a273a073507375a1a471a371)) = box27686_25_gram2203_run0 := by decide +kernel

private theorem box27686_25_gram2203_run : box27686_25_gram2197_right.bind (run row27686Orientation.signs 17 0x32a0a2736372a051503132a0a2735471537132a032a7a273a073507375a1a471a371) = box27686_25_gram2203_run0 :=
  box27686_25_gram2203_run0_eq

private def box27686_25_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2203_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2203_left : Option (Grid 12) := box27686_25_gram2203_leftRows.map Grid.ofRows
private theorem box27686_25_gram2203_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2203_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2203_left := by decide +kernel

private def box27686_25_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2203_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2203_right : Option (Grid 12) := box27686_25_gram2203_rightRows.map Grid.ofRows
private theorem box27686_25_gram2203_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2203_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2203_right := by decide +kernel

private def box27686_25_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2203_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6967186217621617582a38193a2738273a372762198a032a0a9409740213021a761a5a27380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2204_run0 : Option (Grid 12) := box27686_25_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2204_run0_eq : (box27686_25_gram2203_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6967186217621617582a38193a2738273a372762198a032a0a9409740213021a761a5a27380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a371537143717031)) = box27686_25_gram2204_run0 := by decide +kernel

private def box27686_25_gram2204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2204_run0.bind (run row27686Orientation.signs 15 0x81628132826186b996b821a798b6967186217621617582a38193a2738273))).map Grid.toRows)
private def box27686_25_gram2204_run32 : Option (Grid 12) := box27686_25_gram2204_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2204_run32_eq : (box27686_25_gram2204_run0.bind (run row27686Orientation.signs 15 0x81628132826186b996b821a798b6967186217621617582a38193a2738273)) = box27686_25_gram2204_run32 := by decide +kernel

private theorem box27686_25_gram2204_run : box27686_25_gram2203_left.bind (run row27686Orientation.signs 47 0x81628132826186b996b821a798b6967186217621617582a38193a2738273a372762198a032a0a9409740213021a761a5a27380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a371537143717031) = box27686_25_gram2204_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x81628132826186b996b821a798b6967186217621617582a38193a2738273a372762198a032a0a9409740213021a761a5a27380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a371537143717031 box27686_25_gram2204_run0_eq (box27686_25_gram2204_run32_eq)

def box27686_25_gram2204 : Tree 12 := .close 47 0x81628132826186b996b821a798b6967186217621617582a38193a2738273a372762198a032a0a9409740213021a761a5a27380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a371537143717031
private theorem box27686_25_gram2204_checked : box27686_25_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2203_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2204_run (by decide +kernel)

private def box27686_25_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2203_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a3729571762198a032a0a94097402130321021a761a5a27380739753a6537653a3726352a05195415031403132a0213032a787a3a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2205_run0 : Option (Grid 12) := box27686_25_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2205_run0_eq : (box27686_25_gram2203_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a3729571762198a032a0a94097402130321021a761a5a27380739753a6537653a3726352a05195415031403132a0213032a787a3a2735273a0739143a072a371537143717031)) = box27686_25_gram2205_run0 := by decide +kernel

private def box27686_25_gram2205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2205_run0.bind (run row27686Orientation.signs 24 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a37295717621))).map Grid.toRows)
private def box27686_25_gram2205_run32 : Option (Grid 12) := box27686_25_gram2205_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2205_run32_eq : (box27686_25_gram2205_run0.bind (run row27686Orientation.signs 24 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a37295717621)) = box27686_25_gram2205_run32 := by decide +kernel

private theorem box27686_25_gram2205_run : box27686_25_gram2203_right.bind (run row27686Orientation.signs 56 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a3729571762198a032a0a94097402130321021a761a5a27380739753a6537653a3726352a05195415031403132a0213032a787a3a2735273a0739143a072a371537143717031) = box27686_25_gram2205_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a3729571762198a032a0a94097402130321021a761a5a27380739753a6537653a3726352a05195415031403132a0213032a787a3a2735273a0739143a072a371537143717031 box27686_25_gram2205_run0_eq (box27686_25_gram2205_run32_eq)

def box27686_25_gram2205 : Tree 12 := .close 56 0x63b996b898b6b3a6ba86a671967186716371a621762163212130321086b921a79675617587a38193a273a3729571762198a032a0a94097402130321021a761a5a27380739753a6537653a3726352a05195415031403132a0213032a787a3a2735273a0739143a072a371537143717031
private theorem box27686_25_gram2205_checked : box27686_25_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2203_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2205_run (by decide +kernel)

def box27686_25_gram2203 : Tree 12 := .split 17 0x32a0a2736372a051503132a0a2735471537132a032a7a273a073507375a1a471a371 3 7 (84620895400745) box27686_25_gram2204 box27686_25_gram2205
private theorem box27686_25_gram2203_checked : box27686_25_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2197_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2203_run box27686_25_gram2203_left_eq box27686_25_gram2203_right_eq box27686_25_gram2204_checked box27686_25_gram2205_checked

def box27686_25_gram2197 : Tree 12 := .split 2 0xa0727031 1 10 (129203739988456) box27686_25_gram2198 box27686_25_gram2203
private theorem box27686_25_gram2197_checked : box27686_25_gram2197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2196_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2197_run box27686_25_gram2197_left_eq box27686_25_gram2197_right_eq box27686_25_gram2198_checked box27686_25_gram2203_checked

private def box27686_25_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2196_right.bind (run row27686Orientation.signs 11 0x32a0a27321733270a073a07260725471a37143717031))).map Grid.toRows)
private def box27686_25_gram2206_run0 : Option (Grid 12) := box27686_25_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2206_run0_eq : (box27686_25_gram2196_right.bind (run row27686Orientation.signs 11 0x32a0a27321733270a073a07260725471a37143717031)) = box27686_25_gram2206_run0 := by decide +kernel

private theorem box27686_25_gram2206_run : box27686_25_gram2196_right.bind (run row27686Orientation.signs 11 0x32a0a27321733270a073a07260725471a37143717031) = box27686_25_gram2206_run0 :=
  box27686_25_gram2206_run0_eq

private def box27686_25_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2206_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2206_left : Option (Grid 12) := box27686_25_gram2206_leftRows.map Grid.ofRows
private theorem box27686_25_gram2206_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2206_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2206_left := by decide +kernel

private def box27686_25_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2206_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2206_right : Option (Grid 12) := box27686_25_gram2206_rightRows.map Grid.ofRows
private theorem box27686_25_gram2206_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2206_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2206_right := by decide +kernel

private def box27686_25_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2206_left.bind (run row27686Orientation.signs 11 0x635232a06320a27352735371a07375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram2207_run0 : Option (Grid 12) := box27686_25_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2207_run0_eq : (box27686_25_gram2206_left.bind (run row27686Orientation.signs 11 0x635232a06320a27352735371a07375a154a1a471a371)) = box27686_25_gram2207_run0 := by decide +kernel

private theorem box27686_25_gram2207_run : box27686_25_gram2206_left.bind (run row27686Orientation.signs 11 0x635232a06320a27352735371a07375a154a1a471a371) = box27686_25_gram2207_run0 :=
  box27686_25_gram2207_run0_eq

private def box27686_25_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2207_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2207_left : Option (Grid 12) := box27686_25_gram2207_leftRows.map Grid.ofRows
private theorem box27686_25_gram2207_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2207_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2207_left := by decide +kernel

private def box27686_25_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2207_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2207_right : Option (Grid 12) := box27686_25_gram2207_rightRows.map Grid.ofRows
private theorem box27686_25_gram2207_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2207_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2207_right := by decide +kernel

private def box27686_25_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2207_left.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a098406175817321738073975387a19541762184a032a0974084a721a761a5a273817321738073a65376539143635287a1403132a043a787a3a2735273a073a072a37153717031))).map Grid.toRows)
private def box27686_25_gram2208_run0 : Option (Grid 12) := box27686_25_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2208_run0_eq : (box27686_25_gram2207_left.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a098406175817321738073975387a19541762184a032a0974084a721a761a5a273817321738073a65376539143635287a1403132a043a787a3a2735273a073a072a37153717031)) = box27686_25_gram2208_run0 := by decide +kernel

private def box27686_25_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2208_run0.bind (run row27686Orientation.signs 24 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a0984061758173))).map Grid.toRows)
private def box27686_25_gram2208_run32 : Option (Grid 12) := box27686_25_gram2208_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2208_run32_eq : (box27686_25_gram2208_run0.bind (run row27686Orientation.signs 24 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a0984061758173)) = box27686_25_gram2208_run32 := by decide +kernel

private theorem box27686_25_gram2208_run : box27686_25_gram2207_left.bind (run row27686Orientation.signs 56 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a098406175817321738073975387a19541762184a032a0974084a721a761a5a273817321738073a65376539143635287a1403132a043a787a3a2735273a073a072a37153717031) = box27686_25_gram2208_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a098406175817321738073975387a19541762184a032a0974084a721a761a5a273817321738073a65376539143635287a1403132a043a787a3a2735273a073a072a37153717031 box27686_25_gram2208_run0_eq (box27686_25_gram2208_run32_eq)

def box27686_25_gram2208 : Tree 12 := .close 56 0x7632768186b963b996b8b39898b696756175867163717621984086b996b898b6967561758671762184a098406175817321738073975387a19541762184a032a0974084a721a761a5a273817321738073a65376539143635287a1403132a043a787a3a2735273a073a072a37153717031
private theorem box27686_25_gram2208_checked : box27686_25_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2207_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2208_run (by decide +kernel)

private def box27686_25_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2207_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617586719541762198a0a9409740213021a76175a2738273817380739753914387a195414031762132a0213043a732a721a761a587a3a273a073a65376539143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2209_run0 : Option (Grid 12) := box27686_25_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2209_run0_eq : (box27686_25_gram2207_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617586719541762198a0a9409740213021a76175a2738273817380739753914387a195414031762132a0213043a732a721a761a587a3a273a073a65376539143a072a371537143717031)) = box27686_25_gram2209_run0 := by decide +kernel

private def box27686_25_gram2209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2209_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b69675617586719541762198a0))).map Grid.toRows)
private def box27686_25_gram2209_run32 : Option (Grid 12) := box27686_25_gram2209_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2209_run32_eq : (box27686_25_gram2209_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b69675617586719541762198a0)) = box27686_25_gram2209_run32 := by decide +kernel

private theorem box27686_25_gram2209_run : box27686_25_gram2207_right.bind (run row27686Orientation.signs 42 0x826186b996b898b69675617586719541762198a0a9409740213021a76175a2738273817380739753914387a195414031762132a0213043a732a721a761a587a3a273a073a65376539143a072a371537143717031) = box27686_25_gram2209_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b69675617586719541762198a0a9409740213021a76175a2738273817380739753914387a195414031762132a0213043a732a721a761a587a3a273a073a65376539143a072a371537143717031 box27686_25_gram2209_run0_eq (box27686_25_gram2209_run32_eq)

def box27686_25_gram2209 : Tree 12 := .close 42 0x826186b996b898b69675617586719541762198a0a9409740213021a76175a2738273817380739753914387a195414031762132a0213043a732a721a761a587a3a273a073a65376539143a072a371537143717031
private theorem box27686_25_gram2209_checked : box27686_25_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2207_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2209_run (by decide +kernel)

def box27686_25_gram2207 : Tree 12 := .split 11 0x635232a06320a27352735371a07375a154a1a471a371 3 7 (84620895400745) box27686_25_gram2208 box27686_25_gram2209
private theorem box27686_25_gram2207_checked : box27686_25_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2206_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2207_run box27686_25_gram2207_left_eq box27686_25_gram2207_right_eq box27686_25_gram2208_checked box27686_25_gram2209_checked

private def box27686_25_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2206_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a271a3212130321021a7a273a37232a02130321032a721a7a273a073a371))).map Grid.toRows)
private def box27686_25_gram2210_run0 : Option (Grid 12) := box27686_25_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2210_run0_eq : (box27686_25_gram2206_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a271a3212130321021a7a273a37232a02130321032a721a7a273a073a371)) = box27686_25_gram2210_run0 := by decide +kernel

private theorem box27686_25_gram2210_run : box27686_25_gram2206_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a271a3212130321021a7a273a37232a02130321032a721a7a273a073a371) = box27686_25_gram2210_run0 :=
  box27686_25_gram2210_run0_eq

def box27686_25_gram2210 : Tree 12 := .close 20 0x312032a721a7a273a372a271a3212130321021a7a273a37232a02130321032a721a7a273a073a371
private theorem box27686_25_gram2210_checked : box27686_25_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2206_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2210_run (by decide +kernel)

def box27686_25_gram2206 : Tree 12 := .split 11 0x32a0a27321733270a073a07260725471a37143717031 1 10 (129203739988456) box27686_25_gram2207 box27686_25_gram2210
private theorem box27686_25_gram2206_checked : box27686_25_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2196_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2206_run box27686_25_gram2206_left_eq box27686_25_gram2206_right_eq box27686_25_gram2207_checked box27686_25_gram2210_checked

def box27686_25_gram2196 : Tree 12 := .split 2 0x43a7a371 1 7 (-38475957199676) box27686_25_gram2197 box27686_25_gram2206
theorem box27686_25_gram2196_checked : box27686_25_gram2196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2178_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2196_run box27686_25_gram2196_left_eq box27686_25_gram2196_right_eq box27686_25_gram2197_checked box27686_25_gram2206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
