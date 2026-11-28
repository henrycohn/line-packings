module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_5_gram7_run : box27658_5_gram3_right.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram3_right :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram3_right

private def box27658_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram3_right 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27658_5_gram7_left : Option (Grid 12) := box27658_5_gram7_leftRows.map Grid.ofRows
private theorem box27658_5_gram7_left_eq : splitChild? row27658Orientation.signs box27658_5_gram3_right 0 0 0 7 (42361172280489) false = box27658_5_gram7_left := by decide +kernel

private def box27658_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram3_right 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27658_5_gram7_right : Option (Grid 12) := box27658_5_gram7_rightRows.map Grid.ofRows
private theorem box27658_5_gram7_right_eq : splitChild? row27658Orientation.signs box27658_5_gram3_right 0 0 0 7 (42361172280489) true = box27658_5_gram7_right := by decide +kernel

private def box27658_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram7_left.bind (run row27658Orientation.signs 8 0x51707130705150212130507371307320))).map Grid.toRows)
private def box27658_5_gram8_run0 : Option (Grid 12) := box27658_5_gram8_run0Rows.map Grid.ofRows
private theorem box27658_5_gram8_run0_eq : (box27658_5_gram7_left.bind (run row27658Orientation.signs 8 0x51707130705150212130507371307320)) = box27658_5_gram8_run0 := by decide +kernel

private theorem box27658_5_gram8_run : box27658_5_gram7_left.bind (run row27658Orientation.signs 8 0x51707130705150212130507371307320) = box27658_5_gram8_run0 :=
  box27658_5_gram8_run0_eq

def box27658_5_gram8 : Tree 12 := .close 8 0x51707130705150212130507371307320
private theorem box27658_5_gram8_checked : box27658_5_gram8.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram8_run (by decide +kernel)

private def box27658_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram7_right.bind (run row27658Orientation.signs 6 0x502121303210213091743270))).map Grid.toRows)
private def box27658_5_gram9_run0 : Option (Grid 12) := box27658_5_gram9_run0Rows.map Grid.ofRows
private theorem box27658_5_gram9_run0_eq : (box27658_5_gram7_right.bind (run row27658Orientation.signs 6 0x502121303210213091743270)) = box27658_5_gram9_run0 := by decide +kernel

private theorem box27658_5_gram9_run : box27658_5_gram7_right.bind (run row27658Orientation.signs 6 0x502121303210213091743270) = box27658_5_gram9_run0 :=
  box27658_5_gram9_run0_eq

private def box27658_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram9_run0 0 0 1 7 (-121024528103997) false).map Grid.toRows)
private def box27658_5_gram9_left : Option (Grid 12) := box27658_5_gram9_leftRows.map Grid.ofRows
private theorem box27658_5_gram9_left_eq : splitChild? row27658Orientation.signs box27658_5_gram9_run0 0 0 1 7 (-121024528103997) false = box27658_5_gram9_left := by decide +kernel

private def box27658_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram9_run0 0 0 1 7 (-121024528103997) true).map Grid.toRows)
private def box27658_5_gram9_right : Option (Grid 12) := box27658_5_gram9_rightRows.map Grid.ofRows
private theorem box27658_5_gram9_right_eq : splitChild? row27658Orientation.signs box27658_5_gram9_run0 0 0 1 7 (-121024528103997) true = box27658_5_gram9_right := by decide +kernel

private def box27658_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram9_left.bind (run row27658Orientation.signs 13 0xb083b384a4514051435091749173807354714371827180717310))).map Grid.toRows)
private def box27658_5_gram10_run0 : Option (Grid 12) := box27658_5_gram10_run0Rows.map Grid.ofRows
private theorem box27658_5_gram10_run0_eq : (box27658_5_gram9_left.bind (run row27658Orientation.signs 13 0xb083b384a4514051435091749173807354714371827180717310)) = box27658_5_gram10_run0 := by decide +kernel

private theorem box27658_5_gram10_run : box27658_5_gram9_left.bind (run row27658Orientation.signs 13 0xb083b384a4514051435091749173807354714371827180717310) = box27658_5_gram10_run0 :=
  box27658_5_gram10_run0_eq

private def box27658_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram10_run0 0 0 0 7 (54049981301890) false).map Grid.toRows)
private def box27658_5_gram10_left : Option (Grid 12) := box27658_5_gram10_leftRows.map Grid.ofRows
private theorem box27658_5_gram10_left_eq : splitChild? row27658Orientation.signs box27658_5_gram10_run0 0 0 0 7 (54049981301890) false = box27658_5_gram10_left := by decide +kernel

private def box27658_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram10_run0 0 0 0 7 (54049981301890) true).map Grid.toRows)
private def box27658_5_gram10_right : Option (Grid 12) := box27658_5_gram10_rightRows.map Grid.ofRows
private theorem box27658_5_gram10_right_eq : splitChild? row27658Orientation.signs box27658_5_gram10_run0 0 0 0 7 (54049981301890) true = box27658_5_gram10_right := by decide +kernel

private def box27658_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram10_left.bind (run row27658Orientation.signs 32 0x63977632639776322130321063979573907380737632735097402130321090735021b29092707350974021303210b184b084b19390734051502191707350974021303210b38490738073507143509740213050734071532132707320))).map Grid.toRows)
private def box27658_5_gram11_run0 : Option (Grid 12) := box27658_5_gram11_run0Rows.map Grid.ofRows
private theorem box27658_5_gram11_run0_eq : (box27658_5_gram10_left.bind (run row27658Orientation.signs 32 0x63977632639776322130321063979573907380737632735097402130321090735021b29092707350974021303210b184b084b19390734051502191707350974021303210b38490738073507143509740213050734071532132707320)) = box27658_5_gram11_run0 := by decide +kernel

private def box27658_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram11_run0.bind (run row27658Orientation.signs 14 0x63977632639776322130321063979573907380737632735097402130))).map Grid.toRows)
private def box27658_5_gram11_run32 : Option (Grid 12) := box27658_5_gram11_run32Rows.map Grid.ofRows
private theorem box27658_5_gram11_run32_eq : (box27658_5_gram11_run0.bind (run row27658Orientation.signs 14 0x63977632639776322130321063979573907380737632735097402130)) = box27658_5_gram11_run32 := by decide +kernel

private theorem box27658_5_gram11_run : box27658_5_gram10_left.bind (run row27658Orientation.signs 46 0x63977632639776322130321063979573907380737632735097402130321090735021b29092707350974021303210b184b084b19390734051502191707350974021303210b38490738073507143509740213050734071532132707320) = box27658_5_gram11_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x63977632639776322130321063979573907380737632735097402130321090735021b29092707350974021303210b184b084b19390734051502191707350974021303210b38490738073507143509740213050734071532132707320 box27658_5_gram11_run0_eq (box27658_5_gram11_run32_eq)

private def box27658_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram11_run32 0 0 1 7 (-129768416842635) false).map Grid.toRows)
private def box27658_5_gram11_left : Option (Grid 12) := box27658_5_gram11_leftRows.map Grid.ofRows
private theorem box27658_5_gram11_left_eq : splitChild? row27658Orientation.signs box27658_5_gram11_run32 0 0 1 7 (-129768416842635) false = box27658_5_gram11_left := by decide +kernel

private def box27658_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram11_run32 0 0 1 7 (-129768416842635) true).map Grid.toRows)
private def box27658_5_gram11_right : Option (Grid 12) := box27658_5_gram11_rightRows.map Grid.ofRows
private theorem box27658_5_gram11_right_eq : splitChild? row27658Orientation.signs box27658_5_gram11_run32 0 0 1 7 (-129768416842635) true = box27658_5_gram11_right := by decide +kernel

private def box27658_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram11_left.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296a175b3849073763261329270a9509740b540954043106397a796b084907376324051a9509740954053106397a0527632b2815471437182715271807150714071))).map Grid.toRows)
private def box27658_5_gram12_run0 : Option (Grid 12) := box27658_5_gram12_run0Rows.map Grid.ofRows
private theorem box27658_5_gram12_run0_eq : (box27658_5_gram11_left.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296a175b3849073763261329270a9509740b540954043106397a796b084907376324051a9509740954053106397a0527632b2815471437182715271807150714071)) = box27658_5_gram12_run0 := by decide +kernel

private def box27658_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram12_run0.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296))).map Grid.toRows)
private def box27658_5_gram12_run32 : Option (Grid 12) := box27658_5_gram12_run32Rows.map Grid.ofRows
private theorem box27658_5_gram12_run32_eq : (box27658_5_gram12_run0.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296)) = box27658_5_gram12_run32 := by decide +kernel

private def box27658_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram12_run32.bind (run row27658Orientation.signs 17 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496))).map Grid.toRows)
private def box27658_5_gram12_run64 : Option (Grid 12) := box27658_5_gram12_run64Rows.map Grid.ofRows
private theorem box27658_5_gram12_run64_eq : (box27658_5_gram12_run32.bind (run row27658Orientation.signs 17 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496)) = box27658_5_gram12_run64 := by decide +kernel

private theorem box27658_5_gram12_run : box27658_5_gram11_left.bind (run row27658Orientation.signs 81 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296a175b3849073763261329270a9509740b540954043106397a796b084907376324051a9509740954053106397a0527632b2815471437182715271807150714071) = box27658_5_gram12_run64 :=
  run_from_eq row27658Orientation.signs 32 49 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296a175b3849073763261329270a9509740b540954043106397a796b084907376324051a9509740954053106397a0527632b2815471437182715271807150714071 box27658_5_gram12_run0_eq (run_from_eq row27658Orientation.signs 32 17 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296 box27658_5_gram12_run32_eq (box27658_5_gram12_run64_eq))

def box27658_5_gram12 : Tree 12 := .close 81 0x21a8a296a175a8b4a763a453a952a3527632a261a82192709540a8b9a3b96397a496b3a5a475a175a763a263a7536453a952a35276326132a261974065baa3b96397a1759073a76376326132b621a32198709270a95097409540a3b9a3976397a296a175b3849073763261329270a9509740b540954043106397a796b084907376324051a9509740954053106397a0527632b2815471437182715271807150714071
private theorem box27658_5_gram12_checked : box27658_5_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram12_run (by decide +kernel)

private def box27658_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram11_right.bind (run row27658Orientation.signs 32 0xa162a152615261323270a25021307310321065ba63975287a296a0b4b0849273807376327051405185415021b69085708470a950a4509740b54095408540213063976097b084827390738073a052763254715071407132707310))).map Grid.toRows)
private def box27658_5_gram13_run0 : Option (Grid 12) := box27658_5_gram13_run0Rows.map Grid.ofRows
private theorem box27658_5_gram13_run0_eq : (box27658_5_gram11_right.bind (run row27658Orientation.signs 32 0xa162a152615261323270a25021307310321065ba63975287a296a0b4b0849273807376327051405185415021b69085708470a950a4509740b54095408540213063976097b084827390738073a052763254715071407132707310)) = box27658_5_gram13_run0 := by decide +kernel

private def box27658_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram13_run0.bind (run row27658Orientation.signs 13 0xa162a152615261323270a25021307310321065ba63975287a296))).map Grid.toRows)
private def box27658_5_gram13_run32 : Option (Grid 12) := box27658_5_gram13_run32Rows.map Grid.ofRows
private theorem box27658_5_gram13_run32_eq : (box27658_5_gram13_run0.bind (run row27658Orientation.signs 13 0xa162a152615261323270a25021307310321065ba63975287a296)) = box27658_5_gram13_run32 := by decide +kernel

private theorem box27658_5_gram13_run : box27658_5_gram11_right.bind (run row27658Orientation.signs 45 0xa162a152615261323270a25021307310321065ba63975287a296a0b4b0849273807376327051405185415021b69085708470a950a4509740b54095408540213063976097b084827390738073a052763254715071407132707310) = box27658_5_gram13_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xa162a152615261323270a25021307310321065ba63975287a296a0b4b0849273807376327051405185415021b69085708470a950a4509740b54095408540213063976097b084827390738073a052763254715071407132707310 box27658_5_gram13_run0_eq (box27658_5_gram13_run32_eq)

def box27658_5_gram13 : Tree 12 := .close 45 0xa162a152615261323270a25021307310321065ba63975287a296a0b4b0849273807376327051405185415021b69085708470a950a4509740b54095408540213063976097b084827390738073a052763254715071407132707310
private theorem box27658_5_gram13_checked : box27658_5_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram13_run (by decide +kernel)

def box27658_5_gram11 : Tree 12 := .split 46 0x63977632639776322130321063979573907380737632735097402130321090735021b29092707350974021303210b184b084b19390734051502191707350974021303210b38490738073507143509740213050734071532132707320 1 7 (-129768416842635) box27658_5_gram12 box27658_5_gram13
private theorem box27658_5_gram11_checked : box27658_5_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram11_run box27658_5_gram11_left_eq box27658_5_gram11_right_eq box27658_5_gram12_checked box27658_5_gram13_checked

private def box27658_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram10_right.bind (run row27658Orientation.signs 28 0x9740b38490734031437097409073405140315021437097402130321090734051403150214370213050738672807140314370327097407310))).map Grid.toRows)
private def box27658_5_gram14_run0 : Option (Grid 12) := box27658_5_gram14_run0Rows.map Grid.ofRows
private theorem box27658_5_gram14_run0_eq : (box27658_5_gram10_right.bind (run row27658Orientation.signs 28 0x9740b38490734031437097409073405140315021437097402130321090734051403150214370213050738672807140314370327097407310)) = box27658_5_gram14_run0 := by decide +kernel

private theorem box27658_5_gram14_run : box27658_5_gram10_right.bind (run row27658Orientation.signs 28 0x9740b38490734031437097409073405140315021437097402130321090734051403150214370213050738672807140314370327097407310) = box27658_5_gram14_run0 :=
  box27658_5_gram14_run0_eq

private def box27658_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram14_run0 0 0 1 7 (-129768416842635) false).map Grid.toRows)
private def box27658_5_gram14_left : Option (Grid 12) := box27658_5_gram14_leftRows.map Grid.ofRows
private theorem box27658_5_gram14_left_eq : splitChild? row27658Orientation.signs box27658_5_gram14_run0 0 0 1 7 (-129768416842635) false = box27658_5_gram14_left := by decide +kernel

private def box27658_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram14_run0 0 0 1 7 (-129768416842635) true).map Grid.toRows)
private def box27658_5_gram14_right : Option (Grid 12) := box27658_5_gram14_rightRows.map Grid.ofRows
private theorem box27658_5_gram14_right_eq : splitChild? row27658Orientation.signs box27658_5_gram14_run0 0 0 1 7 (-129768416842635) true = box27658_5_gram14_right := by decide +kernel

private def box27658_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram14_left.bind (run row27658Orientation.signs 32 0x639776326397763263977632974065ba6397b287907376324031b79043709740b540b384b0849073507340314370405153414031502143702130a175b184b1939173807354714371827180714031437032707310))).map Grid.toRows)
private def box27658_5_gram15_run0 : Option (Grid 12) := box27658_5_gram15_run0Rows.map Grid.ofRows
private theorem box27658_5_gram15_run0_eq : (box27658_5_gram14_left.bind (run row27658Orientation.signs 32 0x639776326397763263977632974065ba6397b287907376324031b79043709740b540b384b0849073507340314370405153414031502143702130a175b184b1939173807354714371827180714031437032707310)) = box27658_5_gram15_run0 := by decide +kernel

private def box27658_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram15_run0.bind (run row27658Orientation.signs 10 0x639776326397763263977632974065ba6397b287))).map Grid.toRows)
private def box27658_5_gram15_run32 : Option (Grid 12) := box27658_5_gram15_run32Rows.map Grid.ofRows
private theorem box27658_5_gram15_run32_eq : (box27658_5_gram15_run0.bind (run row27658Orientation.signs 10 0x639776326397763263977632974065ba6397b287)) = box27658_5_gram15_run32 := by decide +kernel

private theorem box27658_5_gram15_run : box27658_5_gram14_left.bind (run row27658Orientation.signs 42 0x639776326397763263977632974065ba6397b287907376324031b79043709740b540b384b0849073507340314370405153414031502143702130a175b184b1939173807354714371827180714031437032707310) = box27658_5_gram15_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x639776326397763263977632974065ba6397b287907376324031b79043709740b540b384b0849073507340314370405153414031502143702130a175b184b1939173807354714371827180714031437032707310 box27658_5_gram15_run0_eq (box27658_5_gram15_run32_eq)

private def box27658_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram15_run32 0 0 0 7 (59894385812591) false).map Grid.toRows)
private def box27658_5_gram15_left : Option (Grid 12) := box27658_5_gram15_leftRows.map Grid.ofRows
private theorem box27658_5_gram15_left_eq : splitChild? row27658Orientation.signs box27658_5_gram15_run32 0 0 0 7 (59894385812591) false = box27658_5_gram15_left := by decide +kernel

private def box27658_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram15_run32 0 0 0 7 (59894385812591) true).map Grid.toRows)
private def box27658_5_gram15_right : Option (Grid 12) := box27658_5_gram15_rightRows.map Grid.ofRows
private theorem box27658_5_gram15_right_eq : splitChild? row27658Orientation.signs box27658_5_gram15_run32 0 0 0 7 (59894385812591) true = box27658_5_gram15_right := by decide +kernel

private def box27658_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram15_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621437092709170a9509740b54095406397b296b6a5b384b084957365735273907380735073a05276326132b2814051534140315021437092703270217097407310))).map Grid.toRows)
private def box27658_5_gram16_run0 : Option (Grid 12) := box27658_5_gram16_run0Rows.map Grid.ofRows
private theorem box27658_5_gram16_run0_eq : (box27658_5_gram15_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621437092709170a9509740b54095406397b296b6a5b384b084957365735273907380735073a05276326132b2814051534140315021437092703270217097407310)) = box27658_5_gram16_run0 := by decide +kernel

private def box27658_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram16_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621))).map Grid.toRows)
private def box27658_5_gram16_run32 : Option (Grid 12) := box27658_5_gram16_run32Rows.map Grid.ofRows
private theorem box27658_5_gram16_run32_eq : (box27658_5_gram16_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621)) = box27658_5_gram16_run32 := by decide +kernel

private def box27658_5_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram16_run32.bind (run row27658Orientation.signs 6 0x21b8b1a6b6a5b2a5a17565a3))).map Grid.toRows)
private def box27658_5_gram16_run64 : Option (Grid 12) := box27658_5_gram16_run64Rows.map Grid.ofRows
private theorem box27658_5_gram16_run64_eq : (box27658_5_gram16_run32.bind (run row27658Orientation.signs 6 0x21b8b1a6b6a5b2a5a17565a3)) = box27658_5_gram16_run64 := by decide +kernel

private theorem box27658_5_gram16_run : box27658_5_gram15_left.bind (run row27658Orientation.signs 70 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621437092709170a9509740b54095406397b296b6a5b384b084957365735273907380735073a05276326132b2814051534140315021437092703270217097407310) = box27658_5_gram16_run64 :=
  run_from_eq row27658Orientation.signs 32 38 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621437092709170a9509740b54095406397b296b6a5b384b084957365735273907380735073a05276326132b2814051534140315021437092703270217097407310 box27658_5_gram16_run0_eq (run_from_eq row27658Orientation.signs 32 6 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621 box27658_5_gram16_run32_eq (box27658_5_gram16_run64_eq))

def box27658_5_gram16 : Tree 12 := .close 70 0x21b8b1a6b6a5b2a5a17565a3b593b68365735273a763a263b352a352615276326132b281b2615341954065baa3b9a3976397a296b6a5b384b1939573657391739073b15276326132b6218621437092709170a9509740b54095406397b296b6a5b384b084957365735273907380735073a05276326132b2814051534140315021437092703270217097407310
private theorem box27658_5_gram16_checked : box27658_5_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram16_run (by decide +kernel)

private def box27658_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram15_right.bind (run row27658Orientation.signs 32 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a26153418621437091709740b54095402130a3b96397a9b6b6a5b2a5a265a165b384b084b1936573827352739173617390737632613280715071a351534140314370327097407310))).map Grid.toRows)
private def box27658_5_gram17_run0 : Option (Grid 12) := box27658_5_gram17_run0Rows.map Grid.ofRows
private theorem box27658_5_gram17_run0_eq : (box27658_5_gram15_right.bind (run row27658Orientation.signs 32 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a26153418621437091709740b54095402130a3b96397a9b6b6a5b2a5a265a165b384b084b1936573827352739173617390737632613280715071a351534140314370327097407310)) = box27658_5_gram17_run0 := by decide +kernel

private def box27658_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram17_run0.bind (run row27658Orientation.signs 21 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a261534186214370))).map Grid.toRows)
private def box27658_5_gram17_run32 : Option (Grid 12) := box27658_5_gram17_run32Rows.map Grid.ofRows
private theorem box27658_5_gram17_run32_eq : (box27658_5_gram17_run0.bind (run row27658Orientation.signs 21 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a261534186214370)) = box27658_5_gram17_run32 := by decide +kernel

private theorem box27658_5_gram17_run : box27658_5_gram15_right.bind (run row27658Orientation.signs 53 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a26153418621437091709740b54095402130a3b96397a9b6b6a5b2a5a265a165b384b084b1936573827352739173617390737632613280715071a351534140314370327097407310) = box27658_5_gram17_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a26153418621437091709740b54095402130a3b96397a9b6b6a5b2a5a265a165b384b084b1936573827352739173617390737632613280715071a351534140314370327097407310 box27658_5_gram17_run0_eq (box27658_5_gram17_run32_eq)

def box27658_5_gram17 : Tree 12 := .close 53 0xb1a6b6a5a17565a3b593b193b683957365739173a763b352a35276326132b281b261a26153418621437091709740b54095402130a3b96397a9b6b6a5b2a5a265a165b384b084b1936573827352739173617390737632613280715071a351534140314370327097407310
private theorem box27658_5_gram17_checked : box27658_5_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram17_run (by decide +kernel)

def box27658_5_gram15 : Tree 12 := .split 42 0x639776326397763263977632974065ba6397b287907376324031b79043709740b540b384b0849073507340314370405153414031502143702130a175b184b1939173807354714371827180714031437032707310 0 7 (59894385812591) box27658_5_gram16 box27658_5_gram17
private theorem box27658_5_gram15_checked : box27658_5_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram15_run box27658_5_gram15_left_eq box27658_5_gram15_right_eq box27658_5_gram16_checked box27658_5_gram17_checked

private def box27658_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram14_right.bind (run row27658Orientation.signs 24 0xb2909270a9509540b184b1939073915292709170974042514051854195403210b084a052547152715071407150212170))).map Grid.toRows)
private def box27658_5_gram18_run0 : Option (Grid 12) := box27658_5_gram18_run0Rows.map Grid.ofRows
private theorem box27658_5_gram18_run0_eq : (box27658_5_gram14_right.bind (run row27658Orientation.signs 24 0xb2909270a9509540b184b1939073915292709170974042514051854195403210b084a052547152715071407150212170)) = box27658_5_gram18_run0 := by decide +kernel

private theorem box27658_5_gram18_run : box27658_5_gram14_right.bind (run row27658Orientation.signs 24 0xb2909270a9509540b184b1939073915292709170974042514051854195403210b084a052547152715071407150212170) = box27658_5_gram18_run0 :=
  box27658_5_gram18_run0_eq

private def box27658_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram18_run0 0 0 0 7 (59894385812591) false).map Grid.toRows)
private def box27658_5_gram18_left : Option (Grid 12) := box27658_5_gram18_leftRows.map Grid.ofRows
private theorem box27658_5_gram18_left_eq : splitChild? row27658Orientation.signs box27658_5_gram18_run0 0 0 0 7 (59894385812591) false = box27658_5_gram18_left := by decide +kernel

private def box27658_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram18_run0 0 0 0 7 (59894385812591) true).map Grid.toRows)
private def box27658_5_gram18_right : Option (Grid 12) := box27658_5_gram18_rightRows.map Grid.ofRows
private theorem box27658_5_gram18_right_eq : splitChild? row27658Orientation.signs box27658_5_gram18_run0 0 0 0 7 (59894385812591) true = box27658_5_gram18_right := by decide +kernel

private def box27658_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram18_left.bind (run row27658Orientation.signs 32 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321b290987084709270827042709170a950a45098409740b540954032106397a296b08490738073a05276326132b281527150714071502192703270217097407310))).map Grid.toRows)
private def box27658_5_gram19_run0 : Option (Grid 12) := box27658_5_gram19_run0Rows.map Grid.ofRows
private theorem box27658_5_gram19_run0_eq : (box27658_5_gram18_left.bind (run row27658Orientation.signs 32 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321b290987084709270827042709170a950a45098409740b540954032106397a296b08490738073a05276326132b281527150714071502192703270217097407310)) = box27658_5_gram19_run0 := by decide +kernel

private def box27658_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram19_run0.bind (run row27658Orientation.signs 25 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321))).map Grid.toRows)
private def box27658_5_gram19_run32 : Option (Grid 12) := box27658_5_gram19_run32Rows.map Grid.ofRows
private theorem box27658_5_gram19_run32_eq : (box27658_5_gram19_run0.bind (run row27658Orientation.signs 25 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321)) = box27658_5_gram19_run32 := by decide +kernel

private theorem box27658_5_gram19_run : box27658_5_gram18_left.bind (run row27658Orientation.signs 57 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321b290987084709270827042709170a950a45098409740b540954032106397a296b08490738073a05276326132b281527150714071502192703270217097407310) = box27658_5_gram19_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321b290987084709270827042709170a950a45098409740b540954032106397a296b08490738073a05276326132b281527150714071502192703270217097407310 box27658_5_gram19_run0_eq (box27658_5_gram19_run32_eq)

def box27658_5_gram19 : Tree 12 := .close 57 0x218686a5a8b4a45261526532a82186218570a4708470854065baa8b96397a796a296a0b4b0848193a15276324051b6215321b290987084709270827042709170a950a45098409740b540954032106397a296b08490738073a05276326132b281527150714071502192703270217097407310
private theorem box27658_5_gram19_checked : box27658_5_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram19_run (by decide +kernel)

private def box27658_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram18_right.bind (run row27658Orientation.signs 32 0xb295926565a3b593b253b5a295a2a952b352a3526532b2a1b2819540a3b9a296b2a5a952b152a1529270a296b2a5b593907353419270a95097409540a296b3849073b28152715021437092703270217097407310))).map Grid.toRows)
private def box27658_5_gram20_run0 : Option (Grid 12) := box27658_5_gram20_run0Rows.map Grid.ofRows
private theorem box27658_5_gram20_run0_eq : (box27658_5_gram18_right.bind (run row27658Orientation.signs 32 0xb295926565a3b593b253b5a295a2a952b352a3526532b2a1b2819540a3b9a296b2a5a952b152a1529270a296b2a5b593907353419270a95097409540a296b3849073b28152715021437092703270217097407310)) = box27658_5_gram20_run0 := by decide +kernel

private def box27658_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram20_run0.bind (run row27658Orientation.signs 10 0xb295926565a3b593b253b5a295a2a952b352a352))).map Grid.toRows)
private def box27658_5_gram20_run32 : Option (Grid 12) := box27658_5_gram20_run32Rows.map Grid.ofRows
private theorem box27658_5_gram20_run32_eq : (box27658_5_gram20_run0.bind (run row27658Orientation.signs 10 0xb295926565a3b593b253b5a295a2a952b352a352)) = box27658_5_gram20_run32 := by decide +kernel

private theorem box27658_5_gram20_run : box27658_5_gram18_right.bind (run row27658Orientation.signs 42 0xb295926565a3b593b253b5a295a2a952b352a3526532b2a1b2819540a3b9a296b2a5a952b152a1529270a296b2a5b593907353419270a95097409540a296b3849073b28152715021437092703270217097407310) = box27658_5_gram20_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xb295926565a3b593b253b5a295a2a952b352a3526532b2a1b2819540a3b9a296b2a5a952b152a1529270a296b2a5b593907353419270a95097409540a296b3849073b28152715021437092703270217097407310 box27658_5_gram20_run0_eq (box27658_5_gram20_run32_eq)

def box27658_5_gram20 : Tree 12 := .close 42 0xb295926565a3b593b253b5a295a2a952b352a3526532b2a1b2819540a3b9a296b2a5a952b152a1529270a296b2a5b593907353419270a95097409540a296b3849073b28152715021437092703270217097407310
private theorem box27658_5_gram20_checked : box27658_5_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram20_run (by decide +kernel)

def box27658_5_gram18 : Tree 12 := .split 24 0xb2909270a9509540b184b1939073915292709170974042514051854195403210b084a052547152715071407150212170 0 7 (59894385812591) box27658_5_gram19 box27658_5_gram20
private theorem box27658_5_gram18_checked : box27658_5_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram18_run box27658_5_gram18_left_eq box27658_5_gram18_right_eq box27658_5_gram19_checked box27658_5_gram20_checked

def box27658_5_gram14 : Tree 12 := .split 28 0x9740b38490734031437097409073405140315021437097402130321090734051403150214370213050738672807140314370327097407310 1 7 (-129768416842635) box27658_5_gram15 box27658_5_gram18
private theorem box27658_5_gram14_checked : box27658_5_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram14_run box27658_5_gram14_left_eq box27658_5_gram14_right_eq box27658_5_gram15_checked box27658_5_gram18_checked

def box27658_5_gram10 : Tree 12 := .split 13 0xb083b384a4514051435091749173807354714371827180717310 0 7 (54049981301890) box27658_5_gram11 box27658_5_gram14
private theorem box27658_5_gram10_checked : box27658_5_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram10_run box27658_5_gram10_left_eq box27658_5_gram10_right_eq box27658_5_gram11_checked box27658_5_gram14_checked

private def box27658_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram9_right.bind (run row27658Orientation.signs 17 0x73206120321060977632405121307320321050719740213050745471407132707310))).map Grid.toRows)
private def box27658_5_gram21_run0 : Option (Grid 12) := box27658_5_gram21_run0Rows.map Grid.ofRows
private theorem box27658_5_gram21_run0_eq : (box27658_5_gram9_right.bind (run row27658Orientation.signs 17 0x73206120321060977632405121307320321050719740213050745471407132707310)) = box27658_5_gram21_run0 := by decide +kernel

private theorem box27658_5_gram21_run : box27658_5_gram9_right.bind (run row27658Orientation.signs 17 0x73206120321060977632405121307320321050719740213050745471407132707310) = box27658_5_gram21_run0 :=
  box27658_5_gram21_run0_eq

private def box27658_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram21_run0 0 0 0 7 (54049981301890) false).map Grid.toRows)
private def box27658_5_gram21_left : Option (Grid 12) := box27658_5_gram21_leftRows.map Grid.ofRows
private theorem box27658_5_gram21_left_eq : splitChild? row27658Orientation.signs box27658_5_gram21_run0 0 0 0 7 (54049981301890) false = box27658_5_gram21_left := by decide +kernel

private def box27658_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram21_run0 0 0 0 7 (54049981301890) true).map Grid.toRows)
private def box27658_5_gram21_right : Option (Grid 12) := box27658_5_gram21_rightRows.map Grid.ofRows
private theorem box27658_5_gram21_right_eq : splitChild? row27658Orientation.signs box27658_5_gram21_run0 0 0 0 7 (54049981301890) true = box27658_5_gram21_right := by decide +kernel

private def box27658_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram21_left.bind (run row27658Orientation.signs 1 0x5170))).map Grid.toRows)
private def box27658_5_gram22_run0 : Option (Grid 12) := box27658_5_gram22_run0Rows.map Grid.ofRows
private theorem box27658_5_gram22_run0_eq : (box27658_5_gram21_left.bind (run row27658Orientation.signs 1 0x5170)) = box27658_5_gram22_run0 := by decide +kernel

private theorem box27658_5_gram22_run : box27658_5_gram21_left.bind (run row27658Orientation.signs 1 0x5170) = box27658_5_gram22_run0 :=
  box27658_5_gram22_run0_eq

def box27658_5_gram22 : Tree 12 := .close 1 0x5170
private theorem box27658_5_gram22_checked : box27658_5_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram22_run (by decide +kernel)

private def box27658_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram21_right.bind (run row27658Orientation.signs 32 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b540213073203210b0a5b084907380738470b5402130732032106497b0a5b0848073a0525021b2908470b540213073203210b084b08380737632807150213270217097407310))).map Grid.toRows)
private def box27658_5_gram23_run0 : Option (Grid 12) := box27658_5_gram23_run0Rows.map Grid.ofRows
private theorem box27658_5_gram23_run0_eq : (box27658_5_gram21_right.bind (run row27658Orientation.signs 32 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b540213073203210b0a5b084907380738470b5402130732032106497b0a5b0848073a0525021b2908470b540213073203210b084b08380737632807150213270217097407310)) = box27658_5_gram23_run0 := by decide +kernel

private def box27658_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram23_run0.bind (run row27658Orientation.signs 32 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b54021307320))).map Grid.toRows)
private def box27658_5_gram23_run32 : Option (Grid 12) := box27658_5_gram23_run32Rows.map Grid.ofRows
private theorem box27658_5_gram23_run32_eq : (box27658_5_gram23_run0.bind (run row27658Orientation.signs 32 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b54021307320)) = box27658_5_gram23_run32 := by decide +kernel

private def box27658_5_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram23_run32.bind (run row27658Orientation.signs 32 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b740))).map Grid.toRows)
private def box27658_5_gram23_run64 : Option (Grid 12) := box27658_5_gram23_run64Rows.map Grid.ofRows
private theorem box27658_5_gram23_run64_eq : (box27658_5_gram23_run32.bind (run row27658Orientation.signs 32 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b740)) = box27658_5_gram23_run64 := by decide +kernel

private def box27658_5_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram23_run64.bind (run row27658Orientation.signs 18 0x9162615291326132213065ba5297329695766395926576539253956263526532b6213210))).map Grid.toRows)
private def box27658_5_gram23_run96 : Option (Grid 12) := box27658_5_gram23_run96Rows.map Grid.ofRows
private theorem box27658_5_gram23_run96_eq : (box27658_5_gram23_run64.bind (run row27658Orientation.signs 18 0x9162615291326132213065ba5297329695766395926576539253956263526532b6213210)) = box27658_5_gram23_run96 := by decide +kernel

private theorem box27658_5_gram23_run : box27658_5_gram21_right.bind (run row27658Orientation.signs 114 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b540213073203210b0a5b084907380738470b5402130732032106497b0a5b0848073a0525021b2908470b540213073203210b084b08380737632807150213270217097407310) = box27658_5_gram23_run96 :=
  run_from_eq row27658Orientation.signs 32 82 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b540213073203210b0a5b084907380738470b5402130732032106497b0a5b0848073a0525021b2908470b540213073203210b084b08380737632807150213270217097407310 box27658_5_gram23_run0_eq (run_from_eq row27658Orientation.signs 32 50 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b54021307320 box27658_5_gram23_run32_eq (run_from_eq row27658Orientation.signs 32 18 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b740 box27658_5_gram23_run64_eq (box27658_5_gram23_run96_eq)))

def box27658_5_gram23 : Tree 12 := .close 114 0x9162615291326132213065ba5297329695766395926576539253956263526532b621321065bab296b15261527632b621b540954065bab296b0a561525271b621b54065bab296b0a5b281b6215021b184b08481936132b281847092708270b1709170b7409740b540b296b0a5b184b084819390738073b69098708470927091709740b54021307320531032106097b0a56094b08490738073502184709740b540213073203210b0a5b084907380738470b5402130732032106497b0a5b0848073a0525021b2908470b540213073203210b084b08380737632807150213270217097407310
private theorem box27658_5_gram23_checked : box27658_5_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram23_run (by decide +kernel)

def box27658_5_gram21 : Tree 12 := .split 17 0x73206120321060977632405121307320321050719740213050745471407132707310 0 7 (54049981301890) box27658_5_gram22 box27658_5_gram23
private theorem box27658_5_gram21_checked : box27658_5_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram21_run box27658_5_gram21_left_eq box27658_5_gram21_right_eq box27658_5_gram22_checked box27658_5_gram23_checked

def box27658_5_gram9 : Tree 12 := .split 6 0x502121303210213091743270 1 7 (-121024528103997) box27658_5_gram10 box27658_5_gram21
private theorem box27658_5_gram9_checked : box27658_5_gram9.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram9_run box27658_5_gram9_left_eq box27658_5_gram9_right_eq box27658_5_gram10_checked box27658_5_gram21_checked

def box27658_5_gram7 : Tree 12 := .split 0 0x0 0 7 (42361172280489) box27658_5_gram8 box27658_5_gram9
theorem box27658_5_gram7_checked : box27658_5_gram7.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram7_run box27658_5_gram7_left_eq box27658_5_gram7_right_eq box27658_5_gram8_checked box27658_5_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
