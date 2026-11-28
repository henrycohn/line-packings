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
private theorem box27686_28_gram2527_run : box27686_28_gram2526_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2526_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2526_left

private def box27686_28_gram2527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2526_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram2527_left : Option (Grid 12) := box27686_28_gram2527_leftRows.map Grid.ofRows
private theorem box27686_28_gram2527_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2526_left 0 0 1 7 (-95430533265393) false = box27686_28_gram2527_left := by decide +kernel

private def box27686_28_gram2527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2526_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram2527_right : Option (Grid 12) := box27686_28_gram2527_rightRows.map Grid.ofRows
private theorem box27686_28_gram2527_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2526_left 0 0 1 7 (-95430533265393) true = box27686_28_gram2527_right := by decide +kernel

private def box27686_28_gram2528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2527_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531))).map Grid.toRows)
private def box27686_28_gram2528_run0 : Option (Grid 12) := box27686_28_gram2528_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2528_run0_eq : (box27686_28_gram2527_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531)) = box27686_28_gram2528_run0 := by decide +kernel

private theorem box27686_28_gram2528_run : box27686_28_gram2527_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531) = box27686_28_gram2528_run0 :=
  box27686_28_gram2528_run0_eq

def box27686_28_gram2528 : Tree 12 := .close 4 0x71a5753171a57531
private theorem box27686_28_gram2528_checked : box27686_28_gram2528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2527_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2528_run (by decide +kernel)

private theorem box27686_28_gram2529_run : box27686_28_gram2527_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2527_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2527_right

private def box27686_28_gram2529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2527_right 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram2529_left : Option (Grid 12) := box27686_28_gram2529_leftRows.map Grid.ofRows
private theorem box27686_28_gram2529_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2527_right 0 0 3 7 (79764736570182) false = box27686_28_gram2529_left := by decide +kernel

private def box27686_28_gram2529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2527_right 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram2529_right : Option (Grid 12) := box27686_28_gram2529_rightRows.map Grid.ofRows
private theorem box27686_28_gram2529_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2527_right 0 0 3 7 (79764736570182) true = box27686_28_gram2529_right := by decide +kernel

private def box27686_28_gram2530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2529_left.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_28_gram2530_run0 : Option (Grid 12) := box27686_28_gram2530_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2530_run0_eq : (box27686_28_gram2529_left.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_28_gram2530_run0 := by decide +kernel

private theorem box27686_28_gram2530_run : box27686_28_gram2529_left.bind (run row27686Orientation.signs 2 0x97419173) = box27686_28_gram2530_run0 :=
  box27686_28_gram2530_run0_eq

private def box27686_28_gram2530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2530_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2530_left : Option (Grid 12) := box27686_28_gram2530_leftRows.map Grid.ofRows
private theorem box27686_28_gram2530_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2530_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2530_left := by decide +kernel

private def box27686_28_gram2530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2530_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2530_right : Option (Grid 12) := box27686_28_gram2530_rightRows.map Grid.ofRows
private theorem box27686_28_gram2530_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2530_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2530_right := by decide +kernel

private def box27686_28_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2530_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1))).map Grid.toRows)
private def box27686_28_gram2531_run0 : Option (Grid 12) := box27686_28_gram2531_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2531_run0_eq : (box27686_28_gram2530_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1)) = box27686_28_gram2531_run0 := by decide +kernel

private theorem box27686_28_gram2531_run : box27686_28_gram2530_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1) = box27686_28_gram2531_run0 :=
  box27686_28_gram2531_run0_eq

private def box27686_28_gram2531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2531_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2531_left : Option (Grid 12) := box27686_28_gram2531_leftRows.map Grid.ofRows
private theorem box27686_28_gram2531_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2531_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2531_left := by decide +kernel

private def box27686_28_gram2531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2531_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2531_right : Option (Grid 12) := box27686_28_gram2531_rightRows.map Grid.ofRows
private theorem box27686_28_gram2531_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2531_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2531_right := by decide +kernel

private def box27686_28_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2531_left.bind (run row27686Orientation.signs 32 0x8174817387a187418490984090a880a48193917384a0a490a980a940a08491749783807387a18741849381939143435198a084a0a94087a380735471a051a3415031403184a787a3917375a1a471a3715371437175317031))).map Grid.toRows)
private def box27686_28_gram2532_run0 : Option (Grid 12) := box27686_28_gram2532_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2532_run0_eq : (box27686_28_gram2531_left.bind (run row27686Orientation.signs 32 0x8174817387a187418490984090a880a48193917384a0a490a980a940a08491749783807387a18741849381939143435198a084a0a94087a380735471a051a3415031403184a787a3917375a1a471a3715371437175317031)) = box27686_28_gram2532_run0 := by decide +kernel

private def box27686_28_gram2532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2532_run0.bind (run row27686Orientation.signs 12 0x8174817387a187418490984090a880a48193917384a0a490))).map Grid.toRows)
private def box27686_28_gram2532_run32 : Option (Grid 12) := box27686_28_gram2532_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2532_run32_eq : (box27686_28_gram2532_run0.bind (run row27686Orientation.signs 12 0x8174817387a187418490984090a880a48193917384a0a490)) = box27686_28_gram2532_run32 := by decide +kernel

private theorem box27686_28_gram2532_run : box27686_28_gram2531_left.bind (run row27686Orientation.signs 44 0x8174817387a187418490984090a880a48193917384a0a490a980a940a08491749783807387a18741849381939143435198a084a0a94087a380735471a051a3415031403184a787a3917375a1a471a3715371437175317031) = box27686_28_gram2532_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8174817387a187418490984090a880a48193917384a0a490a980a940a08491749783807387a18741849381939143435198a084a0a94087a380735471a051a3415031403184a787a3917375a1a471a3715371437175317031 box27686_28_gram2532_run0_eq (box27686_28_gram2532_run32_eq)

def box27686_28_gram2532 : Tree 12 := .close 44 0x8174817387a187418490984090a880a48193917384a0a490a980a940a08491749783807387a18741849381939143435198a084a0a94087a380735471a051a3415031403184a787a3917375a1a471a3715371437175317031
private theorem box27686_28_gram2532_checked : box27686_28_gram2532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2531_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2532_run (by decide +kernel)

private def box27686_28_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2531_right.bind (run row27686Orientation.signs 32 0x9174978387a1819391739174978387a1819391739174978387a181939173978387a187418193917384a0978387a18493819398a0a9408073403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2533_run0 : Option (Grid 12) := box27686_28_gram2533_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2533_run0_eq : (box27686_28_gram2531_right.bind (run row27686Orientation.signs 32 0x9174978387a1819391739174978387a1819391739174978387a181939173978387a187418193917384a0978387a18493819398a0a9408073403187a3a0739143a471a37143717031)) = box27686_28_gram2533_run0 := by decide +kernel

private def box27686_28_gram2533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2533_run0.bind (run row27686Orientation.signs 4 0x9174978387a18193))).map Grid.toRows)
private def box27686_28_gram2533_run32 : Option (Grid 12) := box27686_28_gram2533_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2533_run32_eq : (box27686_28_gram2533_run0.bind (run row27686Orientation.signs 4 0x9174978387a18193)) = box27686_28_gram2533_run32 := by decide +kernel

private theorem box27686_28_gram2533_run : box27686_28_gram2531_right.bind (run row27686Orientation.signs 36 0x9174978387a1819391739174978387a1819391739174978387a181939173978387a187418193917384a0978387a18493819398a0a9408073403187a3a0739143a471a37143717031) = box27686_28_gram2533_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9174978387a1819391739174978387a1819391739174978387a181939173978387a187418193917384a0978387a18493819398a0a9408073403187a3a0739143a471a37143717031 box27686_28_gram2533_run0_eq (box27686_28_gram2533_run32_eq)

private def box27686_28_gram2533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2533_run32 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2533_left : Option (Grid 12) := box27686_28_gram2533_leftRows.map Grid.ofRows
private theorem box27686_28_gram2533_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2533_run32 0 0 3 7 (73883828969325) false = box27686_28_gram2533_left := by decide +kernel

private def box27686_28_gram2533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2533_run32 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2533_right : Option (Grid 12) := box27686_28_gram2533_rightRows.map Grid.ofRows
private theorem box27686_28_gram2533_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2533_run32 0 0 3 7 (73883828969325) true = box27686_28_gram2533_right := by decide +kernel

private def box27686_28_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2533_left.bind (run row27686Orientation.signs 19 0x7193978387a1874191748193978387a19174819397839873917387a197409174819397839173))).map Grid.toRows)
private def box27686_28_gram2534_run0 : Option (Grid 12) := box27686_28_gram2534_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2534_run0_eq : (box27686_28_gram2533_left.bind (run row27686Orientation.signs 19 0x7193978387a1874191748193978387a19174819397839873917387a197409174819397839173)) = box27686_28_gram2534_run0 := by decide +kernel

private theorem box27686_28_gram2534_run : box27686_28_gram2533_left.bind (run row27686Orientation.signs 19 0x7193978387a1874191748193978387a19174819397839873917387a197409174819397839173) = box27686_28_gram2534_run0 :=
  box27686_28_gram2534_run0_eq

def box27686_28_gram2534 : Tree 12 := .close 19 0x7193978387a1874191748193978387a19174819397839873917387a197409174819397839173
private theorem box27686_28_gram2534_checked : box27686_28_gram2534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2533_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2534_run (by decide +kernel)

private def box27686_28_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2533_right.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a18741973184909174819397839173807387a18731903184a08193978391738073))).map Grid.toRows)
private def box27686_28_gram2535_run0 : Option (Grid 12) := box27686_28_gram2535_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2535_run0_eq : (box27686_28_gram2533_right.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a18741973184909174819397839173807387a18731903184a08193978391738073)) = box27686_28_gram2535_run0 := by decide +kernel

private theorem box27686_28_gram2535_run : box27686_28_gram2533_right.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a18741973184909174819397839173807387a18731903184a08193978391738073) = box27686_28_gram2535_run0 :=
  box27686_28_gram2535_run0_eq

def box27686_28_gram2535 : Tree 12 := .close 25 0x71a881a771948793819397839873917387a18741973184909174819397839173807387a18731903184a08193978391738073
private theorem box27686_28_gram2535_checked : box27686_28_gram2535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2533_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2535_run (by decide +kernel)

def box27686_28_gram2533 : Tree 12 := .split 36 0x9174978387a1819391739174978387a1819391739174978387a181939173978387a187418193917384a0978387a18493819398a0a9408073403187a3a0739143a471a37143717031 3 7 (73883828969325) box27686_28_gram2534 box27686_28_gram2535
private theorem box27686_28_gram2533_checked : box27686_28_gram2533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2531_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2533_run box27686_28_gram2533_left_eq box27686_28_gram2533_right_eq box27686_28_gram2534_checked box27686_28_gram2535_checked

def box27686_28_gram2531 : Tree 12 := .split 4 0xa0515073705175a1 1 7 (-84321838097613) box27686_28_gram2532 box27686_28_gram2533
private theorem box27686_28_gram2531_checked : box27686_28_gram2531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2530_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2531_run box27686_28_gram2531_left_eq box27686_28_gram2531_right_eq box27686_28_gram2532_checked box27686_28_gram2533_checked

private def box27686_28_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2530_right.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_28_gram2536_run0 : Option (Grid 12) := box27686_28_gram2536_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2536_run0_eq : (box27686_28_gram2530_right.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_28_gram2536_run0 := by decide +kernel

private theorem box27686_28_gram2536_run : box27686_28_gram2530_right.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_28_gram2536_run0 :=
  box27686_28_gram2536_run0_eq

private def box27686_28_gram2536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2536_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2536_left : Option (Grid 12) := box27686_28_gram2536_leftRows.map Grid.ofRows
private theorem box27686_28_gram2536_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2536_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2536_left := by decide +kernel

private def box27686_28_gram2536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2536_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2536_right : Option (Grid 12) := box27686_28_gram2536_rightRows.map Grid.ofRows
private theorem box27686_28_gram2536_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2536_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2536_right := by decide +kernel

private def box27686_28_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2536_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031403198a03270a9409840974021305273807391436372547153714351a0517051543150314031327084a787a375a1a4715471a371537143713271705175317031))).map Grid.toRows)
private def box27686_28_gram2537_run0 : Option (Grid 12) := box27686_28_gram2537_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2537_run0_eq : (box27686_28_gram2536_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031403198a03270a9409840974021305273807391436372547153714351a0517051543150314031327084a787a375a1a4715471a371537143713271705175317031)) = box27686_28_gram2537_run0 := by decide +kernel

private def box27686_28_gram2537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2537_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031))).map Grid.toRows)
private def box27686_28_gram2537_run32 : Option (Grid 12) := box27686_28_gram2537_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2537_run32_eq : (box27686_28_gram2537_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031)) = box27686_28_gram2537_run32 := by decide +kernel

private def box27686_28_gram2537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2537_run32.bind (run row27686Orientation.signs 18 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b99675))).map Grid.toRows)
private def box27686_28_gram2537_run64 : Option (Grid 12) := box27686_28_gram2537_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2537_run64_eq : (box27686_28_gram2537_run32.bind (run row27686Orientation.signs 18 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b99675)) = box27686_28_gram2537_run64 := by decide +kernel

private theorem box27686_28_gram2537_run : box27686_28_gram2536_left.bind (run row27686Orientation.signs 82 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031403198a03270a9409840974021305273807391436372547153714351a0517051543150314031327084a787a375a1a4715471a371537143713271705175317031) = box27686_28_gram2537_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031403198a03270a9409840974021305273807391436372547153714351a0517051543150314031327084a787a375a1a4715471a371537143713271705175317031 box27686_28_gram2537_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031 box27686_28_gram2537_run32_eq (box27686_28_gram2537_run64_eq))

def box27686_28_gram2537 : Tree 12 := .close 82 0x862182a086b996b898b661a59675807398438261a6218621762187a084a082a086b996756175827380739843967195718741762187a084a0974061a5819380734031a6219840213084a787a387938493a27376539543914361529571a3514351a0515031403198a03270a9409840974021305273807391436372547153714351a0517051543150314031327084a787a375a1a4715471a371537143713271705175317031
private theorem box27686_28_gram2537_checked : box27686_28_gram2537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2536_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2537_run (by decide +kernel)

private def box27686_28_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2536_right.bind (run row27686Orientation.signs 17 0x76536372a051503132709840807353717051403184a787a175a1a471637143717031))).map Grid.toRows)
private def box27686_28_gram2538_run0 : Option (Grid 12) := box27686_28_gram2538_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2538_run0_eq : (box27686_28_gram2536_right.bind (run row27686Orientation.signs 17 0x76536372a051503132709840807353717051403184a787a175a1a471637143717031)) = box27686_28_gram2538_run0 := by decide +kernel

private theorem box27686_28_gram2538_run : box27686_28_gram2536_right.bind (run row27686Orientation.signs 17 0x76536372a051503132709840807353717051403184a787a175a1a471637143717031) = box27686_28_gram2538_run0 :=
  box27686_28_gram2538_run0_eq

private def box27686_28_gram2538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2538_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2538_left : Option (Grid 12) := box27686_28_gram2538_leftRows.map Grid.ofRows
private theorem box27686_28_gram2538_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2538_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2538_left := by decide +kernel

private def box27686_28_gram2538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2538_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2538_right : Option (Grid 12) := box27686_28_gram2538_rightRows.map Grid.ofRows
private theorem box27686_28_gram2538_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2538_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2538_right := by decide +kernel

private def box27686_28_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2538_left.bind (run row27686Orientation.signs 21 0x974084938193987321735031403132709840974084a787a380a38493914390436372a371537143717031))).map Grid.toRows)
private def box27686_28_gram2539_run0 : Option (Grid 12) := box27686_28_gram2539_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2539_run0_eq : (box27686_28_gram2538_left.bind (run row27686Orientation.signs 21 0x974084938193987321735031403132709840974084a787a380a38493914390436372a371537143717031)) = box27686_28_gram2539_run0 := by decide +kernel

private theorem box27686_28_gram2539_run : box27686_28_gram2538_left.bind (run row27686Orientation.signs 21 0x974084938193987321735031403132709840974084a787a380a38493914390436372a371537143717031) = box27686_28_gram2539_run0 :=
  box27686_28_gram2539_run0_eq

private def box27686_28_gram2539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2539_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2539_left : Option (Grid 12) := box27686_28_gram2539_leftRows.map Grid.ofRows
private theorem box27686_28_gram2539_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2539_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2539_left := by decide +kernel

private def box27686_28_gram2539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2539_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2539_right : Option (Grid 12) := box27686_28_gram2539_rightRows.map Grid.ofRows
private theorem box27686_28_gram2539_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2539_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2539_right := by decide +kernel

private def box27686_28_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2539_left.bind (run row27686Orientation.signs 32 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3819391738073a65376539543914390436352957153718741403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2540_run0 : Option (Grid 12) := box27686_28_gram2540_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2540_run0_eq : (box27686_28_gram2539_left.bind (run row27686Orientation.signs 32 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3819391738073a65376539543914390436352957153718741403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051)) = box27686_28_gram2540_run0 := by decide +kernel

private def box27686_28_gram2540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2540_run0.bind (run row27686Orientation.signs 21 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3))).map Grid.toRows)
private def box27686_28_gram2540_run32 : Option (Grid 12) := box27686_28_gram2540_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2540_run32_eq : (box27686_28_gram2540_run0.bind (run row27686Orientation.signs 21 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3)) = box27686_28_gram2540_run32 := by decide +kernel

private theorem box27686_28_gram2540_run : box27686_28_gram2539_left.bind (run row27686Orientation.signs 53 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3819391738073a65376539543914390436352957153718741403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051) = box27686_28_gram2540_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3819391738073a65376539543914390436352957153718741403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051 box27686_28_gram2540_run0_eq (box27686_28_gram2540_run32_eq)

def box27686_28_gram2540 : Tree 12 := .close 53 0x8162826121a086b996b8967561759783827387a19571a0515031862176219840974086b961a598a396a3819391738073a65376539543914390436352957153718741403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051
private theorem box27686_28_gram2540_checked : box27686_28_gram2540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2539_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2540_run (by decide +kernel)

private def box27686_28_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2539_right.bind (run row27686Orientation.signs 32 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940974061a584938193a2738273a0738073a653765398439543914390436352957153717051a341403184a043a7a67587a35273807375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2541_run0 : Option (Grid 12) := box27686_28_gram2541_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2541_run0_eq : (box27686_28_gram2539_right.bind (run row27686Orientation.signs 32 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940974061a584938193a2738273a0738073a653765398439543914390436352957153717051a341403184a043a7a67587a35273807375a154a182a1a471a371a051)) = box27686_28_gram2541_run0 := by decide +kernel

private def box27686_28_gram2541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2541_run0.bind (run row27686Orientation.signs 26 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940))).map Grid.toRows)
private def box27686_28_gram2541_run32 : Option (Grid 12) := box27686_28_gram2541_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2541_run32_eq : (box27686_28_gram2541_run0.bind (run row27686Orientation.signs 26 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940)) = box27686_28_gram2541_run32 := by decide +kernel

private theorem box27686_28_gram2541_run : box27686_28_gram2539_right.bind (run row27686Orientation.signs 58 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940974061a584938193a2738273a0738073a653765398439543914390436352957153717051a341403184a043a7a67587a35273807375a154a182a1a471a371a051) = box27686_28_gram2541_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940974061a584938193a2738273a0738073a653765398439543914390436352957153717051a341403184a043a7a67587a35273807375a154a182a1a471a371a051 box27686_28_gram2541_run0_eq (box27686_28_gram2541_run32_eq)

def box27686_28_gram2541 : Tree 12 := .close 58 0x98b696758621762121a0984086b996b89675617596a397839873a2738273807387a19571a05150318621762184a021a03270a940974061a584938193a2738273a0738073a653765398439543914390436352957153717051a341403184a043a7a67587a35273807375a154a182a1a471a371a051
private theorem box27686_28_gram2541_checked : box27686_28_gram2541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2539_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2541_run (by decide +kernel)

def box27686_28_gram2539 : Tree 12 := .split 21 0x974084938193987321735031403132709840974084a787a380a38493914390436372a371537143717031 1 10 (135870877542342) box27686_28_gram2540 box27686_28_gram2541
private theorem box27686_28_gram2539_checked : box27686_28_gram2539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2538_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2539_run box27686_28_gram2539_left_eq box27686_28_gram2539_right_eq box27686_28_gram2540_checked box27686_28_gram2541_checked

private def box27686_28_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2538_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a62198408193765363526152957198a084a082a0a940974021308493a273527380739543914395719531403132709840974084a743a787a38493a073914363725471a37153713271705175317031))).map Grid.toRows)
private def box27686_28_gram2542_run0 : Option (Grid 12) := box27686_28_gram2542_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2542_run0_eq : (box27686_28_gram2538_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a62198408193765363526152957198a084a082a0a940974021308493a273527380739543914395719531403132709840974084a743a787a38493a073914363725471a37153713271705175317031)) = box27686_28_gram2542_run0 := by decide +kernel

private def box27686_28_gram2542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2542_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a621984081937653635261529571))).map Grid.toRows)
private def box27686_28_gram2542_run32 : Option (Grid 12) := box27686_28_gram2542_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2542_run32_eq : (box27686_28_gram2542_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a621984081937653635261529571)) = box27686_28_gram2542_run32 := by decide +kernel

private def box27686_28_gram2542_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2542_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_28_gram2542_run64 : Option (Grid 12) := box27686_28_gram2542_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2542_run64_eq : (box27686_28_gram2542_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_28_gram2542_run64 := by decide +kernel

private theorem box27686_28_gram2542_run : box27686_28_gram2538_right.bind (run row27686Orientation.signs 65 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a62198408193765363526152957198a084a082a0a940974021308493a273527380739543914395719531403132709840974084a743a787a38493a073914363725471a37153713271705175317031) = box27686_28_gram2542_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a62198408193765363526152957198a084a082a0a940974021308493a273527380739543914395719531403132709840974084a743a787a38493a073914363725471a37153713271705175317031 box27686_28_gram2542_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a621984081937653635261529571 box27686_28_gram2542_run32_eq (box27686_28_gram2542_run64_eq))

def box27686_28_gram2542 : Tree 12 := .close 65 0x63b996b8b39898b6637596718621762186b996b861a596758261a6218621762186b9967561759671762161a5a62161a5a62161a5a62198408193765363526152957198a084a082a0a940974021308493a273527380739543914395719531403132709840974084a743a787a38493a073914363725471a37153713271705175317031
private theorem box27686_28_gram2542_checked : box27686_28_gram2542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2538_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2542_run (by decide +kernel)

def box27686_28_gram2538 : Tree 12 := .split 17 0x76536372a051503132709840807353717051403184a787a175a1a471637143717031 3 7 (73883828969325) box27686_28_gram2539 box27686_28_gram2542
private theorem box27686_28_gram2538_checked : box27686_28_gram2538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2536_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2538_run box27686_28_gram2538_left_eq box27686_28_gram2538_right_eq box27686_28_gram2539_checked box27686_28_gram2542_checked

def box27686_28_gram2536 : Tree 12 := .split 3 0x5073705175a1 1 7 (-84321838097613) box27686_28_gram2537 box27686_28_gram2538
private theorem box27686_28_gram2536_checked : box27686_28_gram2536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2530_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2536_run box27686_28_gram2536_left_eq box27686_28_gram2536_right_eq box27686_28_gram2537_checked box27686_28_gram2538_checked

def box27686_28_gram2530 : Tree 12 := .split 2 0x97419173 1 10 (130234429369519) box27686_28_gram2531 box27686_28_gram2536
private theorem box27686_28_gram2530_checked : box27686_28_gram2530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2529_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2530_run box27686_28_gram2530_left_eq box27686_28_gram2530_right_eq box27686_28_gram2531_checked box27686_28_gram2536_checked

private def box27686_28_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2529_right.bind (run row27686Orientation.signs 5 0x32102130327197317531))).map Grid.toRows)
private def box27686_28_gram2543_run0 : Option (Grid 12) := box27686_28_gram2543_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2543_run0_eq : (box27686_28_gram2529_right.bind (run row27686Orientation.signs 5 0x32102130327197317531)) = box27686_28_gram2543_run0 := by decide +kernel

private theorem box27686_28_gram2543_run : box27686_28_gram2529_right.bind (run row27686Orientation.signs 5 0x32102130327197317531) = box27686_28_gram2543_run0 :=
  box27686_28_gram2543_run0_eq

private def box27686_28_gram2543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2543_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2543_left : Option (Grid 12) := box27686_28_gram2543_leftRows.map Grid.ofRows
private theorem box27686_28_gram2543_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2543_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2543_left := by decide +kernel

private def box27686_28_gram2543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2543_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2543_right : Option (Grid 12) := box27686_28_gram2543_rightRows.map Grid.ofRows
private theorem box27686_28_gram2543_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2543_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2543_right := by decide +kernel

private def box27686_28_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2543_left.bind (run row27686Orientation.signs 5 0x5073537184a775a1a471))).map Grid.toRows)
private def box27686_28_gram2544_run0 : Option (Grid 12) := box27686_28_gram2544_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2544_run0_eq : (box27686_28_gram2543_left.bind (run row27686Orientation.signs 5 0x5073537184a775a1a471)) = box27686_28_gram2544_run0 := by decide +kernel

private theorem box27686_28_gram2544_run : box27686_28_gram2543_left.bind (run row27686Orientation.signs 5 0x5073537184a775a1a471) = box27686_28_gram2544_run0 :=
  box27686_28_gram2544_run0_eq

private def box27686_28_gram2544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2544_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2544_left : Option (Grid 12) := box27686_28_gram2544_leftRows.map Grid.ofRows
private theorem box27686_28_gram2544_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2544_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2544_left := by decide +kernel

private def box27686_28_gram2544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2544_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2544_right : Option (Grid 12) := box27686_28_gram2544_rightRows.map Grid.ofRows
private theorem box27686_28_gram2544_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2544_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2544_right := by decide +kernel

private def box27686_28_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2544_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_28_gram2545_run0 : Option (Grid 12) := box27686_28_gram2545_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2545_run0_eq : (box27686_28_gram2544_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_28_gram2545_run0 := by decide +kernel

private theorem box27686_28_gram2545_run : box27686_28_gram2544_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_28_gram2545_run0 :=
  box27686_28_gram2545_run0_eq

def box27686_28_gram2545 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_28_gram2545_checked : box27686_28_gram2545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2544_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2545_run (by decide +kernel)

private def box27686_28_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2544_right.bind (run row27686Orientation.signs 24 0x637284a052738073765363724351a05150313270765363725471537170515031403187a375a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram2546_run0 : Option (Grid 12) := box27686_28_gram2546_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2546_run0_eq : (box27686_28_gram2544_right.bind (run row27686Orientation.signs 24 0x637284a052738073765363724351a05150313270765363725471537170515031403187a375a1a471a371537143717031)) = box27686_28_gram2546_run0 := by decide +kernel

private theorem box27686_28_gram2546_run : box27686_28_gram2544_right.bind (run row27686Orientation.signs 24 0x637284a052738073765363724351a05150313270765363725471537170515031403187a375a1a471a371537143717031) = box27686_28_gram2546_run0 :=
  box27686_28_gram2546_run0_eq

private def box27686_28_gram2546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2546_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2546_left : Option (Grid 12) := box27686_28_gram2546_leftRows.map Grid.ofRows
private theorem box27686_28_gram2546_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2546_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2546_left := by decide +kernel

private def box27686_28_gram2546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2546_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2546_right : Option (Grid 12) := box27686_28_gram2546_rightRows.map Grid.ofRows
private theorem box27686_28_gram2546_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2546_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2546_right := by decide +kernel

private def box27686_28_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2546_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561759783827387a196719571874186217621984061a581938273a62184a0974091749783a27380737653615287a187414031213087a38493819352739143a37153714371703132709840))).map Grid.toRows)
private def box27686_28_gram2547_run0 : Option (Grid 12) := box27686_28_gram2547_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2547_run0_eq : (box27686_28_gram2546_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561759783827387a196719571874186217621984061a581938273a62184a0974091749783a27380737653615287a187414031213087a38493819352739143a37153714371703132709840)) = box27686_28_gram2547_run0 := by decide +kernel

private def box27686_28_gram2547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2547_run0.bind (run row27686Orientation.signs 9 0x862186b996b8967561759783827387a19671))).map Grid.toRows)
private def box27686_28_gram2547_run32 : Option (Grid 12) := box27686_28_gram2547_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2547_run32_eq : (box27686_28_gram2547_run0.bind (run row27686Orientation.signs 9 0x862186b996b8967561759783827387a19671)) = box27686_28_gram2547_run32 := by decide +kernel

private theorem box27686_28_gram2547_run : box27686_28_gram2546_left.bind (run row27686Orientation.signs 41 0x862186b996b8967561759783827387a196719571874186217621984061a581938273a62184a0974091749783a27380737653615287a187414031213087a38493819352739143a37153714371703132709840) = box27686_28_gram2547_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862186b996b8967561759783827387a196719571874186217621984061a581938273a62184a0974091749783a27380737653615287a187414031213087a38493819352739143a37153714371703132709840 box27686_28_gram2547_run0_eq (box27686_28_gram2547_run32_eq)

def box27686_28_gram2547 : Tree 12 := .close 41 0x862186b996b8967561759783827387a196719571874186217621984061a581938273a62184a0974091749783a27380737653615287a187414031213087a38493819352739143a37153714371703132709840
private theorem box27686_28_gram2547_checked : box27686_28_gram2547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2546_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2547_run (by decide +kernel)

private def box27686_28_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2546_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843954363529571a271762187a084a032706150a94097402130a675a3758193a2735273a07380736073914363527632a37163715371437132717531703187a09840))).map Grid.toRows)
private def box27686_28_gram2548_run0 : Option (Grid 12) := box27686_28_gram2548_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2548_run0_eq : (box27686_28_gram2546_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843954363529571a271762187a084a032706150a94097402130a675a3758193a2735273a07380736073914363527632a37163715371437132717531703187a09840)) = box27686_28_gram2548_run0 := by decide +kernel

private def box27686_28_gram2548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2548_run0.bind (run row27686Orientation.signs 17 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843))).map Grid.toRows)
private def box27686_28_gram2548_run32 : Option (Grid 12) := box27686_28_gram2548_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2548_run32_eq : (box27686_28_gram2548_run0.bind (run row27686Orientation.signs 17 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843)) = box27686_28_gram2548_run32 := by decide +kernel

private theorem box27686_28_gram2548_run : box27686_28_gram2546_right.bind (run row27686Orientation.signs 49 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843954363529571a271762187a084a032706150a94097402130a675a3758193a2735273a07380736073914363527632a37163715371437132717531703187a09840) = box27686_28_gram2548_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843954363529571a271762187a084a032706150a94097402130a675a3758193a2735273a07380736073914363527632a37163715371437132717531703187a09840 box27686_28_gram2548_run0_eq (box27686_28_gram2548_run32_eq)

def box27686_28_gram2548 : Tree 12 := .close 49 0x98b69675978398438621762187a084a082a0213086b99675617596a3a98380739843954363529571a271762187a084a032706150a94097402130a675a3758193a2735273a07380736073914363527632a37163715371437132717531703187a09840
private theorem box27686_28_gram2548_checked : box27686_28_gram2548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2546_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2548_run (by decide +kernel)

def box27686_28_gram2546 : Tree 12 := .split 24 0x637284a052738073765363724351a05150313270765363725471537170515031403187a375a1a471a371537143717031 3 7 (85645644171039) box27686_28_gram2547 box27686_28_gram2548
private theorem box27686_28_gram2546_checked : box27686_28_gram2546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2544_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2546_run box27686_28_gram2546_left_eq box27686_28_gram2546_right_eq box27686_28_gram2547_checked box27686_28_gram2548_checked

def box27686_28_gram2544 : Tree 12 := .split 5 0x5073537184a775a1a471 1 7 (-84321838097613) box27686_28_gram2545 box27686_28_gram2546
private theorem box27686_28_gram2544_checked : box27686_28_gram2544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2543_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2544_run box27686_28_gram2544_left_eq box27686_28_gram2544_right_eq box27686_28_gram2545_checked box27686_28_gram2546_checked

private def box27686_28_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2543_right.bind (run row27686Orientation.signs 8 0x637250315073537184a787a175a1a471))).map Grid.toRows)
private def box27686_28_gram2549_run0 : Option (Grid 12) := box27686_28_gram2549_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2549_run0_eq : (box27686_28_gram2543_right.bind (run row27686Orientation.signs 8 0x637250315073537184a787a175a1a471)) = box27686_28_gram2549_run0 := by decide +kernel

private theorem box27686_28_gram2549_run : box27686_28_gram2543_right.bind (run row27686Orientation.signs 8 0x637250315073537184a787a175a1a471) = box27686_28_gram2549_run0 :=
  box27686_28_gram2549_run0_eq

private def box27686_28_gram2549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2549_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2549_left : Option (Grid 12) := box27686_28_gram2549_leftRows.map Grid.ofRows
private theorem box27686_28_gram2549_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2549_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2549_left := by decide +kernel

private def box27686_28_gram2549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2549_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2549_right : Option (Grid 12) := box27686_28_gram2549_rightRows.map Grid.ofRows
private theorem box27686_28_gram2549_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2549_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2549_right := by decide +kernel

private def box27686_28_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2549_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_28_gram2550_run0 : Option (Grid 12) := box27686_28_gram2550_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2550_run0_eq : (box27686_28_gram2549_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_28_gram2550_run0 := by decide +kernel

private theorem box27686_28_gram2550_run : box27686_28_gram2549_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_28_gram2550_run0 :=
  box27686_28_gram2550_run0_eq

def box27686_28_gram2550 : Tree 12 := .close 2 0xa1757531
private theorem box27686_28_gram2550_checked : box27686_28_gram2550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2549_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2550_run (by decide +kernel)

private def box27686_28_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2549_right.bind (run row27686Orientation.signs 32 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a7617584938073914361527632a451543140319840213043a787a380a38493a27376536352a3514351a051503140313270527363725471537170513270765375a1a4716371437170517031))).map Grid.toRows)
private def box27686_28_gram2551_run0 : Option (Grid 12) := box27686_28_gram2551_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2551_run0_eq : (box27686_28_gram2549_right.bind (run row27686Orientation.signs 32 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a7617584938073914361527632a451543140319840213043a787a380a38493a27376536352a3514351a051503140313270527363725471537170513270765375a1a4716371437170517031)) = box27686_28_gram2551_run0 := by decide +kernel

private def box27686_28_gram2551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2551_run0.bind (run row27686Orientation.signs 32 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a761758493807391436152))).map Grid.toRows)
private def box27686_28_gram2551_run32 : Option (Grid 12) := box27686_28_gram2551_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2551_run32_eq : (box27686_28_gram2551_run0.bind (run row27686Orientation.signs 32 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a761758493807391436152)) = box27686_28_gram2551_run32 := by decide +kernel

private def box27686_28_gram2551_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2551_run32.bind (run row27686Orientation.signs 6 0x98b6862182a086b996b898b6))).map Grid.toRows)
private def box27686_28_gram2551_run64 : Option (Grid 12) := box27686_28_gram2551_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2551_run64_eq : (box27686_28_gram2551_run32.bind (run row27686Orientation.signs 6 0x98b6862182a086b996b898b6)) = box27686_28_gram2551_run64 := by decide +kernel

private theorem box27686_28_gram2551_run : box27686_28_gram2549_right.bind (run row27686Orientation.signs 70 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a7617584938073914361527632a451543140319840213043a787a380a38493a27376536352a3514351a051503140313270527363725471537170513270765375a1a4716371437170517031) = box27686_28_gram2551_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a7617584938073914361527632a451543140319840213043a787a380a38493a27376536352a3514351a051503140313270527363725471537170513270765375a1a4716371437170517031 box27686_28_gram2551_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a761758493807391436152 box27686_28_gram2551_run32_eq (box27686_28_gram2551_run64_eq))

def box27686_28_gram2551 : Tree 12 := .close 70 0x98b6862182a086b996b898b661a596758193807398439143a6718621762187a084a082a086b99675617581938073984395439571762198a087a084a0a940974043a7617584938073914361527632a451543140319840213043a787a380a38493a27376536352a3514351a051503140313270527363725471537170513270765375a1a4716371437170517031
private theorem box27686_28_gram2551_checked : box27686_28_gram2551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2549_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2551_run (by decide +kernel)

def box27686_28_gram2549 : Tree 12 := .split 8 0x637250315073537184a787a175a1a471 1 7 (-84321838097613) box27686_28_gram2550 box27686_28_gram2551
private theorem box27686_28_gram2549_checked : box27686_28_gram2549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2543_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2549_run box27686_28_gram2549_left_eq box27686_28_gram2549_right_eq box27686_28_gram2550_checked box27686_28_gram2551_checked

def box27686_28_gram2543 : Tree 12 := .split 5 0x32102130327197317531 1 10 (130234429369519) box27686_28_gram2544 box27686_28_gram2549
private theorem box27686_28_gram2543_checked : box27686_28_gram2543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2529_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2543_run box27686_28_gram2543_left_eq box27686_28_gram2543_right_eq box27686_28_gram2544_checked box27686_28_gram2549_checked

def box27686_28_gram2529 : Tree 12 := .split 0 0x0 3 7 (79764736570182) box27686_28_gram2530 box27686_28_gram2543
private theorem box27686_28_gram2529_checked : box27686_28_gram2529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2527_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2529_run box27686_28_gram2529_left_eq box27686_28_gram2529_right_eq box27686_28_gram2530_checked box27686_28_gram2543_checked

def box27686_28_gram2527 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram2528 box27686_28_gram2529
theorem box27686_28_gram2527_checked : box27686_28_gram2527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2526_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2527_run box27686_28_gram2527_left_eq box27686_28_gram2527_right_eq box27686_28_gram2528_checked box27686_28_gram2529_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
