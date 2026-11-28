module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1409_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_18_gram1410_run0 : Option (Grid 12) := box27686_18_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1410_run0_eq : (box27686_18_gram1409_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_18_gram1410_run0 := by decide +kernel

private theorem box27686_18_gram1410_run : box27686_18_gram1409_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_18_gram1410_run0 :=
  box27686_18_gram1410_run0_eq

private def box27686_18_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1410_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1410_left : Option (Grid 12) := box27686_18_gram1410_leftRows.map Grid.ofRows
private theorem box27686_18_gram1410_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1410_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1410_left := by decide +kernel

private def box27686_18_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1410_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1410_right : Option (Grid 12) := box27686_18_gram1410_rightRows.map Grid.ofRows
private theorem box27686_18_gram1410_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1410_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1410_right := by decide +kernel

private def box27686_18_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1410_left.bind (run row27686Orientation.signs 14 0x8493987197314031327087a380a3a0739143a072a371637143717031))).map Grid.toRows)
private def box27686_18_gram1411_run0 : Option (Grid 12) := box27686_18_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1411_run0_eq : (box27686_18_gram1410_left.bind (run row27686Orientation.signs 14 0x8493987197314031327087a380a3a0739143a072a371637143717031)) = box27686_18_gram1411_run0 := by decide +kernel

private theorem box27686_18_gram1411_run : box27686_18_gram1410_left.bind (run row27686Orientation.signs 14 0x8493987197314031327087a380a3a0739143a072a371637143717031) = box27686_18_gram1411_run0 :=
  box27686_18_gram1411_run0_eq

private def box27686_18_gram1411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1411_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1411_left : Option (Grid 12) := box27686_18_gram1411_leftRows.map Grid.ofRows
private theorem box27686_18_gram1411_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1411_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1411_left := by decide +kernel

private def box27686_18_gram1411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1411_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1411_right : Option (Grid 12) := box27686_18_gram1411_rightRows.map Grid.ofRows
private theorem box27686_18_gram1411_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1411_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1411_right := by decide +kernel

private def box27686_18_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1411_left.bind (run row27686Orientation.signs 32 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b1839173807387a184a19031b39881939783917387a19840917481939783807387a184a187419840849381939843847184a0984084a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1412_run0 : Option (Grid 12) := box27686_18_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1412_run0_eq : (box27686_18_gram1411_left.bind (run row27686Orientation.signs 32 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b1839173807387a184a19031b39881939783917387a19840917481939783807387a184a187419840849381939843847184a0984084a787a3807387a175a1a471a371)) = box27686_18_gram1412_run0 := by decide +kernel

private def box27686_18_gram1412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1412_run0.bind (run row27686Orientation.signs 24 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b183))).map Grid.toRows)
private def box27686_18_gram1412_run32 : Option (Grid 12) := box27686_18_gram1412_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1412_run32_eq : (box27686_18_gram1412_run0.bind (run row27686Orientation.signs 24 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b183)) = box27686_18_gram1412_run32 := by decide +kernel

private theorem box27686_18_gram1412_run : box27686_18_gram1411_left.bind (run row27686Orientation.signs 56 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b1839173807387a184a19031b39881939783917387a19840917481939783807387a184a187419840849381939843847184a0984084a787a3807387a175a1a471a371) = box27686_18_gram1412_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b1839173807387a184a19031b39881939783917387a19840917481939783807387a184a187419840849381939843847184a0984084a787a3807387a175a1a471a371 box27686_18_gram1412_run0_eq (box27686_18_gram1412_run32_eq)

def box27686_18_gram1412 : Tree 12 := .close 56 0x52b6b2735273b78187418490b598b398b198b59781939173b781957185718741973190319840b1849174b7939783b1839173807387a184a19031b39881939783917387a19840917481939783807387a184a187419840849381939843847184a0984084a787a3807387a175a1a471a371
private theorem box27686_18_gram1412_checked : box27686_18_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1411_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1412_run (by decide +kernel)

private def box27686_18_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1411_right.bind (run row27686Orientation.signs 31 0x98408073847187a181939840807376536372847187a181939840847184a0a94084938073507391434031984084a743a7a67587a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1413_run0 : Option (Grid 12) := box27686_18_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1413_run0_eq : (box27686_18_gram1411_right.bind (run row27686Orientation.signs 31 0x98408073847187a181939840807376536372847187a181939840847184a0a94084938073507391434031984084a743a7a67587a3a07387a175a1a471a371)) = box27686_18_gram1413_run0 := by decide +kernel

private theorem box27686_18_gram1413_run : box27686_18_gram1411_right.bind (run row27686Orientation.signs 31 0x98408073847187a181939840807376536372847187a181939840847184a0a94084938073507391434031984084a743a7a67587a3a07387a175a1a471a371) = box27686_18_gram1413_run0 :=
  box27686_18_gram1413_run0_eq

private def box27686_18_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1413_run0 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1413_left : Option (Grid 12) := box27686_18_gram1413_leftRows.map Grid.ofRows
private theorem box27686_18_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1413_run0 0 0 3 7 (70345649908121) false = box27686_18_gram1413_left := by decide +kernel

private def box27686_18_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1413_run0 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1413_right : Option (Grid 12) := box27686_18_gram1413_rightRows.map Grid.ofRows
private theorem box27686_18_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1413_run0 0 0 3 7 (70345649908121) true = box27686_18_gram1413_right := by decide +kernel

private def box27686_18_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1413_left.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a598a396a38273967287a19571a621862192a0a940974061a58193a27382732173a6539143635287a1a051874150314031327043a798a384938193a9835273914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1414_run0 : Option (Grid 12) := box27686_18_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1414_run0_eq : (box27686_18_gram1413_left.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a598a396a38273967287a19571a621862192a0a940974061a58193a27382732173a6539143635287a1a051874150314031327043a798a384938193a9835273914390436372a072a3715371437170313270)) = box27686_18_gram1414_run0 := by decide +kernel

private def box27686_18_gram1414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1414_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b896a561a598a396a38273967287a19571a6218621))).map Grid.toRows)
private def box27686_18_gram1414_run32 : Option (Grid 12) := box27686_18_gram1414_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1414_run32_eq : (box27686_18_gram1414_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b896a561a598a396a38273967287a19571a6218621)) = box27686_18_gram1414_run32 := by decide +kernel

private theorem box27686_18_gram1414_run : box27686_18_gram1413_left.bind (run row27686Orientation.signs 46 0x8162826186b996b896a561a598a396a38273967287a19571a621862192a0a940974061a58193a27382732173a6539143635287a1a051874150314031327043a798a384938193a9835273914390436372a072a3715371437170313270) = box27686_18_gram1414_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8162826186b996b896a561a598a396a38273967287a19571a621862192a0a940974061a58193a27382732173a6539143635287a1a051874150314031327043a798a384938193a9835273914390436372a072a3715371437170313270 box27686_18_gram1414_run0_eq (box27686_18_gram1414_run32_eq)

def box27686_18_gram1414 : Tree 12 := .close 46 0x8162826186b996b896a561a598a396a38273967287a19571a621862192a0a940974061a58193a27382732173a6539143635287a1a051874150314031327043a798a384938193a9835273914390436372a072a3715371437170313270
private theorem box27686_18_gram1414_checked : box27686_18_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1413_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1414_run (by decide +kernel)

private def box27686_18_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1413_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957186217621984061a5978382738073a65376929672635287a184a1874192a0a940974092a3849381939783a2735273217391436372a0515031403192a0327043a787a3a983a273a37153717031))).map Grid.toRows)
private def box27686_18_gram1415_run0 : Option (Grid 12) := box27686_18_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1415_run0_eq : (box27686_18_gram1413_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957186217621984061a5978382738073a65376929672635287a184a1874192a0a940974092a3849381939783a2735273217391436372a0515031403192a0327043a787a3a983a273a37153717031)) = box27686_18_gram1415_run0 := by decide +kernel

private def box27686_18_gram1415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1415_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563759671957186217621984061a597838273))).map Grid.toRows)
private def box27686_18_gram1415_run32 : Option (Grid 12) := box27686_18_gram1415_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1415_run32_eq : (box27686_18_gram1415_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563759671957186217621984061a597838273)) = box27686_18_gram1415_run32 := by decide +kernel

private theorem box27686_18_gram1415_run : box27686_18_gram1413_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6967563759671957186217621984061a5978382738073a65376929672635287a184a1874192a0a940974092a3849381939783a2735273217391436372a0515031403192a0327043a787a3a983a273a37153717031) = box27686_18_gram1415_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967563759671957186217621984061a5978382738073a65376929672635287a184a1874192a0a940974092a3849381939783a2735273217391436372a0515031403192a0327043a787a3a983a273a37153717031 box27686_18_gram1415_run0_eq (box27686_18_gram1415_run32_eq)

def box27686_18_gram1415 : Tree 12 := .close 46 0x63b996b8b39898b6967563759671957186217621984061a5978382738073a65376929672635287a184a1874192a0a940974092a3849381939783a2735273217391436372a0515031403192a0327043a787a3a983a273a37153717031
private theorem box27686_18_gram1415_checked : box27686_18_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1413_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1415_run (by decide +kernel)

def box27686_18_gram1413 : Tree 12 := .split 31 0x98408073847187a181939840807376536372847187a181939840847184a0a94084938073507391434031984084a743a7a67587a3a07387a175a1a471a371 3 7 (70345649908121) box27686_18_gram1414 box27686_18_gram1415
private theorem box27686_18_gram1413_checked : box27686_18_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1411_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1413_run box27686_18_gram1413_left_eq box27686_18_gram1413_right_eq box27686_18_gram1414_checked box27686_18_gram1415_checked

def box27686_18_gram1411 : Tree 12 := .split 14 0x8493987197314031327087a380a3a0739143a072a371637143717031 1 10 (126806222895172) box27686_18_gram1412 box27686_18_gram1413
private theorem box27686_18_gram1411_checked : box27686_18_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1410_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1411_run box27686_18_gram1411_left_eq box27686_18_gram1411_right_eq box27686_18_gram1412_checked box27686_18_gram1413_checked

private def box27686_18_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1410_right.bind (run row27686Orientation.signs 8 0x5031537140313270a07275a143717031))).map Grid.toRows)
private def box27686_18_gram1416_run0 : Option (Grid 12) := box27686_18_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1416_run0_eq : (box27686_18_gram1410_right.bind (run row27686Orientation.signs 8 0x5031537140313270a07275a143717031)) = box27686_18_gram1416_run0 := by decide +kernel

private theorem box27686_18_gram1416_run : box27686_18_gram1410_right.bind (run row27686Orientation.signs 8 0x5031537140313270a07275a143717031) = box27686_18_gram1416_run0 :=
  box27686_18_gram1416_run0_eq

private def box27686_18_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1416_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1416_left : Option (Grid 12) := box27686_18_gram1416_leftRows.map Grid.ofRows
private theorem box27686_18_gram1416_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1416_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1416_left := by decide +kernel

private def box27686_18_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1416_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1416_right : Option (Grid 12) := box27686_18_gram1416_rightRows.map Grid.ofRows
private theorem box27686_18_gram1416_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1416_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1416_right := by decide +kernel

private def box27686_18_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1416_left.bind (run row27686Orientation.signs 22 0x7653637287a18193a9409840705184a08493a073807350739143984084a743a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1417_run0 : Option (Grid 12) := box27686_18_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1417_run0_eq : (box27686_18_gram1416_left.bind (run row27686Orientation.signs 22 0x7653637287a18193a9409840705184a08493a073807350739143984084a743a787a3807387a175a1a471a371)) = box27686_18_gram1417_run0 := by decide +kernel

private theorem box27686_18_gram1417_run : box27686_18_gram1416_left.bind (run row27686Orientation.signs 22 0x7653637287a18193a9409840705184a08493a073807350739143984084a743a787a3807387a175a1a471a371) = box27686_18_gram1417_run0 :=
  box27686_18_gram1417_run0_eq

private def box27686_18_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1417_run0 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1417_left : Option (Grid 12) := box27686_18_gram1417_leftRows.map Grid.ofRows
private theorem box27686_18_gram1417_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1417_run0 0 0 3 7 (70345649908121) false = box27686_18_gram1417_left := by decide +kernel

private def box27686_18_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1417_run0 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1417_right : Option (Grid 12) := box27686_18_gram1417_rightRows.map Grid.ofRows
private theorem box27686_18_gram1417_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1417_run0 0 0 3 7 (70345649908121) true = box27686_18_gram1417_right := by decide +kernel

private def box27686_18_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1417_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a196719571973186217621984061a584938193827321738073a653914390437692635284719731403192a0327043a798a387a3a9839783a2735273a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1418_run0 : Option (Grid 12) := box27686_18_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1418_run0_eq : (box27686_18_gram1417_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a196719571973186217621984061a584938193827321738073a653914390437692635284719731403192a0327043a798a387a3a9839783a2735273a073a072a3715371437170313270)) = box27686_18_gram1418_run0 := by decide +kernel

private def box27686_18_gram1418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1418_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375978387a19671957197318621))).map Grid.toRows)
private def box27686_18_gram1418_run32 : Option (Grid 12) := box27686_18_gram1418_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1418_run32_eq : (box27686_18_gram1418_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375978387a19671957197318621)) = box27686_18_gram1418_run32 := by decide +kernel

private theorem box27686_18_gram1418_run : box27686_18_gram1417_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696756375978387a196719571973186217621984061a584938193827321738073a653914390437692635284719731403192a0327043a798a387a3a9839783a2735273a073a072a3715371437170313270) = box27686_18_gram1418_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696756375978387a196719571973186217621984061a584938193827321738073a653914390437692635284719731403192a0327043a798a387a3a9839783a2735273a073a072a3715371437170313270 box27686_18_gram1418_run0_eq (box27686_18_gram1418_run32_eq)

def box27686_18_gram1418 : Tree 12 := .close 44 0x63b996b8b39898b696756375978387a196719571973186217621984061a584938193827321738073a653914390437692635284719731403192a0327043a798a387a3a9839783a2735273a073a072a3715371437170313270
private theorem box27686_18_gram1418_checked : box27686_18_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1417_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1418_run (by decide +kernel)

private def box27686_18_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1417_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19671957197318621762161a598a3819382732173a65391437692635287a192a03270a94043a78193a9839783a2735273a073914390436372a072a37153714371973170313270))).map Grid.toRows)
private def box27686_18_gram1419_run0 : Option (Grid 12) := box27686_18_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1419_run0_eq : (box27686_18_gram1417_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19671957197318621762161a598a3819382732173a65391437692635287a192a03270a94043a78193a9839783a2735273a073914390436372a072a37153714371973170313270)) = box27686_18_gram1419_run0 := by decide +kernel

private def box27686_18_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1419_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675978387a1967195719731))).map Grid.toRows)
private def box27686_18_gram1419_run32 : Option (Grid 12) := box27686_18_gram1419_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1419_run32_eq : (box27686_18_gram1419_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675978387a1967195719731)) = box27686_18_gram1419_run32 := by decide +kernel

private theorem box27686_18_gram1419_run : box27686_18_gram1417_right.bind (run row27686Orientation.signs 41 0x86b996b898b69675978387a19671957197318621762161a598a3819382732173a65391437692635287a192a03270a94043a78193a9839783a2735273a073914390436372a072a37153714371973170313270) = box27686_18_gram1419_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b69675978387a19671957197318621762161a598a3819382732173a65391437692635287a192a03270a94043a78193a9839783a2735273a073914390436372a072a37153714371973170313270 box27686_18_gram1419_run0_eq (box27686_18_gram1419_run32_eq)

def box27686_18_gram1419 : Tree 12 := .close 41 0x86b996b898b69675978387a19671957197318621762161a598a3819382732173a65391437692635287a192a03270a94043a78193a9839783a2735273a073914390436372a072a37153714371973170313270
private theorem box27686_18_gram1419_checked : box27686_18_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1417_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1419_run (by decide +kernel)

def box27686_18_gram1417 : Tree 12 := .split 22 0x7653637287a18193a9409840705184a08493a073807350739143984084a743a787a3807387a175a1a471a371 3 7 (70345649908121) box27686_18_gram1418 box27686_18_gram1419
private theorem box27686_18_gram1417_checked : box27686_18_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1416_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1417_run box27686_18_gram1417_left_eq box27686_18_gram1417_right_eq box27686_18_gram1418_checked box27686_18_gram1419_checked

private def box27686_18_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1416_right.bind (run row27686Orientation.signs 32 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173a653635284a032708493827352736372a0517051973150313270984080739143904376a253717051403184a743a787a3a273507387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1420_run0 : Option (Grid 12) := box27686_18_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1420_run0_eq : (box27686_18_gram1416_right.bind (run row27686Orientation.signs 32 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173a653635284a032708493827352736372a0517051973150313270984080739143904376a253717051403184a743a787a3a273507387a175a1a471a371)) = box27686_18_gram1420_run0 := by decide +kernel

private def box27686_18_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1420_run0.bind (run row27686Orientation.signs 22 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_18_gram1420_run32 : Option (Grid 12) := box27686_18_gram1420_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1420_run32_eq : (box27686_18_gram1420_run0.bind (run row27686Orientation.signs 22 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_18_gram1420_run32 := by decide +kernel

private theorem box27686_18_gram1420_run : box27686_18_gram1416_right.bind (run row27686Orientation.signs 54 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173a653635284a032708493827352736372a0517051973150313270984080739143904376a253717051403184a743a787a3a273507387a175a1a471a371) = box27686_18_gram1420_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173a653635284a032708493827352736372a0517051973150313270984080739143904376a253717051403184a743a787a3a273507387a175a1a471a371 box27686_18_gram1420_run0_eq (box27686_18_gram1420_run32_eq)

private def box27686_18_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1420_run32 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1420_left : Option (Grid 12) := box27686_18_gram1420_leftRows.map Grid.ofRows
private theorem box27686_18_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1420_run32 0 0 3 7 (70345649908121) false = box27686_18_gram1420_left := by decide +kernel

private def box27686_18_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1420_run32 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1420_right : Option (Grid 12) := box27686_18_gram1420_rightRows.map Grid.ofRows
private theorem box27686_18_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1420_run32 0 0 3 7 (70345649908121) true = box27686_18_gram1420_right := by decide +kernel

private def box27686_18_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1420_left.bind (run row27686Orientation.signs 17 0x826186b996b898b6617582a38193a273217391439671a37143719731862176213270))).map Grid.toRows)
private def box27686_18_gram1421_run0 : Option (Grid 12) := box27686_18_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1421_run0_eq : (box27686_18_gram1420_left.bind (run row27686Orientation.signs 17 0x826186b996b898b6617582a38193a273217391439671a37143719731862176213270)) = box27686_18_gram1421_run0 := by decide +kernel

private theorem box27686_18_gram1421_run : box27686_18_gram1420_left.bind (run row27686Orientation.signs 17 0x826186b996b898b6617582a38193a273217391439671a37143719731862176213270) = box27686_18_gram1421_run0 :=
  box27686_18_gram1421_run0_eq

def box27686_18_gram1421 : Tree 12 := .close 17 0x826186b996b898b6617582a38193a273217391439671a37143719731862176213270
private theorem box27686_18_gram1421_checked : box27686_18_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1420_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1421_run (by decide +kernel)

private def box27686_18_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1420_right.bind (run row27686Orientation.signs 12 0x826186b996b898b6617582a321739671a371973186217621))).map Grid.toRows)
private def box27686_18_gram1422_run0 : Option (Grid 12) := box27686_18_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1422_run0_eq : (box27686_18_gram1420_right.bind (run row27686Orientation.signs 12 0x826186b996b898b6617582a321739671a371973186217621)) = box27686_18_gram1422_run0 := by decide +kernel

private theorem box27686_18_gram1422_run : box27686_18_gram1420_right.bind (run row27686Orientation.signs 12 0x826186b996b898b6617582a321739671a371973186217621) = box27686_18_gram1422_run0 :=
  box27686_18_gram1422_run0_eq

def box27686_18_gram1422 : Tree 12 := .close 12 0x826186b996b898b6617582a321739671a371973186217621
private theorem box27686_18_gram1422_checked : box27686_18_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1420_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1422_run (by decide +kernel)

def box27686_18_gram1420 : Tree 12 := .split 54 0x86b961759671762161a5819376a2a62161a5a621984061a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173a653635284a032708493827352736372a0517051973150313270984080739143904376a253717051403184a743a787a3a273507387a175a1a471a371 3 7 (70345649908121) box27686_18_gram1421 box27686_18_gram1422
private theorem box27686_18_gram1420_checked : box27686_18_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1416_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1420_run box27686_18_gram1420_left_eq box27686_18_gram1420_right_eq box27686_18_gram1421_checked box27686_18_gram1422_checked

def box27686_18_gram1416 : Tree 12 := .split 8 0x5031537140313270a07275a143717031 1 10 (126806222895172) box27686_18_gram1417 box27686_18_gram1420
private theorem box27686_18_gram1416_checked : box27686_18_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1410_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1416_run box27686_18_gram1416_left_eq box27686_18_gram1416_right_eq box27686_18_gram1417_checked box27686_18_gram1420_checked

def box27686_18_gram1410 : Tree 12 := .split 3 0x923043a7a371 1 7 (-57813678873001) box27686_18_gram1411 box27686_18_gram1416
theorem box27686_18_gram1410_checked : box27686_18_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1409_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1410_run box27686_18_gram1410_left_eq box27686_18_gram1410_right_eq box27686_18_gram1411_checked box27686_18_gram1416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
