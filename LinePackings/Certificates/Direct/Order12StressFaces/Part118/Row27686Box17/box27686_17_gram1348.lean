module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1347_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_17_gram1348_run0 : Option (Grid 12) := box27686_17_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1348_run0_eq : (box27686_17_gram1347_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_17_gram1348_run0 := by decide +kernel

private theorem box27686_17_gram1348_run : box27686_17_gram1347_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_17_gram1348_run0 :=
  box27686_17_gram1348_run0_eq

private def box27686_17_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1348_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1348_left : Option (Grid 12) := box27686_17_gram1348_leftRows.map Grid.ofRows
private theorem box27686_17_gram1348_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1348_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1348_left := by decide +kernel

private def box27686_17_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1348_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1348_right : Option (Grid 12) := box27686_17_gram1348_rightRows.map Grid.ofRows
private theorem box27686_17_gram1348_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1348_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1348_right := by decide +kernel

private def box27686_17_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1348_left.bind (run row27686Orientation.signs 18 0x84939840849384a09840807397314031327084a787a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1349_run0 : Option (Grid 12) := box27686_17_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1349_run0_eq : (box27686_17_gram1348_left.bind (run row27686Orientation.signs 18 0x84939840849384a09840807397314031327084a787a3a0739143a072a471a37143717031)) = box27686_17_gram1349_run0 := by decide +kernel

private theorem box27686_17_gram1349_run : box27686_17_gram1348_left.bind (run row27686Orientation.signs 18 0x84939840849384a09840807397314031327084a787a3a0739143a072a471a37143717031) = box27686_17_gram1349_run0 :=
  box27686_17_gram1349_run0_eq

private def box27686_17_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1349_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1349_left : Option (Grid 12) := box27686_17_gram1349_leftRows.map Grid.ofRows
private theorem box27686_17_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1349_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1349_left := by decide +kernel

private def box27686_17_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1349_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1349_right : Option (Grid 12) := box27686_17_gram1349_rightRows.map Grid.ofRows
private theorem box27686_17_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1349_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1349_right := by decide +kernel

private def box27686_17_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1349_left.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b193819397839173807387a184718741903198409174819397839173807387a184a18741b39898a3819397839843847154715371874184a0a94087a3a983a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1350_run0 : Option (Grid 12) := box27686_17_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1350_run0_eq : (box27686_17_gram1349_left.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b193819397839173807387a184718741903198409174819397839173807387a184a18741b39898a3819397839843847154715371874184a0a94087a3a983a073807387a175a1a471a371)) = box27686_17_gram1350_run0 := by decide +kernel

private def box27686_17_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1350_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b1938193978391738073))).map Grid.toRows)
private def box27686_17_gram1350_run32 : Option (Grid 12) := box27686_17_gram1350_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1350_run32_eq : (box27686_17_gram1350_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b1938193978391738073)) = box27686_17_gram1350_run32 := by decide +kernel

private def box27686_17_gram1350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1350_run32.bind (run row27686Orientation.signs 21 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781))).map Grid.toRows)
private def box27686_17_gram1350_run64 : Option (Grid 12) := box27686_17_gram1350_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1350_run64_eq : (box27686_17_gram1350_run32.bind (run row27686Orientation.signs 21 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781)) = box27686_17_gram1350_run64 := by decide +kernel

private theorem box27686_17_gram1350_run : box27686_17_gram1349_left.bind (run row27686Orientation.signs 85 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b193819397839173807387a184718741903198409174819397839173807387a184a18741b39898a3819397839843847154715371874184a0a94087a3a983a073807387a175a1a471a371) = box27686_17_gram1350_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b193819397839173807387a184718741903198409174819397839173807387a184a18741b39898a3819397839843847154715371874184a0a94087a3a983a073807387a175a1a471a371 box27686_17_gram1350_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b1938193978391738073 box27686_17_gram1350_run32_eq (box27686_17_gram1350_run64_eq))

def box27686_17_gram1350 : Tree 12 := .close 85 0xb1626152b281b19882a752b6b265b584b1849174819397839873b273827352739173217387a154a1b781b481a481b571857184718741973184909840b398b19884a79174b79381939783b1839173807387a1b781874190319840b398b1849174b193819397839173807387a184718741903198409174819397839173807387a184a18741b39898a3819397839843847154715371874184a0a94087a3a983a073807387a175a1a471a371
private theorem box27686_17_gram1350_checked : box27686_17_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1349_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1350_run (by decide +kernel)

private def box27686_17_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1349_right.bind (run row27686Orientation.signs 24 0x7692978387a192a3819392a0a94098408471a051503184a0807350739143537143a787a3a983a273a07375a1a471a371))).map Grid.toRows)
private def box27686_17_gram1351_run0 : Option (Grid 12) := box27686_17_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1351_run0_eq : (box27686_17_gram1349_right.bind (run row27686Orientation.signs 24 0x7692978387a192a3819392a0a94098408471a051503184a0807350739143537143a787a3a983a273a07375a1a471a371)) = box27686_17_gram1351_run0 := by decide +kernel

private theorem box27686_17_gram1351_run : box27686_17_gram1349_right.bind (run row27686Orientation.signs 24 0x7692978387a192a3819392a0a94098408471a051503184a0807350739143537143a787a3a983a273a07375a1a471a371) = box27686_17_gram1351_run0 :=
  box27686_17_gram1351_run0_eq

private def box27686_17_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1351_run0 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1351_left : Option (Grid 12) := box27686_17_gram1351_leftRows.map Grid.ofRows
private theorem box27686_17_gram1351_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1351_run0 0 0 3 7 (69996071929783) false = box27686_17_gram1351_left := by decide +kernel

private def box27686_17_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1351_run0 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1351_right : Option (Grid 12) := box27686_17_gram1351_rightRows.map Grid.ofRows
private theorem box27686_17_gram1351_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1351_run0 0 0 3 7 (69996071929783) true = box27686_17_gram1351_right := by decide +kernel

private def box27686_17_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1351_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a396729571a6218621a9409840974061a592a38193a273827321738073a6539143904363524031327043a787a3a98352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1352_run0 : Option (Grid 12) := box27686_17_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1352_run0_eq : (box27686_17_gram1351_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a396729571a6218621a9409840974061a592a38193a273827321738073a6539143904363524031327043a787a3a98352736372a072a3715371437170313270)) = box27686_17_gram1352_run0 := by decide +kernel

private def box27686_17_gram1352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1352_run0.bind (run row27686Orientation.signs 5 0x826186b996b896a561a5))).map Grid.toRows)
private def box27686_17_gram1352_run32 : Option (Grid 12) := box27686_17_gram1352_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1352_run32_eq : (box27686_17_gram1352_run0.bind (run row27686Orientation.signs 5 0x826186b996b896a561a5)) = box27686_17_gram1352_run32 := by decide +kernel

private theorem box27686_17_gram1352_run : box27686_17_gram1351_left.bind (run row27686Orientation.signs 37 0x826186b996b896a561a598a396729571a6218621a9409840974061a592a38193a273827321738073a6539143904363524031327043a787a3a98352736372a072a3715371437170313270) = box27686_17_gram1352_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b896a561a598a396729571a6218621a9409840974061a592a38193a273827321738073a6539143904363524031327043a787a3a98352736372a072a3715371437170313270 box27686_17_gram1352_run0_eq (box27686_17_gram1352_run32_eq)

def box27686_17_gram1352 : Tree 12 := .close 37 0x826186b996b896a561a598a396729571a6218621a9409840974061a592a38193a273827321738073a6539143904363524031327043a787a3a98352736372a072a3715371437170313270
private theorem box27686_17_gram1352_checked : box27686_17_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1351_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1352_run (by decide +kernel)

private def box27686_17_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1351_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a3827387a19571a6218621a9409840974061a58193a273827321738073a653914390436352a05150314031327043a787a3a98352736372a072a371537170313270))).map Grid.toRows)
private def box27686_17_gram1353_run0 : Option (Grid 12) := box27686_17_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1353_run0_eq : (box27686_17_gram1351_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a3827387a19571a6218621a9409840974061a58193a273827321738073a653914390436352a05150314031327043a787a3a98352736372a072a371537170313270)) = box27686_17_gram1353_run0 := by decide +kernel

private def box27686_17_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1353_run0.bind (run row27686Orientation.signs 6 0x826186b996b896a561a598a3))).map Grid.toRows)
private def box27686_17_gram1353_run32 : Option (Grid 12) := box27686_17_gram1353_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1353_run32_eq : (box27686_17_gram1353_run0.bind (run row27686Orientation.signs 6 0x826186b996b896a561a598a3)) = box27686_17_gram1353_run32 := by decide +kernel

private theorem box27686_17_gram1353_run : box27686_17_gram1351_right.bind (run row27686Orientation.signs 38 0x826186b996b896a561a598a3827387a19571a6218621a9409840974061a58193a273827321738073a653914390436352a05150314031327043a787a3a98352736372a072a371537170313270) = box27686_17_gram1353_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b896a561a598a3827387a19571a6218621a9409840974061a58193a273827321738073a653914390436352a05150314031327043a787a3a98352736372a072a371537170313270 box27686_17_gram1353_run0_eq (box27686_17_gram1353_run32_eq)

def box27686_17_gram1353 : Tree 12 := .close 38 0x826186b996b896a561a598a3827387a19571a6218621a9409840974061a58193a273827321738073a653914390436352a05150314031327043a787a3a98352736372a072a371537170313270
private theorem box27686_17_gram1353_checked : box27686_17_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1351_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1353_run (by decide +kernel)

def box27686_17_gram1351 : Tree 12 := .split 24 0x7692978387a192a3819392a0a94098408471a051503184a0807350739143537143a787a3a983a273a07375a1a471a371 3 7 (69996071929783) box27686_17_gram1352 box27686_17_gram1353
private theorem box27686_17_gram1351_checked : box27686_17_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1349_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1351_run box27686_17_gram1351_left_eq box27686_17_gram1351_right_eq box27686_17_gram1352_checked box27686_17_gram1353_checked

def box27686_17_gram1349 : Tree 12 := .split 18 0x84939840849384a09840807397314031327084a787a3a0739143a072a471a37143717031 1 10 (126464569001375) box27686_17_gram1350 box27686_17_gram1351
private theorem box27686_17_gram1349_checked : box27686_17_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1348_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1349_run box27686_17_gram1349_left_eq box27686_17_gram1349_right_eq box27686_17_gram1350_checked box27686_17_gram1351_checked

private def box27686_17_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1348_right.bind (run row27686Orientation.signs 11 0x6372765363727653637250313270a072537143717031))).map Grid.toRows)
private def box27686_17_gram1354_run0 : Option (Grid 12) := box27686_17_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1354_run0_eq : (box27686_17_gram1348_right.bind (run row27686Orientation.signs 11 0x6372765363727653637250313270a072537143717031)) = box27686_17_gram1354_run0 := by decide +kernel

private theorem box27686_17_gram1354_run : box27686_17_gram1348_right.bind (run row27686Orientation.signs 11 0x6372765363727653637250313270a072537143717031) = box27686_17_gram1354_run0 :=
  box27686_17_gram1354_run0_eq

private def box27686_17_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1354_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1354_left : Option (Grid 12) := box27686_17_gram1354_leftRows.map Grid.ofRows
private theorem box27686_17_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1354_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1354_left := by decide +kernel

private def box27686_17_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1354_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1354_right : Option (Grid 12) := box27686_17_gram1354_rightRows.map Grid.ofRows
private theorem box27686_17_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1354_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1354_right := by decide +kernel

private def box27686_17_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1354_left.bind (run row27686Orientation.signs 23 0x63727653637276539840527332707051503184a0a0738073507354715371403184a743a787a375a182a1a471a371))).map Grid.toRows)
private def box27686_17_gram1355_run0 : Option (Grid 12) := box27686_17_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1355_run0_eq : (box27686_17_gram1354_left.bind (run row27686Orientation.signs 23 0x63727653637276539840527332707051503184a0a0738073507354715371403184a743a787a375a182a1a471a371)) = box27686_17_gram1355_run0 := by decide +kernel

private theorem box27686_17_gram1355_run : box27686_17_gram1354_left.bind (run row27686Orientation.signs 23 0x63727653637276539840527332707051503184a0a0738073507354715371403184a743a787a375a182a1a471a371) = box27686_17_gram1355_run0 :=
  box27686_17_gram1355_run0_eq

private def box27686_17_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1355_run0 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1355_left : Option (Grid 12) := box27686_17_gram1355_leftRows.map Grid.ofRows
private theorem box27686_17_gram1355_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1355_run0 0 0 3 7 (69996071929783) false = box27686_17_gram1355_left := by decide +kernel

private def box27686_17_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1355_run0 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1355_right : Option (Grid 12) := box27686_17_gram1355_rightRows.map Grid.ofRows
private theorem box27686_17_gram1355_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1355_run0 0 0 3 7 (69996071929783) true = box27686_17_gram1355_right := by decide +kernel

private def box27686_17_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1355_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967195718621762161a598a382732173a6537692635287a1973192a03270a940984087a38193a9839783a2735273a07391439043a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1356_run0 : Option (Grid 12) := box27686_17_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1356_run0_eq : (box27686_17_gram1355_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967195718621762161a598a382732173a6537692635287a1973192a03270a940984087a38193a9839783a2735273a07391439043a3715371437170313270)) = box27686_17_gram1356_run0 := by decide +kernel

private def box27686_17_gram1356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1356_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375))).map Grid.toRows)
private def box27686_17_gram1356_run32 : Option (Grid 12) := box27686_17_gram1356_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1356_run32_eq : (box27686_17_gram1356_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375)) = box27686_17_gram1356_run32 := by decide +kernel

private theorem box27686_17_gram1356_run : box27686_17_gram1355_left.bind (run row27686Orientation.signs 38 0x63b996b8b39898b6967563759783967195718621762161a598a382732173a6537692635287a1973192a03270a940984087a38193a9839783a2735273a07391439043a3715371437170313270) = box27686_17_gram1356_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b6967563759783967195718621762161a598a382732173a6537692635287a1973192a03270a940984087a38193a9839783a2735273a07391439043a3715371437170313270 box27686_17_gram1356_run0_eq (box27686_17_gram1356_run32_eq)

def box27686_17_gram1356 : Tree 12 := .close 38 0x63b996b8b39898b6967563759783967195718621762161a598a382732173a6537692635287a1973192a03270a940984087a38193a9839783a2735273a07391439043a3715371437170313270
private theorem box27686_17_gram1356_checked : box27686_17_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1355_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1356_run (by decide +kernel)

private def box27686_17_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1355_right.bind (run row27686Orientation.signs 32 0x98b69675978387a19671957197318621762196b861a598a381939783827321739543914387a19571a62186213270a940984043a761a584938193a9839783a27382732173a0738073a653765391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1357_run0 : Option (Grid 12) := box27686_17_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1357_run0_eq : (box27686_17_gram1355_right.bind (run row27686Orientation.signs 32 0x98b69675978387a19671957197318621762196b861a598a381939783827321739543914387a19571a62186213270a940984043a761a584938193a9839783a27382732173a0738073a653765391439043a0726352a3715371437170313270)) = box27686_17_gram1357_run0 := by decide +kernel

private def box27686_17_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1357_run0.bind (run row27686Orientation.signs 15 0x98b69675978387a19671957197318621762196b861a598a3819397838273))).map Grid.toRows)
private def box27686_17_gram1357_run32 : Option (Grid 12) := box27686_17_gram1357_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1357_run32_eq : (box27686_17_gram1357_run0.bind (run row27686Orientation.signs 15 0x98b69675978387a19671957197318621762196b861a598a3819397838273)) = box27686_17_gram1357_run32 := by decide +kernel

private theorem box27686_17_gram1357_run : box27686_17_gram1355_right.bind (run row27686Orientation.signs 47 0x98b69675978387a19671957197318621762196b861a598a381939783827321739543914387a19571a62186213270a940984043a761a584938193a9839783a27382732173a0738073a653765391439043a0726352a3715371437170313270) = box27686_17_gram1357_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b69675978387a19671957197318621762196b861a598a381939783827321739543914387a19571a62186213270a940984043a761a584938193a9839783a27382732173a0738073a653765391439043a0726352a3715371437170313270 box27686_17_gram1357_run0_eq (box27686_17_gram1357_run32_eq)

def box27686_17_gram1357 : Tree 12 := .close 47 0x98b69675978387a19671957197318621762196b861a598a381939783827321739543914387a19571a62186213270a940984043a761a584938193a9839783a27382732173a0738073a653765391439043a0726352a3715371437170313270
private theorem box27686_17_gram1357_checked : box27686_17_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1355_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1357_run (by decide +kernel)

def box27686_17_gram1355 : Tree 12 := .split 23 0x63727653637276539840527332707051503184a0a0738073507354715371403184a743a787a375a182a1a471a371 3 7 (69996071929783) box27686_17_gram1356 box27686_17_gram1357
private theorem box27686_17_gram1355_checked : box27686_17_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1354_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1355_run box27686_17_gram1355_left_eq box27686_17_gram1355_right_eq box27686_17_gram1356_checked box27686_17_gram1357_checked

private def box27686_17_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1354_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a03270984061a58493a27321738073a6537653635287a1a05170519731503184a0327098405273a0738073914353717051403184a743a787a3507375a1a471a371))).map Grid.toRows)
private def box27686_17_gram1358_run0 : Option (Grid 12) := box27686_17_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1358_run0_eq : (box27686_17_gram1354_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a03270984061a58493a27321738073a6537653635287a1a05170519731503184a0327098405273a0738073914353717051403184a743a787a3507375a1a471a371)) = box27686_17_gram1358_run0 := by decide +kernel

private def box27686_17_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1358_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a0))).map Grid.toRows)
private def box27686_17_gram1358_run32 : Option (Grid 12) := box27686_17_gram1358_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1358_run32_eq : (box27686_17_gram1358_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a0)) = box27686_17_gram1358_run32 := by decide +kernel

private theorem box27686_17_gram1358_run : box27686_17_gram1354_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a03270984061a58493a27321738073a6537653635287a1a05170519731503184a0327098405273a0738073914353717051403184a743a787a3507375a1a471a371) = box27686_17_gram1358_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a03270984061a58493a27321738073a6537653635287a1a05170519731503184a0327098405273a0738073914353717051403184a743a787a3507375a1a471a371 box27686_17_gram1358_run0_eq (box27686_17_gram1358_run32_eq)

def box27686_17_gram1358 : Tree 12 := .close 59 0x63b996b8b39898b6637596718621762186b996b8617596718621762161a58193a621984061a58471a62161a5819382732173a62184a03270984061a58493a27321738073a6537653635287a1a05170519731503184a0327098405273a0738073914353717051403184a743a787a3507375a1a471a371
private theorem box27686_17_gram1358_checked : box27686_17_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1354_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1358_run (by decide +kernel)

def box27686_17_gram1354 : Tree 12 := .split 11 0x6372765363727653637250313270a072537143717031 1 10 (126464569001375) box27686_17_gram1355 box27686_17_gram1358
private theorem box27686_17_gram1354_checked : box27686_17_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1348_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1354_run box27686_17_gram1354_left_eq box27686_17_gram1354_right_eq box27686_17_gram1355_checked box27686_17_gram1358_checked

def box27686_17_gram1348 : Tree 12 := .split 3 0x923043a7a371 1 7 (-57337508458919) box27686_17_gram1349 box27686_17_gram1354
theorem box27686_17_gram1348_checked : box27686_17_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1347_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1348_run box27686_17_gram1348_left_eq box27686_17_gram1348_right_eq box27686_17_gram1349_checked box27686_17_gram1354_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
