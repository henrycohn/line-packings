module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram662_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_9_gram663_run0 : Option (Grid 12) := box27686_9_gram663_run0Rows.map Grid.ofRows
private theorem box27686_9_gram663_run0_eq : (box27686_9_gram662_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_9_gram663_run0 := by decide +kernel

private theorem box27686_9_gram663_run : box27686_9_gram662_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_9_gram663_run0 :=
  box27686_9_gram663_run0_eq

private def box27686_9_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram663_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram663_left : Option (Grid 12) := box27686_9_gram663_leftRows.map Grid.ofRows
private theorem box27686_9_gram663_left_eq : splitChild? row27686Orientation.signs box27686_9_gram663_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram663_left := by decide +kernel

private def box27686_9_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram663_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram663_right : Option (Grid 12) := box27686_9_gram663_rightRows.map Grid.ofRows
private theorem box27686_9_gram663_right_eq : splitChild? row27686Orientation.signs box27686_9_gram663_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram663_right := by decide +kernel

private def box27686_9_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram663_left.bind (run row27686Orientation.signs 32 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840632091749783807387a181939174978387a1403184a08193217391436072437198a0a9803270a94084a743a7a974a0738073a07287a175a1a471a37197317031))).map Grid.toRows)
private def box27686_9_gram664_run0 : Option (Grid 12) := box27686_9_gram664_run0Rows.map Grid.ofRows
private theorem box27686_9_gram664_run0_eq : (box27686_9_gram663_left.bind (run row27686Orientation.signs 32 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840632091749783807387a181939174978387a1403184a08193217391436072437198a0a9803270a94084a743a7a974a0738073a07287a175a1a471a37197317031)) = box27686_9_gram664_run0 := by decide +kernel

private def box27686_9_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram664_run0.bind (run row27686Orientation.signs 32 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840))).map Grid.toRows)
private def box27686_9_gram664_run32 : Option (Grid 12) := box27686_9_gram664_run32Rows.map Grid.ofRows
private theorem box27686_9_gram664_run32_eq : (box27686_9_gram664_run0.bind (run row27686Orientation.signs 32 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840)) = box27686_9_gram664_run32 := by decide +kernel

private def box27686_9_gram664_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram664_run32.bind (run row27686Orientation.signs 5 0xb1848193b18391736072))).map Grid.toRows)
private def box27686_9_gram664_run64 : Option (Grid 12) := box27686_9_gram664_run64Rows.map Grid.ofRows
private theorem box27686_9_gram664_run64_eq : (box27686_9_gram664_run32.bind (run row27686Orientation.signs 5 0xb1848193b18391736072)) = box27686_9_gram664_run64 := by decide +kernel

private theorem box27686_9_gram664_run : box27686_9_gram663_left.bind (run row27686Orientation.signs 69 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840632091749783807387a181939174978387a1403184a08193217391436072437198a0a9803270a94084a743a7a974a0738073a07287a175a1a471a37197317031) = box27686_9_gram664_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840632091749783807387a181939174978387a1403184a08193217391436072437198a0a9803270a94084a743a7a974a0738073a07287a175a1a471a37197317031 box27686_9_gram664_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840 box27686_9_gram664_run32_eq (box27686_9_gram664_run64_eq))

private def box27686_9_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram664_run64 0 0 1 10 (100340092529786) false).map Grid.toRows)
private def box27686_9_gram664_left : Option (Grid 12) := box27686_9_gram664_leftRows.map Grid.ofRows
private theorem box27686_9_gram664_left_eq : splitChild? row27686Orientation.signs box27686_9_gram664_run64 0 0 1 10 (100340092529786) false = box27686_9_gram664_left := by decide +kernel

private def box27686_9_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram664_run64 0 0 1 10 (100340092529786) true).map Grid.toRows)
private def box27686_9_gram664_right : Option (Grid 12) := box27686_9_gram664_rightRows.map Grid.ofRows
private theorem box27686_9_gram664_right_eq : splitChild? row27686Orientation.signs box27686_9_gram664_run64 0 0 1 10 (100340092529786) true = box27686_9_gram664_right := by decide +kernel

private def box27686_9_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram664_left.bind (run row27686Orientation.signs 32 0x52b6b2a1ba81b198b597b197ba8591748193978391835273817387a1b781957185718541973184909840b198b597b1849174819397839183a2738173807387a175a184a154a1b7819571a4718731))).map Grid.toRows)
private def box27686_9_gram665_run0 : Option (Grid 12) := box27686_9_gram665_run0Rows.map Grid.ofRows
private theorem box27686_9_gram665_run0_eq : (box27686_9_gram664_left.bind (run row27686Orientation.signs 32 0x52b6b2a1ba81b198b597b197ba8591748193978391835273817387a1b781957185718541973184909840b198b597b1849174819397839183a2738173807387a175a184a154a1b7819571a4718731)) = box27686_9_gram665_run0 := by decide +kernel

private def box27686_9_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram665_run0.bind (run row27686Orientation.signs 7 0x52b6b2a1ba81b198b597b197ba85))).map Grid.toRows)
private def box27686_9_gram665_run32 : Option (Grid 12) := box27686_9_gram665_run32Rows.map Grid.ofRows
private theorem box27686_9_gram665_run32_eq : (box27686_9_gram665_run0.bind (run row27686Orientation.signs 7 0x52b6b2a1ba81b198b597b197ba85)) = box27686_9_gram665_run32 := by decide +kernel

private theorem box27686_9_gram665_run : box27686_9_gram664_left.bind (run row27686Orientation.signs 39 0x52b6b2a1ba81b198b597b197ba8591748193978391835273817387a1b781957185718541973184909840b198b597b1849174819397839183a2738173807387a175a184a154a1b7819571a4718731) = box27686_9_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b2a1ba81b198b597b197ba8591748193978391835273817387a1b781957185718541973184909840b198b597b1849174819397839183a2738173807387a175a184a154a1b7819571a4718731 box27686_9_gram665_run0_eq (box27686_9_gram665_run32_eq)

def box27686_9_gram665 : Tree 12 := .close 39 0x52b6b2a1ba81b198b597b197ba8591748193978391835273817387a1b781957185718541973184909840b198b597b1849174819397839183a2738173807387a175a184a154a1b7819571a4718731
private theorem box27686_9_gram665_checked : box27686_9_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram665_run (by decide +kernel)

private def box27686_9_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram664_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571847154715371954197319031403192a0b19843a7b197b184a9749174a9839783a273a0738073765387a175a154a1b781a4718471a37187319031849098406320))).map Grid.toRows)
private def box27686_9_gram666_run0 : Option (Grid 12) := box27686_9_gram666_run0Rows.map Grid.ofRows
private theorem box27686_9_gram666_run0_eq : (box27686_9_gram664_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571847154715371954197319031403192a0b19843a7b197b184a9749174a9839783a273a0738073765387a175a154a1b781a4718471a37187319031849098406320)) = box27686_9_gram666_run0 := by decide +kernel

private def box27686_9_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram666_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571))).map Grid.toRows)
private def box27686_9_gram666_run32 : Option (Grid 12) := box27686_9_gram666_run32Rows.map Grid.ofRows
private theorem box27686_9_gram666_run32_eq : (box27686_9_gram666_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571)) = box27686_9_gram666_run32 := by decide +kernel

private def box27686_9_gram666_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram666_run32.bind (run row27686Orientation.signs 16 0x64a06490a68096806480861086b960a996b896a586a5a974a653635261529571))).map Grid.toRows)
private def box27686_9_gram666_run64 : Option (Grid 12) := box27686_9_gram666_run64Rows.map Grid.ofRows
private theorem box27686_9_gram666_run64_eq : (box27686_9_gram666_run32.bind (run row27686Orientation.signs 16 0x64a06490a68096806480861086b960a996b896a586a5a974a653635261529571)) = box27686_9_gram666_run64 := by decide +kernel

private theorem box27686_9_gram666_run : box27686_9_gram664_right.bind (run row27686Orientation.signs 80 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571847154715371954197319031403192a0b19843a7b197b184a9749174a9839783a273a0738073765387a175a154a1b781a4718471a37187319031849098406320) = box27686_9_gram666_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571847154715371954197319031403192a0b19843a7b197b184a9749174a9839783a273a0738073765387a175a154a1b781a4718471a37187319031849098406320 box27686_9_gram666_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571 box27686_9_gram666_run32_eq (box27686_9_gram666_run64_eq))

def box27686_9_gram666 : Tree 12 := .close 80 0x64a06490a68096806480861086b960a996b896a586a5a974a6536352615295718571954197313270984052b6a685917497838573a07380739672647287a1847170519031503142a084909840b597b29781935273917350736072b78195718571847154715371954197319031403192a0b19843a7b197b184a9749174a9839783a273a0738073765387a175a154a1b781a4718471a37187319031849098406320
private theorem box27686_9_gram666_checked : box27686_9_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram666_run (by decide +kernel)

def box27686_9_gram664 : Tree 12 := .split 69 0xb1848193b183917360728471973190318490b3989174b7939783807387a1873190319840b39881939173847198409174978387a184a181939173917497838073765387a1819384909840632091749783807387a181939174978387a1403184a08193217391436072437198a0a9803270a94084a743a7a974a0738073a07287a175a1a471a37197317031 1 10 (100340092529786) box27686_9_gram665 box27686_9_gram666
private theorem box27686_9_gram664_checked : box27686_9_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram664_run box27686_9_gram664_left_eq box27686_9_gram664_right_eq box27686_9_gram665_checked box27686_9_gram666_checked

private def box27686_9_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram663_right.bind (run row27686Orientation.signs 3 0xa07254717031))).map Grid.toRows)
private def box27686_9_gram667_run0 : Option (Grid 12) := box27686_9_gram667_run0Rows.map Grid.ofRows
private theorem box27686_9_gram667_run0_eq : (box27686_9_gram663_right.bind (run row27686Orientation.signs 3 0xa07254717031)) = box27686_9_gram667_run0 := by decide +kernel

private theorem box27686_9_gram667_run : box27686_9_gram663_right.bind (run row27686Orientation.signs 3 0xa07254717031) = box27686_9_gram667_run0 :=
  box27686_9_gram667_run0_eq

private def box27686_9_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram667_run0 0 0 1 10 (100340092529786) false).map Grid.toRows)
private def box27686_9_gram667_left : Option (Grid 12) := box27686_9_gram667_leftRows.map Grid.ofRows
private theorem box27686_9_gram667_left_eq : splitChild? row27686Orientation.signs box27686_9_gram667_run0 0 0 1 10 (100340092529786) false = box27686_9_gram667_left := by decide +kernel

private def box27686_9_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram667_run0 0 0 1 10 (100340092529786) true).map Grid.toRows)
private def box27686_9_gram667_right : Option (Grid 12) := box27686_9_gram667_rightRows.map Grid.ofRows
private theorem box27686_9_gram667_right_eq : splitChild? row27686Orientation.signs box27686_9_gram667_run0 0 0 1 10 (100340092529786) true = box27686_9_gram667_right := by decide +kernel

private def box27686_9_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram667_left.bind (run row27686Orientation.signs 12 0x87a154714051983084a781738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_9_gram668_run0 : Option (Grid 12) := box27686_9_gram668_run0Rows.map Grid.ofRows
private theorem box27686_9_gram668_run0_eq : (box27686_9_gram667_left.bind (run row27686Orientation.signs 12 0x87a154714051983084a781738073507387a175a154a1a471)) = box27686_9_gram668_run0 := by decide +kernel

private theorem box27686_9_gram668_run : box27686_9_gram667_left.bind (run row27686Orientation.signs 12 0x87a154714051983084a781738073507387a175a154a1a471) = box27686_9_gram668_run0 :=
  box27686_9_gram668_run0_eq

private def box27686_9_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram668_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram668_left : Option (Grid 12) := box27686_9_gram668_leftRows.map Grid.ofRows
private theorem box27686_9_gram668_left_eq : splitChild? row27686Orientation.signs box27686_9_gram668_run0 0 0 3 7 (91298003731872) false = box27686_9_gram668_left := by decide +kernel

private def box27686_9_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram668_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram668_right : Option (Grid 12) := box27686_9_gram668_rightRows.map Grid.ofRows
private theorem box27686_9_gram668_right_eq : splitChild? row27686Orientation.signs box27686_9_gram668_run0 0 0 3 7 (91298003731872) true = box27686_9_gram668_right := by decide +kernel

private def box27686_9_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram668_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759671867195417621984096b886a561a59783857381732173a65376539143635287a184a1405184a032709830632043a752738173a073807350736072a371537170313270))).map Grid.toRows)
private def box27686_9_gram669_run0 : Option (Grid 12) := box27686_9_gram669_run0Rows.map Grid.ofRows
private theorem box27686_9_gram669_run0_eq : (box27686_9_gram668_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759671867195417621984096b886a561a59783857381732173a65376539143635287a184a1405184a032709830632043a752738173a073807350736072a371537170313270)) = box27686_9_gram669_run0 := by decide +kernel

private def box27686_9_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram669_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967596718671))).map Grid.toRows)
private def box27686_9_gram669_run32 : Option (Grid 12) := box27686_9_gram669_run32Rows.map Grid.ofRows
private theorem box27686_9_gram669_run32_eq : (box27686_9_gram669_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967596718671)) = box27686_9_gram669_run32 := by decide +kernel

private theorem box27686_9_gram669_run : box27686_9_gram668_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696759671867195417621984096b886a561a59783857381732173a65376539143635287a184a1405184a032709830632043a752738173a073807350736072a371537170313270) = box27686_9_gram669_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696759671867195417621984096b886a561a59783857381732173a65376539143635287a184a1405184a032709830632043a752738173a073807350736072a371537170313270 box27686_9_gram669_run0_eq (box27686_9_gram669_run32_eq)

def box27686_9_gram669 : Tree 12 := .close 39 0x63b996b8b39898b696759671867195417621984096b886a561a59783857381732173a65376539143635287a184a1405184a032709830632043a752738173a073807350736072a371537170313270
private theorem box27686_9_gram669_checked : box27686_9_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram669_run (by decide +kernel)

private def box27686_9_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram668_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084a084903270632043a7a974a983978352738173a07380735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_9_gram670_run0 : Option (Grid 12) := box27686_9_gram670_run0Rows.map Grid.ofRows
private theorem box27686_9_gram670_run0_eq : (box27686_9_gram668_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084a084903270632043a7a974a983978352738173a07380735073a0726072a371537170313270)) = box27686_9_gram670_run0 := by decide +kernel

private def box27686_9_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram670_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a5))).map Grid.toRows)
private def box27686_9_gram670_run32 : Option (Grid 12) := box27686_9_gram670_run32Rows.map Grid.ofRows
private theorem box27686_9_gram670_run32_eq : (box27686_9_gram670_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a5)) = box27686_9_gram670_run32 := by decide +kernel

private theorem box27686_9_gram670_run : box27686_9_gram668_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084a084903270632043a7a974a983978352738173a07380735073a0726072a371537170313270) = box27686_9_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084a084903270632043a7a974a983978352738173a07380735073a0726072a371537170313270 box27686_9_gram670_run0_eq (box27686_9_gram670_run32_eq)

def box27686_9_gram670 : Tree 12 := .close 48 0x63b996b8b39898b69675867563759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084a084903270632043a7a974a983978352738173a07380735073a0726072a371537170313270
private theorem box27686_9_gram670_checked : box27686_9_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram670_run (by decide +kernel)

def box27686_9_gram668 : Tree 12 := .split 12 0x87a154714051983084a781738073507387a175a154a1a471 3 7 (91298003731872) box27686_9_gram669 box27686_9_gram670
private theorem box27686_9_gram668_checked : box27686_9_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram668_run box27686_9_gram668_left_eq box27686_9_gram668_right_eq box27686_9_gram669_checked box27686_9_gram670_checked

private def box27686_9_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram667_right.bind (run row27686Orientation.signs 22 0xa27332a084a7a273817387a1405132a081735073a07287a15371a2738173a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_9_gram671_run0 : Option (Grid 12) := box27686_9_gram671_run0Rows.map Grid.ofRows
private theorem box27686_9_gram671_run0_eq : (box27686_9_gram667_right.bind (run row27686Orientation.signs 22 0xa27332a084a7a273817387a1405132a081735073a07287a15371a2738173a07387a175a154a150a1a471a371)) = box27686_9_gram671_run0 := by decide +kernel

private theorem box27686_9_gram671_run : box27686_9_gram667_right.bind (run row27686Orientation.signs 22 0xa27332a084a7a273817387a1405132a081735073a07287a15371a2738173a07387a175a154a150a1a471a371) = box27686_9_gram671_run0 :=
  box27686_9_gram671_run0_eq

private def box27686_9_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram671_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram671_left : Option (Grid 12) := box27686_9_gram671_leftRows.map Grid.ofRows
private theorem box27686_9_gram671_left_eq : splitChild? row27686Orientation.signs box27686_9_gram671_run0 0 0 3 7 (91298003731872) false = box27686_9_gram671_left := by decide +kernel

private def box27686_9_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram671_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram671_right : Option (Grid 12) := box27686_9_gram671_rightRows.map Grid.ofRows
private theorem box27686_9_gram671_right_eq : splitChild? row27686Orientation.signs box27686_9_gram671_run0 0 0 3 7 (91298003731872) true = box27686_9_gram671_right := by decide +kernel

private def box27686_9_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram671_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696756375978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a072607287a184a1a371537170313270))).map Grid.toRows)
private def box27686_9_gram672_run0 : Option (Grid 12) := box27686_9_gram672_run0Rows.map Grid.ofRows
private theorem box27686_9_gram672_run0_eq : (box27686_9_gram671_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696756375978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a072607287a184a1a371537170313270)) = box27686_9_gram672_run0 := by decide +kernel

private def box27686_9_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram672_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b696756375978387a1867195417621984096b8))).map Grid.toRows)
private def box27686_9_gram672_run32 : Option (Grid 12) := box27686_9_gram672_run32Rows.map Grid.ofRows
private theorem box27686_9_gram672_run32_eq : (box27686_9_gram672_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b696756375978387a1867195417621984096b8)) = box27686_9_gram672_run32 := by decide +kernel

private theorem box27686_9_gram672_run : box27686_9_gram671_left.bind (run row27686Orientation.signs 44 0x63b8b39898b696756375978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a072607287a184a1a371537170313270) = box27686_9_gram672_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b696756375978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a072607287a184a1a371537170313270 box27686_9_gram672_run0_eq (box27686_9_gram672_run32_eq)

def box27686_9_gram672 : Tree 12 := .close 44 0x63b8b39898b696756375978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a072607287a184a1a371537170313270
private theorem box27686_9_gram672_checked : box27686_9_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram672_run (by decide +kernel)

private def box27686_9_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram671_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867195417621984061a521738073a65376539143635287a184a1405150313270632043a732a7527381736072a371537170313270))).map Grid.toRows)
private def box27686_9_gram673_run0 : Option (Grid 12) := box27686_9_gram673_run0Rows.map Grid.ofRows
private theorem box27686_9_gram673_run0_eq : (box27686_9_gram671_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867195417621984061a521738073a65376539143635287a184a1405150313270632043a732a7527381736072a371537170313270)) = box27686_9_gram673_run0 := by decide +kernel

private def box27686_9_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram673_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_9_gram673_run32 : Option (Grid 12) := box27686_9_gram673_run32Rows.map Grid.ofRows
private theorem box27686_9_gram673_run32_eq : (box27686_9_gram673_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_9_gram673_run32 := by decide +kernel

private theorem box27686_9_gram673_run : box27686_9_gram671_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b6967563759783867195417621984061a521738073a65376539143635287a184a1405150313270632043a732a7527381736072a371537170313270) = box27686_9_gram673_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b6967563759783867195417621984061a521738073a65376539143635287a184a1405150313270632043a732a7527381736072a371537170313270 box27686_9_gram673_run0_eq (box27686_9_gram673_run32_eq)

def box27686_9_gram673 : Tree 12 := .close 33 0x63b996b8b39898b6967563759783867195417621984061a521738073a65376539143635287a184a1405150313270632043a732a7527381736072a371537170313270
private theorem box27686_9_gram673_checked : box27686_9_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram671_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram673_run (by decide +kernel)

def box27686_9_gram671 : Tree 12 := .split 22 0xa27332a084a7a273817387a1405132a081735073a07287a15371a2738173a07387a175a154a150a1a471a371 3 7 (91298003731872) box27686_9_gram672 box27686_9_gram673
private theorem box27686_9_gram671_checked : box27686_9_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram667_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram671_run box27686_9_gram671_left_eq box27686_9_gram671_right_eq box27686_9_gram672_checked box27686_9_gram673_checked

def box27686_9_gram667 : Tree 12 := .split 3 0xa07254717031 1 10 (100340092529786) box27686_9_gram668 box27686_9_gram671
private theorem box27686_9_gram667_checked : box27686_9_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram667_run box27686_9_gram667_left_eq box27686_9_gram667_right_eq box27686_9_gram668_checked box27686_9_gram671_checked

def box27686_9_gram663 : Tree 12 := .split 1 0x9230 1 7 (-30143445767528) box27686_9_gram664 box27686_9_gram667
theorem box27686_9_gram663_checked : box27686_9_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram663_run box27686_9_gram663_left_eq box27686_9_gram663_right_eq box27686_9_gram664_checked box27686_9_gram667_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
