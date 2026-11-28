module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram634_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_8_gram635_run0 : Option (Grid 12) := box27686_8_gram635_run0Rows.map Grid.ofRows
private theorem box27686_8_gram635_run0_eq : (box27686_8_gram634_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_8_gram635_run0 := by decide +kernel

private theorem box27686_8_gram635_run : box27686_8_gram634_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_8_gram635_run0 :=
  box27686_8_gram635_run0_eq

private def box27686_8_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram635_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram635_left : Option (Grid 12) := box27686_8_gram635_leftRows.map Grid.ofRows
private theorem box27686_8_gram635_left_eq : splitChild? row27686Orientation.signs box27686_8_gram635_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram635_left := by decide +kernel

private def box27686_8_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram635_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram635_right : Option (Grid 12) := box27686_8_gram635_rightRows.map Grid.ofRows
private theorem box27686_8_gram635_right_eq : splitChild? row27686Orientation.signs box27686_8_gram635_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram635_right := by decide +kernel

private def box27686_8_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram635_left.bind (run row27686Orientation.signs 32 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073647287a184a1403184a08193a273427321739143607254715371437198a08490a9803270a940983084a743a7a974a0738073a07287a175a1a471a37197317031))).map Grid.toRows)
private def box27686_8_gram636_run0 : Option (Grid 12) := box27686_8_gram636_run0Rows.map Grid.ofRows
private theorem box27686_8_gram636_run0_eq : (box27686_8_gram635_left.bind (run row27686Orientation.signs 32 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073647287a184a1403184a08193a273427321739143607254715371437198a08490a9803270a940983084a743a7a974a0738073a07287a175a1a471a37197317031)) = box27686_8_gram636_run0 := by decide +kernel

private def box27686_8_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram636_run0.bind (run row27686Orientation.signs 32 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073))).map Grid.toRows)
private def box27686_8_gram636_run32 : Option (Grid 12) := box27686_8_gram636_run32Rows.map Grid.ofRows
private theorem box27686_8_gram636_run32_eq : (box27686_8_gram636_run0.bind (run row27686Orientation.signs 32 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073)) = box27686_8_gram636_run32 := by decide +kernel

private def box27686_8_gram636_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram636_run32.bind (run row27686Orientation.signs 32 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783))).map Grid.toRows)
private def box27686_8_gram636_run64 : Option (Grid 12) := box27686_8_gram636_run64Rows.map Grid.ofRows
private theorem box27686_8_gram636_run64_eq : (box27686_8_gram636_run32.bind (run row27686Orientation.signs 32 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783)) = box27686_8_gram636_run64 := by decide +kernel

private def box27686_8_gram636_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram636_run64.bind (run row27686Orientation.signs 5 0xb198b597a97481939173))).map Grid.toRows)
private def box27686_8_gram636_run96 : Option (Grid 12) := box27686_8_gram636_run96Rows.map Grid.ofRows
private theorem box27686_8_gram636_run96_eq : (box27686_8_gram636_run64.bind (run row27686Orientation.signs 5 0xb198b597a97481939173)) = box27686_8_gram636_run96 := by decide +kernel

private theorem box27686_8_gram636_run : box27686_8_gram635_left.bind (run row27686Orientation.signs 101 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073647287a184a1403184a08193a273427321739143607254715371437198a08490a9803270a940983084a743a7a974a0738073a07287a175a1a471a37197317031) = box27686_8_gram636_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073647287a184a1403184a08193a273427321739143607254715371437198a08490a9803270a940983084a743a7a974a0738073a07287a175a1a471a37197317031 box27686_8_gram636_run0_eq (run_from_eq row27686Orientation.signs 32 37 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073 box27686_8_gram636_run32_eq (run_from_eq row27686Orientation.signs 32 5 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783 box27686_8_gram636_run64_eq (box27686_8_gram636_run96_eq)))

private def box27686_8_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram636_run96 0 0 1 10 (99956054524322) false).map Grid.toRows)
private def box27686_8_gram636_left : Option (Grid 12) := box27686_8_gram636_leftRows.map Grid.ofRows
private theorem box27686_8_gram636_left_eq : splitChild? row27686Orientation.signs box27686_8_gram636_run96 0 0 1 10 (99956054524322) false = box27686_8_gram636_left := by decide +kernel

private def box27686_8_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram636_run96 0 0 1 10 (99956054524322) true).map Grid.toRows)
private def box27686_8_gram636_right : Option (Grid 12) := box27686_8_gram636_rightRows.map Grid.ofRows
private theorem box27686_8_gram636_right_eq : splitChild? row27686Orientation.signs box27686_8_gram636_run96 0 0 1 10 (99956054524322) true = box27686_8_gram636_right := by decide +kernel

private def box27686_8_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram636_left.bind (run row27686Orientation.signs 32 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b78195718571537187419541854153419731849098408640b198b597b297b785b1849174819397839183857381738073607287a185a175a184a164a154a1b781a48195718571a47195418731903192a08490a9809840))).map Grid.toRows)
private def box27686_8_gram637_run0 : Option (Grid 12) := box27686_8_gram637_run0Rows.map Grid.ofRows
private theorem box27686_8_gram637_run0_eq : (box27686_8_gram636_left.bind (run row27686Orientation.signs 32 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b78195718571537187419541854153419731849098408640b198b597b297b785b1849174819397839183857381738073607287a185a175a184a164a154a1b781a48195718571a47195418731903192a08490a9809840)) = box27686_8_gram637_run0 := by decide +kernel

private def box27686_8_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram637_run0.bind (run row27686Orientation.signs 28 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b7819571857153718741954185415341973184909840))).map Grid.toRows)
private def box27686_8_gram637_run32 : Option (Grid 12) := box27686_8_gram637_run32Rows.map Grid.ofRows
private theorem box27686_8_gram637_run32_eq : (box27686_8_gram637_run0.bind (run row27686Orientation.signs 28 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b7819571857153718741954185415341973184909840)) = box27686_8_gram637_run32 := by decide +kernel

private theorem box27686_8_gram637_run : box27686_8_gram636_left.bind (run row27686Orientation.signs 60 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b78195718571537187419541854153419731849098408640b198b597b297b785b1849174819397839183857381738073607287a185a175a184a164a154a1b781a48195718571a47195418731903192a08490a9809840) = box27686_8_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b78195718571537187419541854153419731849098408640b198b597b297b785b1849174819397839183857381738073607287a185a175a184a164a154a1b781a48195718571a47195418731903192a08490a9809840 box27686_8_gram637_run0_eq (box27686_8_gram637_run32_eq)

def box27686_8_gram637 : Tree 12 := .close 60 0xb562b281b198b597b297b19752b6b2658265917481939783918382735273817387a1b78195718571537187419541854153419731849098408640b198b597b297b785b1849174819397839183857381738073607287a185a175a184a164a154a1b781a48195718571a47195418731903192a08490a9809840
private theorem box27686_8_gram637_checked : box27686_8_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram637_run (by decide +kernel)

private def box27686_8_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram636_right.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b2655273b7819571537192a09840b198b597b297b1849174a9839783a273a073807387a175a1b781a37195418731903192a08490a9809840))).map Grid.toRows)
private def box27686_8_gram638_run0 : Option (Grid 12) := box27686_8_gram638_run0Rows.map Grid.ofRows
private theorem box27686_8_gram638_run0_eq : (box27686_8_gram636_right.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b2655273b7819571537192a09840b198b597b297b1849174a9839783a273a073807387a175a1b781a37195418731903192a08490a9809840)) = box27686_8_gram638_run0 := by decide +kernel

private def box27686_8_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram638_run0.bind (run row27686Orientation.signs 3 0x52b6b253b562))).map Grid.toRows)
private def box27686_8_gram638_run32 : Option (Grid 12) := box27686_8_gram638_run32Rows.map Grid.ofRows
private theorem box27686_8_gram638_run32_eq : (box27686_8_gram638_run0.bind (run row27686Orientation.signs 3 0x52b6b253b562)) = box27686_8_gram638_run32 := by decide +kernel

private theorem box27686_8_gram638_run : box27686_8_gram636_right.bind (run row27686Orientation.signs 35 0x52b6b253b562b398b597b29752b6b2655273b7819571537192a09840b198b597b297b1849174a9839783a273a073807387a175a1b781a37195418731903192a08490a9809840) = box27686_8_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b253b562b398b597b29752b6b2655273b7819571537192a09840b198b597b297b1849174a9839783a273a073807387a175a1b781a37195418731903192a08490a9809840 box27686_8_gram638_run0_eq (box27686_8_gram638_run32_eq)

def box27686_8_gram638 : Tree 12 := .close 35 0x52b6b253b562b398b597b29752b6b2655273b7819571537192a09840b198b597b297b1849174a9839783a273a073807387a175a1b781a37195418731903192a08490a9809840
private theorem box27686_8_gram638_checked : box27686_8_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram638_run (by decide +kernel)

def box27686_8_gram636 : Tree 12 := .split 101 0xb198b597a974819391737653b7819571847195419731903191749783807387a18731849098406320b198b1978193b18391736072b781847197319031b7909840b398b098b18491749783b183807387a1873184909840b398819391737653847191749783b083807387a184a198406320b39881939174978387a184a18490984081939173917497838073647287a184a1403184a08193a273427321739143607254715371437198a08490a9803270a940983084a743a7a974a0738073a07287a175a1a471a37197317031 1 10 (99956054524322) box27686_8_gram637 box27686_8_gram638
private theorem box27686_8_gram636_checked : box27686_8_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram636_run box27686_8_gram636_left_eq box27686_8_gram636_right_eq box27686_8_gram637_checked box27686_8_gram638_checked

private def box27686_8_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram635_right.bind (run row27686Orientation.signs 3 0xa07254717031))).map Grid.toRows)
private def box27686_8_gram639_run0 : Option (Grid 12) := box27686_8_gram639_run0Rows.map Grid.ofRows
private theorem box27686_8_gram639_run0_eq : (box27686_8_gram635_right.bind (run row27686Orientation.signs 3 0xa07254717031)) = box27686_8_gram639_run0 := by decide +kernel

private theorem box27686_8_gram639_run : box27686_8_gram635_right.bind (run row27686Orientation.signs 3 0xa07254717031) = box27686_8_gram639_run0 :=
  box27686_8_gram639_run0_eq

private def box27686_8_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram639_run0 0 0 1 10 (99956054524322) false).map Grid.toRows)
private def box27686_8_gram639_left : Option (Grid 12) := box27686_8_gram639_leftRows.map Grid.ofRows
private theorem box27686_8_gram639_left_eq : splitChild? row27686Orientation.signs box27686_8_gram639_run0 0 0 1 10 (99956054524322) false = box27686_8_gram639_left := by decide +kernel

private def box27686_8_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram639_run0 0 0 1 10 (99956054524322) true).map Grid.toRows)
private def box27686_8_gram639_right : Option (Grid 12) := box27686_8_gram639_rightRows.map Grid.ofRows
private theorem box27686_8_gram639_right_eq : splitChild? row27686Orientation.signs box27686_8_gram639_run0 0 0 1 10 (99956054524322) true = box27686_8_gram639_right := by decide +kernel

private def box27686_8_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram639_left.bind (run row27686Orientation.signs 15 0x984084a184a787a140518173807387a154718173507387a175a154a1a471))).map Grid.toRows)
private def box27686_8_gram640_run0 : Option (Grid 12) := box27686_8_gram640_run0Rows.map Grid.ofRows
private theorem box27686_8_gram640_run0_eq : (box27686_8_gram639_left.bind (run row27686Orientation.signs 15 0x984084a184a787a140518173807387a154718173507387a175a154a1a471)) = box27686_8_gram640_run0 := by decide +kernel

private theorem box27686_8_gram640_run : box27686_8_gram639_left.bind (run row27686Orientation.signs 15 0x984084a184a787a140518173807387a154718173507387a175a154a1a471) = box27686_8_gram640_run0 :=
  box27686_8_gram640_run0_eq

private def box27686_8_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram640_run0 0 0 3 7 (90982787705241) false).map Grid.toRows)
private def box27686_8_gram640_left : Option (Grid 12) := box27686_8_gram640_leftRows.map Grid.ofRows
private theorem box27686_8_gram640_left_eq : splitChild? row27686Orientation.signs box27686_8_gram640_run0 0 0 3 7 (90982787705241) false = box27686_8_gram640_left := by decide +kernel

private def box27686_8_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram640_run0 0 0 3 7 (90982787705241) true).map Grid.toRows)
private def box27686_8_gram640_right : Option (Grid 12) := box27686_8_gram640_rightRows.map Grid.ofRows
private theorem box27686_8_gram640_right_eq : splitChild? row27686Orientation.signs box27686_8_gram640_run0 0 0 3 7 (90982787705241) true = box27686_8_gram640_right := by decide +kernel

private def box27686_8_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram640_left.bind (run row27686Orientation.signs 32 0xa39898b696758675a9749783857387a1967195417621984096b886a561a5a68598a385739173817321738073a65386537653635287a184a14051849032706320a974a983978385735273817350736072a371537170313270))).map Grid.toRows)
private def box27686_8_gram641_run0 : Option (Grid 12) := box27686_8_gram641_run0Rows.map Grid.ofRows
private theorem box27686_8_gram641_run0_eq : (box27686_8_gram640_left.bind (run row27686Orientation.signs 32 0xa39898b696758675a9749783857387a1967195417621984096b886a561a5a68598a385739173817321738073a65386537653635287a184a14051849032706320a974a983978385735273817350736072a371537170313270)) = box27686_8_gram641_run0 := by decide +kernel

private def box27686_8_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram641_run0.bind (run row27686Orientation.signs 12 0xa39898b696758675a9749783857387a19671954176219840))).map Grid.toRows)
private def box27686_8_gram641_run32 : Option (Grid 12) := box27686_8_gram641_run32Rows.map Grid.ofRows
private theorem box27686_8_gram641_run32_eq : (box27686_8_gram641_run0.bind (run row27686Orientation.signs 12 0xa39898b696758675a9749783857387a19671954176219840)) = box27686_8_gram641_run32 := by decide +kernel

private theorem box27686_8_gram641_run : box27686_8_gram640_left.bind (run row27686Orientation.signs 44 0xa39898b696758675a9749783857387a1967195417621984096b886a561a5a68598a385739173817321738073a65386537653635287a184a14051849032706320a974a983978385735273817350736072a371537170313270) = box27686_8_gram641_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa39898b696758675a9749783857387a1967195417621984096b886a561a5a68598a385739173817321738073a65386537653635287a184a14051849032706320a974a983978385735273817350736072a371537170313270 box27686_8_gram641_run0_eq (box27686_8_gram641_run32_eq)

def box27686_8_gram641 : Tree 12 := .close 44 0xa39898b696758675a9749783857387a1967195417621984096b886a561a5a68598a385739173817321738073a65386537653635287a184a14051849032706320a974a983978385735273817350736072a371537170313270
private theorem box27686_8_gram641_checked : box27686_8_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram641_run (by decide +kernel)

private def box27686_8_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram640_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967586756375967195417621984096b886a561a521738073a653765391436352327063209783857352736072a3715371437170313270))).map Grid.toRows)
private def box27686_8_gram642_run0 : Option (Grid 12) := box27686_8_gram642_run0Rows.map Grid.ofRows
private theorem box27686_8_gram642_run0_eq : (box27686_8_gram640_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967586756375967195417621984096b886a561a521738073a653765391436352327063209783857352736072a3715371437170313270)) = box27686_8_gram642_run0 := by decide +kernel

private theorem box27686_8_gram642_run : box27686_8_gram640_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967586756375967195417621984096b886a561a521738073a653765391436352327063209783857352736072a3715371437170313270) = box27686_8_gram642_run0 :=
  box27686_8_gram642_run0_eq

def box27686_8_gram642 : Tree 12 := .close 31 0x63b996b8b39898b6967586756375967195417621984096b886a561a521738073a653765391436352327063209783857352736072a3715371437170313270
private theorem box27686_8_gram642_checked : box27686_8_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram642_run (by decide +kernel)

def box27686_8_gram640 : Tree 12 := .split 15 0x984084a184a787a140518173807387a154718173507387a175a154a1a471 3 7 (90982787705241) box27686_8_gram641 box27686_8_gram642
private theorem box27686_8_gram640_checked : box27686_8_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram639_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram640_run box27686_8_gram640_left_eq box27686_8_gram640_right_eq box27686_8_gram641_checked box27686_8_gram642_checked

private def box27686_8_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram639_right.bind (run row27686Orientation.signs 24 0xa27387a184a132a0a273817387a1405132a084a781735073a07287a15371a2738173a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_8_gram643_run0 : Option (Grid 12) := box27686_8_gram643_run0Rows.map Grid.ofRows
private theorem box27686_8_gram643_run0_eq : (box27686_8_gram639_right.bind (run row27686Orientation.signs 24 0xa27387a184a132a0a273817387a1405132a084a781735073a07287a15371a2738173a07387a175a154a150a1a471a371)) = box27686_8_gram643_run0 := by decide +kernel

private theorem box27686_8_gram643_run : box27686_8_gram639_right.bind (run row27686Orientation.signs 24 0xa27387a184a132a0a273817387a1405132a084a781735073a07287a15371a2738173a07387a175a154a150a1a471a371) = box27686_8_gram643_run0 :=
  box27686_8_gram643_run0_eq

private def box27686_8_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram643_run0 0 0 3 7 (90982787705241) false).map Grid.toRows)
private def box27686_8_gram643_left : Option (Grid 12) := box27686_8_gram643_leftRows.map Grid.ofRows
private theorem box27686_8_gram643_left_eq : splitChild? row27686Orientation.signs box27686_8_gram643_run0 0 0 3 7 (90982787705241) false = box27686_8_gram643_left := by decide +kernel

private def box27686_8_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram643_run0 0 0 3 7 (90982787705241) true).map Grid.toRows)
private def box27686_8_gram643_right : Option (Grid 12) := box27686_8_gram643_rightRows.map Grid.ofRows
private theorem box27686_8_gram643_right_eq : splitChild? row27686Orientation.signs box27686_8_gram643_run0 0 0 3 7 (90982787705241) true = box27686_8_gram643_right := by decide +kernel

private def box27686_8_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram643_left.bind (run row27686Orientation.signs 32 0x90a8a09898b69675a974978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_8_gram644_run0 : Option (Grid 12) := box27686_8_gram644_run0Rows.map Grid.ofRows
private theorem box27686_8_gram644_run0_eq : (box27686_8_gram643_left.bind (run row27686Orientation.signs 32 0x90a8a09898b69675a974978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a0726072a371537170313270)) = box27686_8_gram644_run0 := by decide +kernel

private def box27686_8_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram644_run0.bind (run row27686Orientation.signs 10 0x90a8a09898b69675a974978387a1867195417621))).map Grid.toRows)
private def box27686_8_gram644_run32 : Option (Grid 12) := box27686_8_gram644_run32Rows.map Grid.ofRows
private theorem box27686_8_gram644_run32_eq : (box27686_8_gram644_run0.bind (run row27686Orientation.signs 10 0x90a8a09898b69675a974978387a1867195417621)) = box27686_8_gram644_run32 := by decide +kernel

private theorem box27686_8_gram644_run : box27686_8_gram643_left.bind (run row27686Orientation.signs 42 0x90a8a09898b69675a974978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a0726072a371537170313270) = box27686_8_gram644_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x90a8a09898b69675a974978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a0726072a371537170313270 box27686_8_gram644_run0_eq (box27686_8_gram644_run32_eq)

def box27686_8_gram644 : Tree 12 := .close 42 0x90a8a09898b69675a974978387a1867195417621984096b886a561a58573817321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a07380735073a0726072a371537170313270
private theorem box27686_8_gram644_checked : box27686_8_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram644_run (by decide +kernel)

private def box27686_8_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram643_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759783867195417621984096b821a786a561a58573a27321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_8_gram645_run0 : Option (Grid 12) := box27686_8_gram645_run0Rows.map Grid.ofRows
private theorem box27686_8_gram645_run0_eq : (box27686_8_gram643_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759783867195417621984096b821a786a561a58573a27321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a0738073a0726072a371537170313270)) = box27686_8_gram645_run0 := by decide +kernel

private def box27686_8_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram645_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b6967563759783867195417621))).map Grid.toRows)
private def box27686_8_gram645_run32 : Option (Grid 12) := box27686_8_gram645_run32Rows.map Grid.ofRows
private theorem box27686_8_gram645_run32_eq : (box27686_8_gram645_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b6967563759783867195417621)) = box27686_8_gram645_run32 := by decide +kernel

private theorem box27686_8_gram645_run : box27686_8_gram643_right.bind (run row27686Orientation.signs 41 0x63b8b39898b6967563759783867195417621984096b821a786a561a58573a27321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a0738073a0726072a371537170313270) = box27686_8_gram645_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b8b39898b6967563759783867195417621984096b821a786a561a58573a27321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a0738073a0726072a371537170313270 box27686_8_gram645_run0_eq (box27686_8_gram645_run32_eq)

def box27686_8_gram645 : Tree 12 := .close 41 0x63b8b39898b6967563759783867195417621984096b821a786a561a58573a27321738073a65376539143635287a184a14051503132a09840632043a7a27352738173a0738073a0726072a371537170313270
private theorem box27686_8_gram645_checked : box27686_8_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram645_run (by decide +kernel)

def box27686_8_gram643 : Tree 12 := .split 24 0xa27387a184a132a0a273817387a1405132a084a781735073a07287a15371a2738173a07387a175a154a150a1a471a371 3 7 (90982787705241) box27686_8_gram644 box27686_8_gram645
private theorem box27686_8_gram643_checked : box27686_8_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram643_run box27686_8_gram643_left_eq box27686_8_gram643_right_eq box27686_8_gram644_checked box27686_8_gram645_checked

def box27686_8_gram639 : Tree 12 := .split 3 0xa07254717031 1 10 (99956054524322) box27686_8_gram640 box27686_8_gram643
private theorem box27686_8_gram639_checked : box27686_8_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram639_run box27686_8_gram639_left_eq box27686_8_gram639_right_eq box27686_8_gram640_checked box27686_8_gram643_checked

def box27686_8_gram635 : Tree 12 := .split 1 0x9230 1 7 (-29626527727398) box27686_8_gram636 box27686_8_gram639
theorem box27686_8_gram635_checked : box27686_8_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram635_run box27686_8_gram635_left_eq box27686_8_gram635_right_eq box27686_8_gram636_checked box27686_8_gram639_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
