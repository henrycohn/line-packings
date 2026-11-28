module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram87_left.bind (run row30300Orientation.signs 4 0x9651219491546154))).map Grid.toRows)
private def box30300_15_gram88_run0 : Option (Grid 12) := box30300_15_gram88_run0Rows.map Grid.ofRows
private theorem box30300_15_gram88_run0_eq : (box30300_15_gram87_left.bind (run row30300Orientation.signs 4 0x9651219491546154)) = box30300_15_gram88_run0 := by decide +kernel

private theorem box30300_15_gram88_run : box30300_15_gram87_left.bind (run row30300Orientation.signs 4 0x9651219491546154) = box30300_15_gram88_run0 :=
  box30300_15_gram88_run0_eq

private def box30300_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram88_run0 0 0 5 6 (78177058505241) false).map Grid.toRows)
private def box30300_15_gram88_left : Option (Grid 12) := box30300_15_gram88_leftRows.map Grid.ofRows
private theorem box30300_15_gram88_left_eq : splitChild? row30300Orientation.signs box30300_15_gram88_run0 0 0 5 6 (78177058505241) false = box30300_15_gram88_left := by decide +kernel

private def box30300_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram88_run0 0 0 5 6 (78177058505241) true).map Grid.toRows)
private def box30300_15_gram88_right : Option (Grid 12) := box30300_15_gram88_rightRows.map Grid.ofRows
private theorem box30300_15_gram88_right_eq : splitChild? row30300Orientation.signs box30300_15_gram88_run0 0 0 5 6 (78177058505241) true = box30300_15_gram88_right := by decide +kernel

private def box30300_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram88_left.bind (run row30300Orientation.signs 32 0x74b9973272a474b9973272a47163934274329361321043653165a942536153a85398a2659254a3619361312093b8b49676a5a68574654265b16521656194986485649654))).map Grid.toRows)
private def box30300_15_gram89_run0 : Option (Grid 12) := box30300_15_gram89_run0Rows.map Grid.ofRows
private theorem box30300_15_gram89_run0_eq : (box30300_15_gram88_left.bind (run row30300Orientation.signs 32 0x74b9973272a474b9973272a47163934274329361321043653165a942536153a85398a2659254a3619361312093b8b49676a5a68574654265b16521656194986485649654)) = box30300_15_gram89_run0 := by decide +kernel

private def box30300_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram89_run0.bind (run row30300Orientation.signs 2 0x74b99732))).map Grid.toRows)
private def box30300_15_gram89_run32 : Option (Grid 12) := box30300_15_gram89_run32Rows.map Grid.ofRows
private theorem box30300_15_gram89_run32_eq : (box30300_15_gram89_run0.bind (run row30300Orientation.signs 2 0x74b99732)) = box30300_15_gram89_run32 := by decide +kernel

private theorem box30300_15_gram89_run : box30300_15_gram88_left.bind (run row30300Orientation.signs 34 0x74b9973272a474b9973272a47163934274329361321043653165a942536153a85398a2659254a3619361312093b8b49676a5a68574654265b16521656194986485649654) = box30300_15_gram89_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x74b9973272a474b9973272a47163934274329361321043653165a942536153a85398a2659254a3619361312093b8b49676a5a68574654265b16521656194986485649654 box30300_15_gram89_run0_eq (box30300_15_gram89_run32_eq)

private def box30300_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram89_run32 0 0 4 5 (96766540057457) false).map Grid.toRows)
private def box30300_15_gram89_left : Option (Grid 12) := box30300_15_gram89_leftRows.map Grid.ofRows
private theorem box30300_15_gram89_left_eq : splitChild? row30300Orientation.signs box30300_15_gram89_run32 0 0 4 5 (96766540057457) false = box30300_15_gram89_left := by decide +kernel

private def box30300_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram89_run32 0 0 4 5 (96766540057457) true).map Grid.toRows)
private def box30300_15_gram89_right : Option (Grid 12) := box30300_15_gram89_rightRows.map Grid.ofRows
private theorem box30300_15_gram89_right_eq : splitChild? row30300Orientation.signs box30300_15_gram89_run32 0 0 4 5 (96766540057457) true = box30300_15_gram89_right := by decide +kernel

private def box30300_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram89_left.bind (run row30300Orientation.signs 32 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b863a893b7b3a7a26572a4b194925481549732ba61b361a36193613120321074b931a6b896b496b196a195a985a685938581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_15_gram90_run0 : Option (Grid 12) := box30300_15_gram90_run0Rows.map Grid.ofRows
private theorem box30300_15_gram90_run0_eq : (box30300_15_gram89_left.bind (run row30300Orientation.signs 32 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b863a893b7b3a7a26572a4b194925481549732ba61b361a36193613120321074b931a6b896b496b196a195a985a685938581652165619498648564a95496549154)) = box30300_15_gram90_run0 := by decide +kernel

private def box30300_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram90_run0.bind (run row30300Orientation.signs 26 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b8))).map Grid.toRows)
private def box30300_15_gram90_run32 : Option (Grid 12) := box30300_15_gram90_run32Rows.map Grid.ofRows
private theorem box30300_15_gram90_run32_eq : (box30300_15_gram90_run0.bind (run row30300Orientation.signs 26 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b8)) = box30300_15_gram90_run32 := by decide +kernel

private theorem box30300_15_gram90_run : box30300_15_gram89_left.bind (run row30300Orientation.signs 58 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b863a893b7b3a7a26572a4b194925481549732ba61b361a36193613120321074b931a6b896b496b196a195a985a685938581652165619498648564a95496549154) = box30300_15_gram90_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b863a893b7b3a7a26572a4b194925481549732ba61b361a36193613120321074b931a6b896b496b196a195a985a685938581652165619498648564a95496549154 box30300_15_gram90_run0_eq (box30300_15_gram90_run32_eq)

def box30300_15_gram90 : Tree 12 := .close 58 0xa2535362321031b853a86398a3b7b3a7a3955362ba61b36193b831b853a86398a3b793b7b3a7b1639732b361a3619361321031b863a893b7b3a7a26572a4b194925481549732ba61b361a36193613120321074b931a6b896b496b196a195a985a685938581652165619498648564a95496549154
private theorem box30300_15_gram90_checked : box30300_15_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram90_run (by decide +kernel)

private def box30300_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram89_right.bind (run row30300Orientation.signs 32 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b19492548154716370636052973276a1ba61a3619361536150213120321074b953a8b598b896b496a195a985a685b4657465426581653165216572a4619498648564a954a6549654a25492549154))).map Grid.toRows)
private def box30300_15_gram91_run0 : Option (Grid 12) := box30300_15_gram91_run0Rows.map Grid.ofRows
private theorem box30300_15_gram91_run0_eq : (box30300_15_gram89_right.bind (run row30300Orientation.signs 32 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b19492548154716370636052973276a1ba61a3619361536150213120321074b953a8b598b896b496a195a985a685b4657465426581653165216572a4619498648564a954a6549654a25492549154)) = box30300_15_gram91_run0 := by decide +kernel

private def box30300_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram91_run0.bind (run row30300Orientation.signs 32 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b194925481547163706360529732))).map Grid.toRows)
private def box30300_15_gram91_run32 : Option (Grid 12) := box30300_15_gram91_run32Rows.map Grid.ofRows
private theorem box30300_15_gram91_run32_eq : (box30300_15_gram91_run0.bind (run row30300Orientation.signs 32 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b194925481547163706360529732)) = box30300_15_gram91_run32 := by decide +kernel

private def box30300_15_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram91_run32.bind (run row30300Orientation.signs 32 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163))).map Grid.toRows)
private def box30300_15_gram91_run64 : Option (Grid 12) := box30300_15_gram91_run64Rows.map Grid.ofRows
private theorem box30300_15_gram91_run64_eq : (box30300_15_gram91_run32.bind (run row30300Orientation.signs 32 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163)) = box30300_15_gram91_run64 := by decide +kernel

private def box30300_15_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram91_run64.bind (run row30300Orientation.signs 10 0xa795a9859785a97575a485937563875393829372))).map Grid.toRows)
private def box30300_15_gram91_run96 : Option (Grid 12) := box30300_15_gram91_run96Rows.map Grid.ofRows
private theorem box30300_15_gram91_run96_eq : (box30300_15_gram91_run64.bind (run row30300Orientation.signs 10 0xa795a9859785a97575a485937563875393829372)) = box30300_15_gram91_run96 := by decide +kernel

private theorem box30300_15_gram91_run : box30300_15_gram89_right.bind (run row30300Orientation.signs 106 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b19492548154716370636052973276a1ba61a3619361536150213120321074b953a8b598b896b496a195a985a685b4657465426581653165216572a4619498648564a954a6549654a25492549154) = box30300_15_gram91_run96 :=
  run_from_eq row30300Orientation.signs 32 74 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b19492548154716370636052973276a1ba61a3619361536150213120321074b953a8b598b896b496a195a985a685b4657465426581653165216572a4619498648564a954a6549654a25492549154 box30300_15_gram91_run0_eq (run_from_eq row30300Orientation.signs 32 42 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b194925481547163706360529732 box30300_15_gram91_run32_eq (run_from_eq row30300Orientation.signs 32 10 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163 box30300_15_gram91_run64_eq (box30300_15_gram91_run96_eq)))

def box30300_15_gram91 : Tree 12 := .close 106 0xa795a9859785a97575a485937563875393829372536276b1321085bab5a863a8539893b77196a486b3763176a365826575a472a4726371635362a6b176b174a1ba71b361321085ba74b963a87196a48631767163a6b176b1ba7197617196716376b163a8719671837163973276b1a36193617130321087b963a893b7b3a7b385a265316572a4b19492548154716370636052973276a1ba61a3619361536150213120321074b953a8b598b896b496a195a985a685b4657465426581653165216572a4619498648564a954a6549654a25492549154
private theorem box30300_15_gram91_checked : box30300_15_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram91_run (by decide +kernel)

def box30300_15_gram89 : Tree 12 := .split 34 0x74b9973272a474b9973272a47163934274329361321043653165a942536153a85398a2659254a3619361312093b8b49676a5a68574654265b16521656194986485649654 4 5 (96766540057457) box30300_15_gram90 box30300_15_gram91
private theorem box30300_15_gram89_checked : box30300_15_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram89_run box30300_15_gram89_left_eq box30300_15_gram89_right_eq box30300_15_gram90_checked box30300_15_gram91_checked

private def box30300_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram88_right.bind (run row30300Orientation.signs 6 0x9361312093b8216598649654))).map Grid.toRows)
private def box30300_15_gram92_run0 : Option (Grid 12) := box30300_15_gram92_run0Rows.map Grid.ofRows
private theorem box30300_15_gram92_run0_eq : (box30300_15_gram88_right.bind (run row30300Orientation.signs 6 0x9361312093b8216598649654)) = box30300_15_gram92_run0 := by decide +kernel

private theorem box30300_15_gram92_run : box30300_15_gram88_right.bind (run row30300Orientation.signs 6 0x9361312093b8216598649654) = box30300_15_gram92_run0 :=
  box30300_15_gram92_run0_eq

private def box30300_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram92_run0 0 0 4 5 (96766540057457) false).map Grid.toRows)
private def box30300_15_gram92_left : Option (Grid 12) := box30300_15_gram92_leftRows.map Grid.ofRows
private theorem box30300_15_gram92_left_eq : splitChild? row30300Orientation.signs box30300_15_gram92_run0 0 0 4 5 (96766540057457) false = box30300_15_gram92_left := by decide +kernel

private def box30300_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram92_run0 0 0 4 5 (96766540057457) true).map Grid.toRows)
private def box30300_15_gram92_right : Option (Grid 12) := box30300_15_gram92_rightRows.map Grid.ofRows
private theorem box30300_15_gram92_right_eq : splitChild? row30300Orientation.signs box30300_15_gram92_run0 0 0 4 5 (96766540057457) true = box30300_15_gram92_right := by decide +kernel

private def box30300_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram92_left.bind (run row30300Orientation.signs 32 0xa36174b997323210938553a872b6b29697b5a195a985316572a4a9549254a961a361936153613120b5985398b298b49674a5a685746582654265216598648564965491546154))).map Grid.toRows)
private def box30300_15_gram93_run0 : Option (Grid 12) := box30300_15_gram93_run0Rows.map Grid.ofRows
private theorem box30300_15_gram93_run0_eq : (box30300_15_gram92_left.bind (run row30300Orientation.signs 32 0xa36174b997323210938553a872b6b29697b5a195a985316572a4a9549254a961a361936153613120b5985398b298b49674a5a685746582654265216598648564965491546154)) = box30300_15_gram93_run0 := by decide +kernel

private def box30300_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram93_run0.bind (run row30300Orientation.signs 3 0xa36174b99732))).map Grid.toRows)
private def box30300_15_gram93_run32 : Option (Grid 12) := box30300_15_gram93_run32Rows.map Grid.ofRows
private theorem box30300_15_gram93_run32_eq : (box30300_15_gram93_run0.bind (run row30300Orientation.signs 3 0xa36174b99732)) = box30300_15_gram93_run32 := by decide +kernel

private theorem box30300_15_gram93_run : box30300_15_gram92_left.bind (run row30300Orientation.signs 35 0xa36174b997323210938553a872b6b29697b5a195a985316572a4a9549254a961a361936153613120b5985398b298b49674a5a685746582654265216598648564965491546154) = box30300_15_gram93_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0xa36174b997323210938553a872b6b29697b5a195a985316572a4a9549254a961a361936153613120b5985398b298b49674a5a685746582654265216598648564965491546154 box30300_15_gram93_run0_eq (box30300_15_gram93_run32_eq)

private def box30300_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram93_run32 0 0 5 6 (83007127160405) false).map Grid.toRows)
private def box30300_15_gram93_left : Option (Grid 12) := box30300_15_gram93_leftRows.map Grid.ofRows
private theorem box30300_15_gram93_left_eq : splitChild? row30300Orientation.signs box30300_15_gram93_run32 0 0 5 6 (83007127160405) false = box30300_15_gram93_left := by decide +kernel

private def box30300_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram93_run32 0 0 5 6 (83007127160405) true).map Grid.toRows)
private def box30300_15_gram93_right : Option (Grid 12) := box30300_15_gram93_rightRows.map Grid.ofRows
private theorem box30300_15_gram93_right_eq : splitChild? row30300Orientation.signs box30300_15_gram93_run32 0 0 5 6 (83007127160405) true = box30300_15_gram93_right := by decide +kernel

private def box30300_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram93_left.bind (run row30300Orientation.signs 19 0x32a8a3b7b385a2655382ba613210b896b196a195a985a6858265b16531652165856496546154))).map Grid.toRows)
private def box30300_15_gram94_run0 : Option (Grid 12) := box30300_15_gram94_run0Rows.map Grid.ofRows
private theorem box30300_15_gram94_run0_eq : (box30300_15_gram93_left.bind (run row30300Orientation.signs 19 0x32a8a3b7b385a2655382ba613210b896b196a195a985a6858265b16531652165856496546154)) = box30300_15_gram94_run0 := by decide +kernel

private theorem box30300_15_gram94_run : box30300_15_gram93_left.bind (run row30300Orientation.signs 19 0x32a8a3b7b385a2655382ba613210b896b196a195a985a6858265b16531652165856496546154) = box30300_15_gram94_run0 :=
  box30300_15_gram94_run0_eq

def box30300_15_gram94 : Tree 12 := .close 19 0x32a8a3b7b385a2655382ba613210b896b196a195a985a6858265b16531652165856496546154
private theorem box30300_15_gram94_checked : box30300_15_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram94_run (by decide +kernel)

private def box30300_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram93_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3659254815453629732ba6193613120321063a853a8b598b896b196a195a985a685938582654265b16581653165216572a498648564a65496546154))).map Grid.toRows)
private def box30300_15_gram95_run0 : Option (Grid 12) := box30300_15_gram95_run0Rows.map Grid.ofRows
private theorem box30300_15_gram95_run0_eq : (box30300_15_gram93_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3659254815453629732ba6193613120321063a853a8b598b896b196a195a985a685938582654265b16581653165216572a498648564a65496546154)) = box30300_15_gram95_run0 := by decide +kernel

private def box30300_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram95_run0.bind (run row30300Orientation.signs 4 0x32103298319893b7))).map Grid.toRows)
private def box30300_15_gram95_run32 : Option (Grid 12) := box30300_15_gram95_run32Rows.map Grid.ofRows
private theorem box30300_15_gram95_run32_eq : (box30300_15_gram95_run0.bind (run row30300Orientation.signs 4 0x32103298319893b7)) = box30300_15_gram95_run32 := by decide +kernel

private theorem box30300_15_gram95_run : box30300_15_gram93_right.bind (run row30300Orientation.signs 36 0x32103298319893b7b3a7b385a3659254815453629732ba6193613120321063a853a8b598b896b196a195a985a685938582654265b16581653165216572a498648564a65496546154) = box30300_15_gram95_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x32103298319893b7b3a7b385a3659254815453629732ba6193613120321063a853a8b598b896b196a195a985a685938582654265b16581653165216572a498648564a65496546154 box30300_15_gram95_run0_eq (box30300_15_gram95_run32_eq)

def box30300_15_gram95 : Tree 12 := .close 36 0x32103298319893b7b3a7b385a3659254815453629732ba6193613120321063a853a8b598b896b196a195a985a685938582654265b16581653165216572a498648564a65496546154
private theorem box30300_15_gram95_checked : box30300_15_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram95_run (by decide +kernel)

def box30300_15_gram93 : Tree 12 := .split 35 0xa36174b997323210938553a872b6b29697b5a195a985316572a4a9549254a961a361936153613120b5985398b298b49674a5a685746582654265216598648564965491546154 5 6 (83007127160405) box30300_15_gram94 box30300_15_gram95
private theorem box30300_15_gram93_checked : box30300_15_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram93_run box30300_15_gram93_left_eq box30300_15_gram93_right_eq box30300_15_gram94_checked box30300_15_gram95_checked

private def box30300_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram92_right.bind (run row30300Orientation.signs 32 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6a1957465b265316575a4b194a954a25492549342ba61312053a8b5985398b298b496b196a986a376a685b4657465826542652165619498648564a65496549154))).map Grid.toRows)
private def box30300_15_gram96_run0 : Option (Grid 12) := box30300_15_gram96_run0Rows.map Grid.ofRows
private theorem box30300_15_gram96_run0_eq : (box30300_15_gram92_right.bind (run row30300Orientation.signs 32 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6a1957465b265316575a4b194a954a25492549342ba61312053a8b5985398b298b496b196a986a376a685b4657465826542652165619498648564a65496549154)) = box30300_15_gram96_run0 := by decide +kernel

private def box30300_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram96_run0.bind (run row30300Orientation.signs 32 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6))).map Grid.toRows)
private def box30300_15_gram96_run32 : Option (Grid 12) := box30300_15_gram96_run32Rows.map Grid.ofRows
private theorem box30300_15_gram96_run32_eq : (box30300_15_gram96_run0.bind (run row30300Orientation.signs 32 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6)) = box30300_15_gram96_run32 := by decide +kernel

private def box30300_15_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram96_run32.bind (run row30300Orientation.signs 5 0x74b993b7746575a472a4))).map Grid.toRows)
private def box30300_15_gram96_run64 : Option (Grid 12) := box30300_15_gram96_run64Rows.map Grid.ofRows
private theorem box30300_15_gram96_run64_eq : (box30300_15_gram96_run32.bind (run row30300Orientation.signs 5 0x74b993b7746575a472a4)) = box30300_15_gram96_run64 := by decide +kernel

private theorem box30300_15_gram96_run : box30300_15_gram92_right.bind (run row30300Orientation.signs 69 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6a1957465b265316575a4b194a954a25492549342ba61312053a8b5985398b298b496b196a986a376a685b4657465826542652165619498648564a65496549154) = box30300_15_gram96_run64 :=
  run_from_eq row30300Orientation.signs 32 37 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6a1957465b265316575a4b194a954a25492549342ba61312053a8b5985398b298b496b196a986a376a685b4657465826542652165619498648564a65496549154 box30300_15_gram96_run0_eq (run_from_eq row30300Orientation.signs 32 5 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6 box30300_15_gram96_run32_eq (box30300_15_gram96_run64_eq))

private def box30300_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram96_run64 0 0 5 6 (83007127160405) false).map Grid.toRows)
private def box30300_15_gram96_left : Option (Grid 12) := box30300_15_gram96_leftRows.map Grid.ofRows
private theorem box30300_15_gram96_left_eq : splitChild? row30300Orientation.signs box30300_15_gram96_run64 0 0 5 6 (83007127160405) false = box30300_15_gram96_left := by decide +kernel

private def box30300_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram96_run64 0 0 5 6 (83007127160405) true).map Grid.toRows)
private def box30300_15_gram96_right : Option (Grid 12) := box30300_15_gram96_rightRows.map Grid.ofRows
private theorem box30300_15_gram96_right_eq : splitChild? row30300Orientation.signs box30300_15_gram96_run64 0 0 5 6 (83007127160405) true = box30300_15_gram96_right := by decide +kernel

private def box30300_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram96_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b19481547183973276a1a361936153613120321075ba87b953a8b59893b731a6b896b496a48671a5a195a985a685b3857465b36582658165216572a4986485649654615497325361))).map Grid.toRows)
private def box30300_15_gram97_run0 : Option (Grid 12) := box30300_15_gram97_run0Rows.map Grid.ofRows
private theorem box30300_15_gram97_run0_eq : (box30300_15_gram96_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b19481547183973276a1a361936153613120321075ba87b953a8b59893b731a6b896b496a48671a5a195a985a685b3857465b36582658165216572a4986485649654615497325361)) = box30300_15_gram97_run0 := by decide +kernel

private def box30300_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram97_run0.bind (run row30300Orientation.signs 22 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b194815471839732))).map Grid.toRows)
private def box30300_15_gram97_run32 : Option (Grid 12) := box30300_15_gram97_run32Rows.map Grid.ofRows
private theorem box30300_15_gram97_run32_eq : (box30300_15_gram97_run0.bind (run row30300Orientation.signs 22 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b194815471839732)) = box30300_15_gram97_run32 := by decide +kernel

private theorem box30300_15_gram97_run : box30300_15_gram96_left.bind (run row30300Orientation.signs 54 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b19481547183973276a1a361936153613120321075ba87b953a8b59893b731a6b896b496a48671a5a195a985a685b3857465b36582658165216572a4986485649654615497325361) = box30300_15_gram97_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b19481547183973276a1a361936153613120321075ba87b953a8b59893b731a6b896b496a48671a5a195a985a685b3857465b36582658165216572a4986485649654615497325361 box30300_15_gram97_run0_eq (box30300_15_gram97_run32_eq)

def box30300_15_gram97 : Tree 12 := .close 54 0x32103298319893b7b376b3856385536276b1321063a8319893b7b3a771967195b38575a4b19481547183973276a1a361936153613120321075ba87b953a8b59893b731a6b896b496a48671a5a195a985a685b3857465b36582658165216572a4986485649654615497325361
private theorem box30300_15_gram97_checked : box30300_15_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram97_run (by decide +kernel)

private def box30300_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram96_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a1957195a985b385b36592548154973276a1a361936153613120321075ba63a853a8b59893b78196a986a685b385b365826542653165216598648564a65496546154))).map Grid.toRows)
private def box30300_15_gram98_run0 : Option (Grid 12) := box30300_15_gram98_run0Rows.map Grid.ofRows
private theorem box30300_15_gram98_run0_eq : (box30300_15_gram96_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a1957195a985b385b36592548154973276a1a361936153613120321075ba63a853a8b59893b78196a986a685b385b365826542653165216598648564a65496546154)) = box30300_15_gram98_run0 := by decide +kernel

private def box30300_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram98_run0.bind (run row30300Orientation.signs 15 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a195))).map Grid.toRows)
private def box30300_15_gram98_run32 : Option (Grid 12) := box30300_15_gram98_run32Rows.map Grid.ofRows
private theorem box30300_15_gram98_run32_eq : (box30300_15_gram98_run0.bind (run row30300Orientation.signs 15 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a195)) = box30300_15_gram98_run32 := by decide +kernel

private theorem box30300_15_gram98_run : box30300_15_gram96_right.bind (run row30300Orientation.signs 47 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a1957195a985b385b36592548154973276a1a361936153613120321075ba63a853a8b59893b78196a986a685b385b365826542653165216598648564a65496546154) = box30300_15_gram98_run32 :=
  run_from_eq row30300Orientation.signs 32 15 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a1957195a985b385b36592548154973276a1a361936153613120321075ba63a853a8b59893b78196a986a685b385b365826542653165216598648564a65496546154 box30300_15_gram98_run0_eq (box30300_15_gram98_run32_eq)

def box30300_15_gram98 : Tree 12 := .close 47 0x32103298319893b7b376b3855362973276a1321063a8319893b77196a1957195a985b385b36592548154973276a1a361936153613120321075ba63a853a8b59893b78196a986a685b385b365826542653165216598648564a65496546154
private theorem box30300_15_gram98_checked : box30300_15_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram98_run (by decide +kernel)

def box30300_15_gram96 : Tree 12 := .split 69 0x74b993b7746575a472a4973274b993b7746575a472a49732321063a8b3857465316575a472a4b361a3619361536171a575ba74b953a897b57465316575a4a6b1ba61a361536175ba72b6a1957465b265316575a4b194a954a25492549342ba61312053a8b5985398b298b496b196a986a376a685b4657465826542652165619498648564a65496549154 5 6 (83007127160405) box30300_15_gram97 box30300_15_gram98
private theorem box30300_15_gram96_checked : box30300_15_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram96_run box30300_15_gram96_left_eq box30300_15_gram96_right_eq box30300_15_gram97_checked box30300_15_gram98_checked

def box30300_15_gram92 : Tree 12 := .split 6 0x9361312093b8216598649654 4 5 (96766540057457) box30300_15_gram93 box30300_15_gram96
private theorem box30300_15_gram92_checked : box30300_15_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram92_run box30300_15_gram92_left_eq box30300_15_gram92_right_eq box30300_15_gram93_checked box30300_15_gram96_checked

def box30300_15_gram88 : Tree 12 := .split 4 0x9651219491546154 5 6 (78177058505241) box30300_15_gram89 box30300_15_gram92
theorem box30300_15_gram88_checked : box30300_15_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram88_run box30300_15_gram88_left_eq box30300_15_gram88_right_eq box30300_15_gram89_checked box30300_15_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
