module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2058_run : box27686_30_gram2057_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2057_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2057_left

private def box27686_30_gram2058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2057_left 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram2058_left : Option (Grid 12) := box27686_30_gram2058_leftRows.map Grid.ofRows
private theorem box27686_30_gram2058_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2057_left 0 0 1 10 (108467895340888) false = box27686_30_gram2058_left := by decide +kernel

private def box27686_30_gram2058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2057_left 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram2058_right : Option (Grid 12) := box27686_30_gram2058_rightRows.map Grid.ofRows
private theorem box27686_30_gram2058_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2057_left 0 0 1 10 (108467895340888) true = box27686_30_gram2058_right := by decide +kernel

private def box27686_30_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2058_left.bind (run row27686Orientation.signs 6 0xa941403143a7a471a371a051))).map Grid.toRows)
private def box27686_30_gram2059_run0 : Option (Grid 12) := box27686_30_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2059_run0_eq : (box27686_30_gram2058_left.bind (run row27686Orientation.signs 6 0xa941403143a7a471a371a051)) = box27686_30_gram2059_run0 := by decide +kernel

private theorem box27686_30_gram2059_run : box27686_30_gram2058_left.bind (run row27686Orientation.signs 6 0xa941403143a7a471a371a051) = box27686_30_gram2059_run0 :=
  box27686_30_gram2059_run0_eq

private def box27686_30_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2059_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2059_left : Option (Grid 12) := box27686_30_gram2059_leftRows.map Grid.ofRows
private theorem box27686_30_gram2059_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2059_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2059_left := by decide +kernel

private def box27686_30_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2059_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2059_right : Option (Grid 12) := box27686_30_gram2059_rightRows.map Grid.ofRows
private theorem box27686_30_gram2059_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2059_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2059_right := by decide +kernel

private def box27686_30_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2059_left.bind (run row27686Orientation.signs 25 0x87a18731819391749783817387a181939173984084a79174978387a198a0a940983087a380a3a073a4718471a37187317031))).map Grid.toRows)
private def box27686_30_gram2060_run0 : Option (Grid 12) := box27686_30_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2060_run0_eq : (box27686_30_gram2059_left.bind (run row27686Orientation.signs 25 0x87a18731819391749783817387a181939173984084a79174978387a198a0a940983087a380a3a073a4718471a37187317031)) = box27686_30_gram2060_run0 := by decide +kernel

private theorem box27686_30_gram2060_run : box27686_30_gram2059_left.bind (run row27686Orientation.signs 25 0x87a18731819391749783817387a181939173984084a79174978387a198a0a940983087a380a3a073a4718471a37187317031) = box27686_30_gram2060_run0 :=
  box27686_30_gram2060_run0_eq

def box27686_30_gram2060 : Tree 12 := .close 25 0x87a18731819391749783817387a181939173984084a79174978387a198a0a940983087a380a3a073a4718471a37187317031
private theorem box27686_30_gram2060_checked : box27686_30_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2059_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2060_run (by decide +kernel)

private def box27686_30_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2059_right.bind (run row27686Orientation.signs 7 0x9830807387a187a375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2061_run0 : Option (Grid 12) := box27686_30_gram2061_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2061_run0_eq : (box27686_30_gram2059_right.bind (run row27686Orientation.signs 7 0x9830807387a187a375a1a471a371)) = box27686_30_gram2061_run0 := by decide +kernel

private theorem box27686_30_gram2061_run : box27686_30_gram2059_right.bind (run row27686Orientation.signs 7 0x9830807387a187a375a1a471a371) = box27686_30_gram2061_run0 :=
  box27686_30_gram2061_run0_eq

private def box27686_30_gram2061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2061_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2061_left : Option (Grid 12) := box27686_30_gram2061_leftRows.map Grid.ofRows
private theorem box27686_30_gram2061_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2061_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2061_left := by decide +kernel

private def box27686_30_gram2061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2061_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2061_right : Option (Grid 12) := box27686_30_gram2061_rightRows.map Grid.ofRows
private theorem box27686_30_gram2061_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2061_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2061_right := by decide +kernel

private def box27686_30_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2061_left.bind (run row27686Orientation.signs 32 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783817387a1917481939783817387a191749783817387a1819384a091749783807387a1819391749783217387a14031327084938193a0739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram2062_run0 : Option (Grid 12) := box27686_30_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2062_run0_eq : (box27686_30_gram2061_left.bind (run row27686Orientation.signs 32 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783817387a1917481939783817387a191749783817387a1819384a091749783807387a1819391749783217387a14031327084938193a0739143a371537143717031)) = box27686_30_gram2062_run0 := by decide +kernel

private def box27686_30_gram2062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2062_run0.bind (run row27686Orientation.signs 32 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783))).map Grid.toRows)
private def box27686_30_gram2062_run32 : Option (Grid 12) := box27686_30_gram2062_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2062_run32_eq : (box27686_30_gram2062_run0.bind (run row27686Orientation.signs 32 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783)) = box27686_30_gram2062_run32 := by decide +kernel

private def box27686_30_gram2062_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2062_run32.bind (run row27686Orientation.signs 14 0xb198b19791748193978391738173807387a1b7814081973187319031))).map Grid.toRows)
private def box27686_30_gram2062_run64 : Option (Grid 12) := box27686_30_gram2062_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2062_run64_eq : (box27686_30_gram2062_run32.bind (run row27686Orientation.signs 14 0xb198b19791748193978391738173807387a1b7814081973187319031)) = box27686_30_gram2062_run64 := by decide +kernel

private theorem box27686_30_gram2062_run : box27686_30_gram2061_left.bind (run row27686Orientation.signs 78 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783817387a1917481939783817387a191749783817387a1819384a091749783807387a1819391749783217387a14031327084938193a0739143a371537143717031) = box27686_30_gram2062_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783817387a1917481939783817387a191749783817387a1819384a091749783807387a1819391749783217387a14031327084938193a0739143a371537143717031 box27686_30_gram2062_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783 box27686_30_gram2062_run32_eq (box27686_30_gram2062_run64_eq))

private def box27686_30_gram2062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2062_run64 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2062_left : Option (Grid 12) := box27686_30_gram2062_leftRows.map Grid.ofRows
private theorem box27686_30_gram2062_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2062_run64 0 0 1 10 (102854215098939) false = box27686_30_gram2062_left := by decide +kernel

private def box27686_30_gram2062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2062_run64 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2062_right : Option (Grid 12) := box27686_30_gram2062_rightRows.map Grid.ofRows
private theorem box27686_30_gram2062_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2062_run64 0 0 1 10 (102854215098939) true = box27686_30_gram2062_right := by decide +kernel

private def box27686_30_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2062_left.bind (run row27686Orientation.signs 29 0x52b6b2655273b56252a1b2815371a27121a0b198b597b1979574917481939783918382738173a07387a175a154a1b781a0819571a471a371a271))).map Grid.toRows)
private def box27686_30_gram2063_run0 : Option (Grid 12) := box27686_30_gram2063_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2063_run0_eq : (box27686_30_gram2062_left.bind (run row27686Orientation.signs 29 0x52b6b2655273b56252a1b2815371a27121a0b198b597b1979574917481939783918382738173a07387a175a154a1b781a0819571a471a371a271)) = box27686_30_gram2063_run0 := by decide +kernel

private theorem box27686_30_gram2063_run : box27686_30_gram2062_left.bind (run row27686Orientation.signs 29 0x52b6b2655273b56252a1b2815371a27121a0b198b597b1979574917481939783918382738173a07387a175a154a1b781a0819571a471a371a271) = box27686_30_gram2063_run0 :=
  box27686_30_gram2063_run0_eq

def box27686_30_gram2063 : Tree 12 := .close 29 0x52b6b2655273b56252a1b2815371a27121a0b198b597b1979574917481939783918382738173a07387a175a154a1b781a0819571a471a371a271
private theorem box27686_30_gram2063_checked : box27686_30_gram2063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2062_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2063_run (by decide +kernel)

private def box27686_30_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2062_right.bind (run row27686Orientation.signs 32 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b281537185419731873182a021a08490b198b597b197917481939783a2738273527391738173a073807387a175a154a1b781a08140819571a4718471a3719731873190319840))).map Grid.toRows)
private def box27686_30_gram2064_run0 : Option (Grid 12) := box27686_30_gram2064_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2064_run0_eq : (box27686_30_gram2062_right.bind (run row27686Orientation.signs 32 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b281537185419731873182a021a08490b198b597b197917481939783a2738273527391738173a073807387a175a154a1b781a08140819571a4718471a3719731873190319840)) = box27686_30_gram2064_run0 := by decide +kernel

private def box27686_30_gram2064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2064_run0.bind (run row27686Orientation.signs 20 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b28153718541))).map Grid.toRows)
private def box27686_30_gram2064_run32 : Option (Grid 12) := box27686_30_gram2064_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2064_run32_eq : (box27686_30_gram2064_run0.bind (run row27686Orientation.signs 20 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b28153718541)) = box27686_30_gram2064_run32 := by decide +kernel

private theorem box27686_30_gram2064_run : box27686_30_gram2062_right.bind (run row27686Orientation.signs 52 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b281537185419731873182a021a08490b198b597b197917481939783a2738273527391738173a073807387a175a154a1b781a08140819571a4718471a3719731873190319840) = box27686_30_gram2064_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b281537185419731873182a021a08490b198b597b197917481939783a2738273527391738173a073807387a175a154a1b781a08140819571a4718471a3719731873190319840 box27686_30_gram2064_run0_eq (box27686_30_gram2064_run32_eq)

def box27686_30_gram2064 : Tree 12 := .close 52 0x21b8b197b785b175b2659174819397838273527391738173b56287a185a152a1b781b281537185419731873182a021a08490b198b597b197917481939783a2738273527391738173a073807387a175a154a1b781a08140819571a4718471a3719731873190319840
private theorem box27686_30_gram2064_checked : box27686_30_gram2064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2062_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2064_run (by decide +kernel)

def box27686_30_gram2062 : Tree 12 := .split 78 0xb198b19791748193978391738173807387a1b781408197318731903184a098409174b19381939783b18391738173807387a1b3989174b79381939783817387a1a08184909840b3989174819397838173807387a19840917481939783817387a1917481939783817387a191749783817387a1819384a091749783807387a1819391749783217387a14031327084938193a0739143a371537143717031 1 10 (102854215098939) box27686_30_gram2063 box27686_30_gram2064
private theorem box27686_30_gram2062_checked : box27686_30_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2061_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2062_run box27686_30_gram2062_left_eq box27686_30_gram2062_right_eq box27686_30_gram2063_checked box27686_30_gram2064_checked

private def box27686_30_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2061_right.bind (run row27686Orientation.signs 13 0x6372765363727653637276536372213032706371537132717031))).map Grid.toRows)
private def box27686_30_gram2065_run0 : Option (Grid 12) := box27686_30_gram2065_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2065_run0_eq : (box27686_30_gram2061_right.bind (run row27686Orientation.signs 13 0x6372765363727653637276536372213032706371537132717031)) = box27686_30_gram2065_run0 := by decide +kernel

private theorem box27686_30_gram2065_run : box27686_30_gram2061_right.bind (run row27686Orientation.signs 13 0x6372765363727653637276536372213032706371537132717031) = box27686_30_gram2065_run0 :=
  box27686_30_gram2065_run0_eq

private def box27686_30_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2065_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2065_left : Option (Grid 12) := box27686_30_gram2065_leftRows.map Grid.ofRows
private theorem box27686_30_gram2065_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2065_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2065_left := by decide +kernel

private def box27686_30_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2065_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2065_right : Option (Grid 12) := box27686_30_gram2065_rightRows.map Grid.ofRows
private theorem box27686_30_gram2065_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2065_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2065_right := by decide +kernel

private def box27686_30_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2065_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a0814081a62184a0849081939783807391436372615287a152a1a2719731403184a021a043a791749783857352738173a073765387a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram2066_run0 : Option (Grid 12) := box27686_30_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2066_run0_eq : (box27686_30_gram2065_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a0814081a62184a0849081939783807391436372615287a152a1a2719731403184a021a043a791749783857352738173a073765387a175a154a1a471a371a271a051)) = box27686_30_gram2066_run0 := by decide +kernel

private def box27686_30_gram2066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2066_run0.bind (run row27686Orientation.signs 28 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a081))).map Grid.toRows)
private def box27686_30_gram2066_run32 : Option (Grid 12) := box27686_30_gram2066_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2066_run32_eq : (box27686_30_gram2066_run0.bind (run row27686Orientation.signs 28 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a081)) = box27686_30_gram2066_run32 := by decide +kernel

private theorem box27686_30_gram2066_run : box27686_30_gram2065_left.bind (run row27686Orientation.signs 60 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a0814081a62184a0849081939783807391436372615287a152a1a2719731403184a021a043a791749783857352738173a073765387a175a154a1a471a371a271a051) = box27686_30_gram2066_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a0814081a62184a0849081939783807391436372615287a152a1a2719731403184a021a043a791749783857352738173a073765387a175a154a1a471a371a271a051 box27686_30_gram2066_run0_eq (box27686_30_gram2066_run32_eq)

def box27686_30_gram2066 : Tree 12 := .close 60 0x862182a021a086b996b89675867561758193a0819571a27195418621762121a0984061a5917497838273917381738073765387a185a1a0814081a62184a0849081939783807391436372615287a152a1a2719731403184a021a043a791749783857352738173a073765387a175a154a1a471a371a271a051
private theorem box27686_30_gram2066_checked : box27686_30_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2065_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2066_run (by decide +kernel)

private def box27686_30_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2065_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967595718621762182a0984096b86175978386738273817387a1762184a098408493819397537653954391436352615252a153719541403184a021a0849043a752738173a073807387a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram2067_run0 : Option (Grid 12) := box27686_30_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2067_run0_eq : (box27686_30_gram2065_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967595718621762182a0984096b86175978386738273817387a1762184a098408493819397537653954391436352615252a153719541403184a021a0849043a752738173a073807387a175a154a1a471a371a271a051)) = box27686_30_gram2067_run0 := by decide +kernel

private def box27686_30_gram2067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2067_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967595718621762182a0984096b86175978386738273))).map Grid.toRows)
private def box27686_30_gram2067_run32 : Option (Grid 12) := box27686_30_gram2067_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2067_run32_eq : (box27686_30_gram2067_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967595718621762182a0984096b86175978386738273)) = box27686_30_gram2067_run32 := by decide +kernel

private theorem box27686_30_gram2067_run : box27686_30_gram2065_right.bind (run row27686Orientation.signs 46 0x86b996b898b6967595718621762182a0984096b86175978386738273817387a1762184a098408493819397537653954391436352615252a153719541403184a021a0849043a752738173a073807387a175a154a1a471a371a271a051) = box27686_30_gram2067_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b6967595718621762182a0984096b86175978386738273817387a1762184a098408493819397537653954391436352615252a153719541403184a021a0849043a752738173a073807387a175a154a1a471a371a271a051 box27686_30_gram2067_run0_eq (box27686_30_gram2067_run32_eq)

def box27686_30_gram2067 : Tree 12 := .close 46 0x86b996b898b6967595718621762182a0984096b86175978386738273817387a1762184a098408493819397537653954391436352615252a153719541403184a021a0849043a752738173a073807387a175a154a1a471a371a271a051
private theorem box27686_30_gram2067_checked : box27686_30_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2065_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2067_run (by decide +kernel)

def box27686_30_gram2065 : Tree 12 := .split 13 0x6372765363727653637276536372213032706371537132717031 1 10 (102854215098939) box27686_30_gram2066 box27686_30_gram2067
private theorem box27686_30_gram2065_checked : box27686_30_gram2065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2061_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2065_run box27686_30_gram2065_left_eq box27686_30_gram2065_right_eq box27686_30_gram2066_checked box27686_30_gram2067_checked

def box27686_30_gram2061 : Tree 12 := .split 7 0x9830807387a187a375a1a471a371 3 7 (98063949202180) box27686_30_gram2062 box27686_30_gram2065
private theorem box27686_30_gram2061_checked : box27686_30_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2059_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2061_run box27686_30_gram2061_left_eq box27686_30_gram2061_right_eq box27686_30_gram2062_checked box27686_30_gram2065_checked

def box27686_30_gram2059 : Tree 12 := .split 6 0xa941403143a7a471a371a051 1 7 (-62734214503372) box27686_30_gram2060 box27686_30_gram2061
private theorem box27686_30_gram2059_checked : box27686_30_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2058_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2059_run box27686_30_gram2059_left_eq box27686_30_gram2059_right_eq box27686_30_gram2060_checked box27686_30_gram2061_checked

private theorem box27686_30_gram2068_run : box27686_30_gram2058_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2058_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2058_right

private def box27686_30_gram2068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2058_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2068_left : Option (Grid 12) := box27686_30_gram2068_leftRows.map Grid.ofRows
private theorem box27686_30_gram2068_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2058_right 0 0 1 7 (-62734214503372) false = box27686_30_gram2068_left := by decide +kernel

private def box27686_30_gram2068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2058_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2068_right : Option (Grid 12) := box27686_30_gram2068_rightRows.map Grid.ofRows
private theorem box27686_30_gram2068_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2058_right 0 0 1 7 (-62734214503372) true = box27686_30_gram2068_right := by decide +kernel

private def box27686_30_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2068_left.bind (run row27686Orientation.signs 21 0x7653637284a076536372a051503132708073547153717051954184a787a375a1a4715471a37132717031))).map Grid.toRows)
private def box27686_30_gram2069_run0 : Option (Grid 12) := box27686_30_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2069_run0_eq : (box27686_30_gram2068_left.bind (run row27686Orientation.signs 21 0x7653637284a076536372a051503132708073547153717051954184a787a375a1a4715471a37132717031)) = box27686_30_gram2069_run0 := by decide +kernel

private theorem box27686_30_gram2069_run : box27686_30_gram2068_left.bind (run row27686Orientation.signs 21 0x7653637284a076536372a051503132708073547153717051954184a787a375a1a4715471a37132717031) = box27686_30_gram2069_run0 :=
  box27686_30_gram2069_run0_eq

private def box27686_30_gram2069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2069_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2069_left : Option (Grid 12) := box27686_30_gram2069_leftRows.map Grid.ofRows
private theorem box27686_30_gram2069_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2069_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2069_left := by decide +kernel

private def box27686_30_gram2069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2069_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2069_right : Option (Grid 12) := box27686_30_gram2069_rightRows.map Grid.ofRows
private theorem box27686_30_gram2069_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2069_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2069_right := by decide +kernel

private def box27686_30_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2069_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967561758621762161a5a62161a5a62161a5a62182a09840615252a19571a27184a09740213097835273807387a14031327087a384938193954391435371437170319840))).map Grid.toRows)
private def box27686_30_gram2070_run0 : Option (Grid 12) := box27686_30_gram2070_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2070_run0_eq : (box27686_30_gram2069_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967561758621762161a5a62161a5a62161a5a62182a09840615252a19571a27184a09740213097835273807387a14031327087a384938193954391435371437170319840)) = box27686_30_gram2070_run0 := by decide +kernel

private def box27686_30_gram2070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2070_run0.bind (run row27686Orientation.signs 8 0x98b696758621762186b996b896756175))).map Grid.toRows)
private def box27686_30_gram2070_run32 : Option (Grid 12) := box27686_30_gram2070_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2070_run32_eq : (box27686_30_gram2070_run0.bind (run row27686Orientation.signs 8 0x98b696758621762186b996b896756175)) = box27686_30_gram2070_run32 := by decide +kernel

private theorem box27686_30_gram2070_run : box27686_30_gram2069_left.bind (run row27686Orientation.signs 40 0x98b696758621762186b996b8967561758621762161a5a62161a5a62161a5a62182a09840615252a19571a27184a09740213097835273807387a14031327087a384938193954391435371437170319840) = box27686_30_gram2070_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696758621762186b996b8967561758621762161a5a62161a5a62161a5a62182a09840615252a19571a27184a09740213097835273807387a14031327087a384938193954391435371437170319840 box27686_30_gram2070_run0_eq (box27686_30_gram2070_run32_eq)

def box27686_30_gram2070 : Tree 12 := .close 40 0x98b696758621762186b996b8967561758621762161a5a62161a5a62161a5a62182a09840615252a19571a27184a09740213097835273807387a14031327087a384938193954391435371437170319840
private theorem box27686_30_gram2070_checked : box27686_30_gram2070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2069_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2070_run (by decide +kernel)

private def box27686_30_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2069_right.bind (run row27686Orientation.signs 32 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a082a09840954021306175807391436152763287a152a1a2715031403187a032702130632043a75273a0738073607376536372a371637153714371327175317031))).map Grid.toRows)
private def box27686_30_gram2071_run0 : Option (Grid 12) := box27686_30_gram2071_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2071_run0_eq : (box27686_30_gram2069_right.bind (run row27686Orientation.signs 32 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a082a09840954021306175807391436152763287a152a1a2715031403187a032702130632043a75273a0738073607376536372a371637153714371327175317031)) = box27686_30_gram2071_run0 := by decide +kernel

private def box27686_30_gram2071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2071_run0.bind (run row27686Orientation.signs 22 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a0))).map Grid.toRows)
private def box27686_30_gram2071_run32 : Option (Grid 12) := box27686_30_gram2071_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2071_run32_eq : (box27686_30_gram2071_run0.bind (run row27686Orientation.signs 22 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a0)) = box27686_30_gram2071_run32 := by decide +kernel

private theorem box27686_30_gram2071_run : box27686_30_gram2069_right.bind (run row27686Orientation.signs 54 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a082a09840954021306175807391436152763287a152a1a2715031403187a032702130632043a75273a0738073607376536372a371637153714371327175317031) = box27686_30_gram2071_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a082a09840954021306175807391436152763287a152a1a2715031403187a032702130632043a75273a0738073607376536372a371637153714371327175317031 box27686_30_gram2071_run0_eq (box27686_30_gram2071_run32_eq)

def box27686_30_gram2071 : Tree 12 := .close 54 0x716575a3a382618281628261762182a086b996b89675617597838073975398439571a2718621762187a084a082a09840954021306175807391436152763287a152a1a2715031403187a032702130632043a75273a0738073607376536372a371637153714371327175317031
private theorem box27686_30_gram2071_checked : box27686_30_gram2071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2069_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2071_run (by decide +kernel)

def box27686_30_gram2069 : Tree 12 := .split 21 0x7653637284a076536372a051503132708073547153717051954184a787a375a1a4715471a37132717031 3 7 (98063949202180) box27686_30_gram2070 box27686_30_gram2071
private theorem box27686_30_gram2069_checked : box27686_30_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2068_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2069_run box27686_30_gram2069_left_eq box27686_30_gram2069_right_eq box27686_30_gram2070_checked box27686_30_gram2071_checked

private def box27686_30_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2068_right.bind (run row27686Orientation.signs 13 0x98408493807387a14031984084a743a787a3807375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2072_run0 : Option (Grid 12) := box27686_30_gram2072_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2072_run0_eq : (box27686_30_gram2068_right.bind (run row27686Orientation.signs 13 0x98408493807387a14031984084a743a787a3807375a1a471a371)) = box27686_30_gram2072_run0 := by decide +kernel

private theorem box27686_30_gram2072_run : box27686_30_gram2068_right.bind (run row27686Orientation.signs 13 0x98408493807387a14031984084a743a787a3807375a1a471a371) = box27686_30_gram2072_run0 :=
  box27686_30_gram2072_run0_eq

private def box27686_30_gram2072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2072_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2072_left : Option (Grid 12) := box27686_30_gram2072_leftRows.map Grid.ofRows
private theorem box27686_30_gram2072_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2072_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2072_left := by decide +kernel

private def box27686_30_gram2072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2072_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2072_right : Option (Grid 12) := box27686_30_gram2072_rightRows.map Grid.ofRows
private theorem box27686_30_gram2072_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2072_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2072_right := by decide +kernel

private def box27686_30_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2072_left.bind (run row27686Orientation.signs 13 0x6372765363727653637298404031327021308493537143717031))).map Grid.toRows)
private def box27686_30_gram2073_run0 : Option (Grid 12) := box27686_30_gram2073_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2073_run0_eq : (box27686_30_gram2072_left.bind (run row27686Orientation.signs 13 0x6372765363727653637298404031327021308493537143717031)) = box27686_30_gram2073_run0 := by decide +kernel

private theorem box27686_30_gram2073_run : box27686_30_gram2072_left.bind (run row27686Orientation.signs 13 0x6372765363727653637298404031327021308493537143717031) = box27686_30_gram2073_run0 :=
  box27686_30_gram2073_run0_eq

private def box27686_30_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2073_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2073_left : Option (Grid 12) := box27686_30_gram2073_leftRows.map Grid.ofRows
private theorem box27686_30_gram2073_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2073_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2073_left := by decide +kernel

private def box27686_30_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2073_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2073_right : Option (Grid 12) := box27686_30_gram2073_rightRows.map Grid.ofRows
private theorem box27686_30_gram2073_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2073_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2073_right := by decide +kernel

private def box27686_30_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2073_left.bind (run row27686Orientation.signs 24 0x86218273615287a1819352739843914363725371403184a082a021a0a94043a7a273a0738073765375a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2074_run0 : Option (Grid 12) := box27686_30_gram2074_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2074_run0_eq : (box27686_30_gram2073_left.bind (run row27686Orientation.signs 24 0x86218273615287a1819352739843914363725371403184a082a021a0a94043a7a273a0738073765375a1a471a371a051)) = box27686_30_gram2074_run0 := by decide +kernel

private theorem box27686_30_gram2074_run : box27686_30_gram2073_left.bind (run row27686Orientation.signs 24 0x86218273615287a1819352739843914363725371403184a082a021a0a94043a7a273a0738073765375a1a471a371a051) = box27686_30_gram2074_run0 :=
  box27686_30_gram2074_run0_eq

private def box27686_30_gram2074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2074_run0 0 0 1 7 (-57257907411744) false).map Grid.toRows)
private def box27686_30_gram2074_left : Option (Grid 12) := box27686_30_gram2074_leftRows.map Grid.ofRows
private theorem box27686_30_gram2074_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2074_run0 0 0 1 7 (-57257907411744) false = box27686_30_gram2074_left := by decide +kernel

private def box27686_30_gram2074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2074_run0 0 0 1 7 (-57257907411744) true).map Grid.toRows)
private def box27686_30_gram2074_right : Option (Grid 12) := box27686_30_gram2074_rightRows.map Grid.ofRows
private theorem box27686_30_gram2074_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2074_run0 0 0 1 7 (-57257907411744) true = box27686_30_gram2074_right := by decide +kernel

private def box27686_30_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2074_left.bind (run row27686Orientation.signs 25 0x98b6967586759574978385739843954387a1762184a02130617587a3819380739143763275a1a4715471a371637143713271))).map Grid.toRows)
private def box27686_30_gram2075_run0 : Option (Grid 12) := box27686_30_gram2075_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2075_run0_eq : (box27686_30_gram2074_left.bind (run row27686Orientation.signs 25 0x98b6967586759574978385739843954387a1762184a02130617587a3819380739143763275a1a4715471a371637143713271)) = box27686_30_gram2075_run0 := by decide +kernel

private theorem box27686_30_gram2075_run : box27686_30_gram2074_left.bind (run row27686Orientation.signs 25 0x98b6967586759574978385739843954387a1762184a02130617587a3819380739143763275a1a4715471a371637143713271) = box27686_30_gram2075_run0 :=
  box27686_30_gram2075_run0_eq

def box27686_30_gram2075 : Tree 12 := .close 25 0x98b6967586759574978385739843954387a1762184a02130617587a3819380739143763275a1a4715471a371637143713271
private theorem box27686_30_gram2075_checked : box27686_30_gram2075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2074_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2075_run (by decide +kernel)

private def box27686_30_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2074_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573984387a185a195718571537195419731762184a021a096b843a761a598a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2076_run0 : Option (Grid 12) := box27686_30_gram2076_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2076_run0_eq : (box27686_30_gram2074_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573984387a185a195718571537195419731762184a021a096b843a761a598a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031)) = box27686_30_gram2076_run0 := by decide +kernel

private def box27686_30_gram2076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2076_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563759783))).map Grid.toRows)
private def box27686_30_gram2076_run32 : Option (Grid 12) := box27686_30_gram2076_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2076_run32_eq : (box27686_30_gram2076_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563759783)) = box27686_30_gram2076_run32 := by decide +kernel

private theorem box27686_30_gram2076_run : box27686_30_gram2074_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b696758675637597838573984387a185a195718571537195419731762184a021a096b843a761a598a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031) = box27686_30_gram2076_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b696758675637597838573984387a185a195718571537195419731762184a021a096b843a761a598a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031 box27686_30_gram2076_run0_eq (box27686_30_gram2076_run32_eq)

def box27686_30_gram2076 : Tree 12 := .close 40 0x63b996b8b39898b696758675637597838573984387a185a195718571537195419731762184a021a096b843a761a598a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031
private theorem box27686_30_gram2076_checked : box27686_30_gram2076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2074_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2076_run (by decide +kernel)

def box27686_30_gram2074 : Tree 12 := .split 24 0x86218273615287a1819352739843914363725371403184a082a021a0a94043a7a273a0738073765375a1a471a371a051 1 7 (-57257907411744) box27686_30_gram2075 box27686_30_gram2076
private theorem box27686_30_gram2074_checked : box27686_30_gram2074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2073_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2074_run box27686_30_gram2074_left_eq box27686_30_gram2074_right_eq box27686_30_gram2075_checked box27686_30_gram2076_checked

private def box27686_30_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2073_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758621762161a59843a62184a082a021a061a5978382738073a6537653635287a1957181939783527398439143537184a043a7a273a073807375a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram2077_run0 : Option (Grid 12) := box27686_30_gram2077_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2077_run0_eq : (box27686_30_gram2073_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561758621762161a59843a62184a082a021a061a5978382738073a6537653635287a1957181939783527398439143537184a043a7a273a073807375a1a471a371a051)) = box27686_30_gram2077_run0 := by decide +kernel

private def box27686_30_gram2077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2077_run0.bind (run row27686Orientation.signs 8 0x98b696718621762186b996b896756175))).map Grid.toRows)
private def box27686_30_gram2077_run32 : Option (Grid 12) := box27686_30_gram2077_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2077_run32_eq : (box27686_30_gram2077_run0.bind (run row27686Orientation.signs 8 0x98b696718621762186b996b896756175)) = box27686_30_gram2077_run32 := by decide +kernel

private theorem box27686_30_gram2077_run : box27686_30_gram2073_right.bind (run row27686Orientation.signs 40 0x98b696718621762186b996b8967561758621762161a59843a62184a082a021a061a5978382738073a6537653635287a1957181939783527398439143537184a043a7a273a073807375a1a471a371a051) = box27686_30_gram2077_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696718621762186b996b8967561758621762161a59843a62184a082a021a061a5978382738073a6537653635287a1957181939783527398439143537184a043a7a273a073807375a1a471a371a051 box27686_30_gram2077_run0_eq (box27686_30_gram2077_run32_eq)

def box27686_30_gram2077 : Tree 12 := .close 40 0x98b696718621762186b996b8967561758621762161a59843a62184a082a021a061a5978382738073a6537653635287a1957181939783527398439143537184a043a7a273a073807375a1a471a371a051
private theorem box27686_30_gram2077_checked : box27686_30_gram2077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2073_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2077_run (by decide +kernel)

def box27686_30_gram2073 : Tree 12 := .split 13 0x6372765363727653637298404031327021308493537143717031 1 10 (114081575582837) box27686_30_gram2074 box27686_30_gram2077
private theorem box27686_30_gram2073_checked : box27686_30_gram2073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2072_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2073_run box27686_30_gram2073_left_eq box27686_30_gram2073_right_eq box27686_30_gram2074_checked box27686_30_gram2077_checked

private def box27686_30_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2072_right.bind (run row27686Orientation.signs 17 0x637276536372213084938073765391436372327043a7a37163715371327197317031))).map Grid.toRows)
private def box27686_30_gram2078_run0 : Option (Grid 12) := box27686_30_gram2078_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2078_run0_eq : (box27686_30_gram2072_right.bind (run row27686Orientation.signs 17 0x637276536372213084938073765391436372327043a7a37163715371327197317031)) = box27686_30_gram2078_run0 := by decide +kernel

private theorem box27686_30_gram2078_run : box27686_30_gram2072_right.bind (run row27686Orientation.signs 17 0x637276536372213084938073765391436372327043a7a37163715371327197317031) = box27686_30_gram2078_run0 :=
  box27686_30_gram2078_run0_eq

private def box27686_30_gram2078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2078_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2078_left : Option (Grid 12) := box27686_30_gram2078_leftRows.map Grid.ofRows
private theorem box27686_30_gram2078_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2078_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2078_left := by decide +kernel

private def box27686_30_gram2078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2078_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2078_right : Option (Grid 12) := box27686_30_gram2078_rightRows.map Grid.ofRows
private theorem box27686_30_gram2078_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2078_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2078_right := by decide +kernel

private def box27686_30_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2078_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a086b996b896758675617597838673857382738073984387a185a1762184a021a08193857397537653954391436352615252a195715371a271403121a0984043a787a35273a073807387a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram2079_run0 : Option (Grid 12) := box27686_30_gram2079_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2079_run0_eq : (box27686_30_gram2078_left.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a086b996b896758675617597838673857382738073984387a185a1762184a021a08193857397537653954391436352615252a195715371a271403121a0984043a787a35273a073807387a175a154a1a471a371a271a051)) = box27686_30_gram2079_run0 := by decide +kernel

private def box27686_30_gram2079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2079_run0.bind (run row27686Orientation.signs 18 0x98b6967598438621762184a082a086b996b8967586756175978386738573827380739843))).map Grid.toRows)
private def box27686_30_gram2079_run32 : Option (Grid 12) := box27686_30_gram2079_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2079_run32_eq : (box27686_30_gram2079_run0.bind (run row27686Orientation.signs 18 0x98b6967598438621762184a082a086b996b8967586756175978386738573827380739843)) = box27686_30_gram2079_run32 := by decide +kernel

private theorem box27686_30_gram2079_run : box27686_30_gram2078_left.bind (run row27686Orientation.signs 50 0x98b6967598438621762184a082a086b996b896758675617597838673857382738073984387a185a1762184a021a08193857397537653954391436352615252a195715371a271403121a0984043a787a35273a073807387a175a154a1a471a371a271a051) = box27686_30_gram2079_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b6967598438621762184a082a086b996b896758675617597838673857382738073984387a185a1762184a021a08193857397537653954391436352615252a195715371a271403121a0984043a787a35273a073807387a175a154a1a471a371a271a051 box27686_30_gram2079_run0_eq (box27686_30_gram2079_run32_eq)

def box27686_30_gram2079 : Tree 12 := .close 50 0x98b6967598438621762184a082a086b996b896758675617597838673857382738073984387a185a1762184a021a08193857397537653954391436352615252a195715371a271403121a0984043a787a35273a073807387a175a154a1a471a371a271a051
private theorem box27686_30_gram2079_checked : box27686_30_gram2079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2078_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2079_run (by decide +kernel)

private def box27686_30_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2078_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571a05197415031762184a021a081935273807376539843954391436352615252a195715371a271403184a021a043a787a35273a07375a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram2080_run0 : Option (Grid 12) := box27686_30_gram2080_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2080_run0_eq : (box27686_30_gram2078_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571a05197415031762184a021a081935273807376539843954391436352615252a195715371a271403184a021a043a787a35273a07375a154a1a471a371a271a051)) = box27686_30_gram2080_run0 := by decide +kernel

private def box27686_30_gram2080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2080_run0.bind (run row27686Orientation.signs 20 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571))).map Grid.toRows)
private def box27686_30_gram2080_run32 : Option (Grid 12) := box27686_30_gram2080_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2080_run32_eq : (box27686_30_gram2080_run0.bind (run row27686Orientation.signs 20 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571)) = box27686_30_gram2080_run32 := by decide +kernel

private theorem box27686_30_gram2080_run : box27686_30_gram2078_right.bind (run row27686Orientation.signs 52 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571a05197415031762184a021a081935273807376539843954391436352615252a195715371a271403184a021a043a787a35273a07375a154a1a471a371a271a051) = box27686_30_gram2080_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571a05197415031762184a021a081935273807376539843954391436352615252a195715371a271403184a021a043a787a35273a07375a154a1a471a371a271a051 box27686_30_gram2080_run0_eq (box27686_30_gram2080_run32_eq)

def box27686_30_gram2080 : Tree 12 := .close 52 0x98b6967598438621762184a082a021a086b996b89675617597838673827380739843635287a19571a05197415031762184a021a081935273807376539843954391436352615252a195715371a271403184a021a043a787a35273a07375a154a1a471a371a271a051
private theorem box27686_30_gram2080_checked : box27686_30_gram2080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2078_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2080_run (by decide +kernel)

def box27686_30_gram2078 : Tree 12 := .split 17 0x637276536372213084938073765391436372327043a7a37163715371327197317031 1 10 (114081575582837) box27686_30_gram2079 box27686_30_gram2080
private theorem box27686_30_gram2078_checked : box27686_30_gram2078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2072_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2078_run box27686_30_gram2078_left_eq box27686_30_gram2078_right_eq box27686_30_gram2079_checked box27686_30_gram2080_checked

def box27686_30_gram2072 : Tree 12 := .split 13 0x98408493807387a14031984084a743a787a3807375a1a471a371 3 7 (98063949202180) box27686_30_gram2073 box27686_30_gram2078
private theorem box27686_30_gram2072_checked : box27686_30_gram2072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2068_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2072_run box27686_30_gram2072_left_eq box27686_30_gram2072_right_eq box27686_30_gram2073_checked box27686_30_gram2078_checked

def box27686_30_gram2068 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram2069 box27686_30_gram2072
private theorem box27686_30_gram2068_checked : box27686_30_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2058_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2068_run box27686_30_gram2068_left_eq box27686_30_gram2068_right_eq box27686_30_gram2069_checked box27686_30_gram2072_checked

def box27686_30_gram2058 : Tree 12 := .split 0 0x0 1 10 (108467895340888) box27686_30_gram2059 box27686_30_gram2068
theorem box27686_30_gram2058_checked : box27686_30_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2057_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2058_run box27686_30_gram2058_left_eq box27686_30_gram2058_right_eq box27686_30_gram2059_checked box27686_30_gram2068_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
