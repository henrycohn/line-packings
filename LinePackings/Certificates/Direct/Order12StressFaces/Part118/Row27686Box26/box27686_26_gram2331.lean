module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2311_right.bind (run row27686Orientation.signs 2 0x95419173))).map Grid.toRows)
private def box27686_26_gram2331_run0 : Option (Grid 12) := box27686_26_gram2331_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2331_run0_eq : (box27686_26_gram2311_right.bind (run row27686Orientation.signs 2 0x95419173)) = box27686_26_gram2331_run0 := by decide +kernel

private theorem box27686_26_gram2331_run : box27686_26_gram2311_right.bind (run row27686Orientation.signs 2 0x95419173) = box27686_26_gram2331_run0 :=
  box27686_26_gram2331_run0_eq

private def box27686_26_gram2331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2331_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2331_left : Option (Grid 12) := box27686_26_gram2331_leftRows.map Grid.ofRows
private theorem box27686_26_gram2331_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2331_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2331_left := by decide +kernel

private def box27686_26_gram2331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2331_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2331_right : Option (Grid 12) := box27686_26_gram2331_rightRows.map Grid.ofRows
private theorem box27686_26_gram2331_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2331_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2331_right := by decide +kernel

private theorem box27686_26_gram2332_run : box27686_26_gram2331_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2331_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2331_left

private def box27686_26_gram2332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2331_left 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2332_left : Option (Grid 12) := box27686_26_gram2332_leftRows.map Grid.ofRows
private theorem box27686_26_gram2332_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2331_left 0 0 1 7 (-61474421511911) false = box27686_26_gram2332_left := by decide +kernel

private def box27686_26_gram2332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2331_left 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2332_right : Option (Grid 12) := box27686_26_gram2332_rightRows.map Grid.ofRows
private theorem box27686_26_gram2332_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2331_left 0 0 1 7 (-61474421511911) true = box27686_26_gram2332_right := by decide +kernel

private def box27686_26_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2332_left.bind (run row27686Orientation.signs 18 0x984084a080738493a051984084a787a3a0738073504375a154a1a471a371437132717031))).map Grid.toRows)
private def box27686_26_gram2333_run0 : Option (Grid 12) := box27686_26_gram2333_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2333_run0_eq : (box27686_26_gram2332_left.bind (run row27686Orientation.signs 18 0x984084a080738493a051984084a787a3a0738073504375a154a1a471a371437132717031)) = box27686_26_gram2333_run0 := by decide +kernel

private theorem box27686_26_gram2333_run : box27686_26_gram2332_left.bind (run row27686Orientation.signs 18 0x984084a080738493a051984084a787a3a0738073504375a154a1a471a371437132717031) = box27686_26_gram2333_run0 :=
  box27686_26_gram2333_run0_eq

private def box27686_26_gram2333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2333_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2333_left : Option (Grid 12) := box27686_26_gram2333_leftRows.map Grid.ofRows
private theorem box27686_26_gram2333_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2333_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2333_left := by decide +kernel

private def box27686_26_gram2333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2333_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2333_right : Option (Grid 12) := box27686_26_gram2333_rightRows.map Grid.ofRows
private theorem box27686_26_gram2333_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2333_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2333_right := by decide +kernel

private def box27686_26_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2333_left.bind (run row27686Orientation.signs 23 0x6372b1837653b398984084a08493819321738073914387a14031327043a7819391436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2334_run0 : Option (Grid 12) := box27686_26_gram2334_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2334_run0_eq : (box27686_26_gram2333_left.bind (run row27686Orientation.signs 23 0x6372b1837653b398984084a08493819321738073914387a14031327043a7819391436372a3715371437170313270)) = box27686_26_gram2334_run0 := by decide +kernel

private theorem box27686_26_gram2334_run : box27686_26_gram2333_left.bind (run row27686Orientation.signs 23 0x6372b1837653b398984084a08493819321738073914387a14031327043a7819391436372a3715371437170313270) = box27686_26_gram2334_run0 :=
  box27686_26_gram2334_run0_eq

private def box27686_26_gram2334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2334_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2334_left : Option (Grid 12) := box27686_26_gram2334_leftRows.map Grid.ofRows
private theorem box27686_26_gram2334_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2334_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2334_left := by decide +kernel

private def box27686_26_gram2334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2334_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2334_right : Option (Grid 12) := box27686_26_gram2334_rightRows.map Grid.ofRows
private theorem box27686_26_gram2334_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2334_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2334_right := by decide +kernel

private def box27686_26_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2334_left.bind (run row27686Orientation.signs 32 0xb176b795b785b1756175957497838573b56287a1b781b28195718571827187317621b198b597b19761a581939173a65376536352b781957153718741973184a09840b1849174b793978382735273807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2335_run0 : Option (Grid 12) := box27686_26_gram2335_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2335_run0_eq : (box27686_26_gram2334_left.bind (run row27686Orientation.signs 32 0xb176b795b785b1756175957497838573b56287a1b781b28195718571827187317621b198b597b19761a581939173a65376536352b781957153718741973184a09840b1849174b793978382735273807387a175a184a154a1a471a371)) = box27686_26_gram2335_run0 := by decide +kernel

private def box27686_26_gram2335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2335_run0.bind (run row27686Orientation.signs 14 0xb176b795b785b1756175957497838573b56287a1b781b28195718571))).map Grid.toRows)
private def box27686_26_gram2335_run32 : Option (Grid 12) := box27686_26_gram2335_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2335_run32_eq : (box27686_26_gram2335_run0.bind (run row27686Orientation.signs 14 0xb176b795b785b1756175957497838573b56287a1b781b28195718571)) = box27686_26_gram2335_run32 := by decide +kernel

private theorem box27686_26_gram2335_run : box27686_26_gram2334_left.bind (run row27686Orientation.signs 46 0xb176b795b785b1756175957497838573b56287a1b781b28195718571827187317621b198b597b19761a581939173a65376536352b781957153718741973184a09840b1849174b793978382735273807387a175a184a154a1a471a371) = box27686_26_gram2335_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb176b795b785b1756175957497838573b56287a1b781b28195718571827187317621b198b597b19761a581939173a65376536352b781957153718741973184a09840b1849174b793978382735273807387a175a184a154a1a471a371 box27686_26_gram2335_run0_eq (box27686_26_gram2335_run32_eq)

def box27686_26_gram2335 : Tree 12 := .close 46 0xb176b795b785b1756175957497838573b56287a1b781b28195718571827187317621b198b597b19761a581939173a65376536352b781957153718741973184a09840b1849174b793978382735273807387a175a184a154a1a471a371
private theorem box27686_26_gram2335_checked : box27686_26_gram2335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2334_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2335_run (by decide +kernel)

private def box27686_26_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2334_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a185a19671957186217621974061a581938573a653765398439543914363529571537184a021a043a79783a27382735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2336_run0 : Option (Grid 12) := box27686_26_gram2336_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2336_run0_eq : (box27686_26_gram2334_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a185a19671957186217621974061a581938573a653765398439543914363529571537184a021a043a79783a27382735273a07375a154a1a471a371a051)) = box27686_26_gram2336_run0 := by decide +kernel

private def box27686_26_gram2336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2336_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586759783))).map Grid.toRows)
private def box27686_26_gram2336_run32 : Option (Grid 12) := box27686_26_gram2336_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2336_run32_eq : (box27686_26_gram2336_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586759783)) = box27686_26_gram2336_run32 := by decide +kernel

private theorem box27686_26_gram2336_run : box27686_26_gram2334_right.bind (run row27686Orientation.signs 38 0x86b996b898b6967586759783857387a185a19671957186217621974061a581938573a653765398439543914363529571537184a021a043a79783a27382735273a07375a154a1a471a371a051) = box27686_26_gram2336_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967586759783857387a185a19671957186217621974061a581938573a653765398439543914363529571537184a021a043a79783a27382735273a07375a154a1a471a371a051 box27686_26_gram2336_run0_eq (box27686_26_gram2336_run32_eq)

def box27686_26_gram2336 : Tree 12 := .close 38 0x86b996b898b6967586759783857387a185a19671957186217621974061a581938573a653765398439543914363529571537184a021a043a79783a27382735273a07375a154a1a471a371a051
private theorem box27686_26_gram2336_checked : box27686_26_gram2336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2334_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2336_run (by decide +kernel)

def box27686_26_gram2334 : Tree 12 := .split 23 0x6372b1837653b398984084a08493819321738073914387a14031327043a7819391436372a3715371437170313270 1 10 (123887935485335) box27686_26_gram2335 box27686_26_gram2336
private theorem box27686_26_gram2334_checked : box27686_26_gram2334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2333_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2334_run box27686_26_gram2334_left_eq box27686_26_gram2334_right_eq box27686_26_gram2335_checked box27686_26_gram2336_checked

private def box27686_26_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2333_right.bind (run row27686Orientation.signs 16 0x6372765363728193a2735273217391434031327043a7a073a371537132717031))).map Grid.toRows)
private def box27686_26_gram2337_run0 : Option (Grid 12) := box27686_26_gram2337_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2337_run0_eq : (box27686_26_gram2333_right.bind (run row27686Orientation.signs 16 0x6372765363728193a2735273217391434031327043a7a073a371537132717031)) = box27686_26_gram2337_run0 := by decide +kernel

private theorem box27686_26_gram2337_run : box27686_26_gram2333_right.bind (run row27686Orientation.signs 16 0x6372765363728193a2735273217391434031327043a7a073a371537132717031) = box27686_26_gram2337_run0 :=
  box27686_26_gram2337_run0_eq

private def box27686_26_gram2337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2337_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2337_left : Option (Grid 12) := box27686_26_gram2337_leftRows.map Grid.ofRows
private theorem box27686_26_gram2337_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2337_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2337_left := by decide +kernel

private def box27686_26_gram2337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2337_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2337_right : Option (Grid 12) := box27686_26_gram2337_rightRows.map Grid.ofRows
private theorem box27686_26_gram2337_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2337_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2337_right := by decide +kernel

private def box27686_26_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2337_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a185a19571857197417621984096b861a5849381939173a653765398436352862184a082a021a091749783827352738073615287a175a154a152a1a471a371a05121a0))).map Grid.toRows)
private def box27686_26_gram2338_run0 : Option (Grid 12) := box27686_26_gram2338_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2338_run0_eq : (box27686_26_gram2337_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a185a19571857197417621984096b861a5849381939173a653765398436352862184a082a021a091749783827352738073615287a175a154a152a1a471a371a05121a0)) = box27686_26_gram2338_run0 := by decide +kernel

private def box27686_26_gram2338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2338_run0.bind (run row27686Orientation.signs 8 0x98b69675867595749783857387a185a1))).map Grid.toRows)
private def box27686_26_gram2338_run32 : Option (Grid 12) := box27686_26_gram2338_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2338_run32_eq : (box27686_26_gram2338_run0.bind (run row27686Orientation.signs 8 0x98b69675867595749783857387a185a1)) = box27686_26_gram2338_run32 := by decide +kernel

private theorem box27686_26_gram2338_run : box27686_26_gram2337_left.bind (run row27686Orientation.signs 40 0x98b69675867595749783857387a185a19571857197417621984096b861a5849381939173a653765398436352862184a082a021a091749783827352738073615287a175a154a152a1a471a371a05121a0) = box27686_26_gram2338_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b69675867595749783857387a185a19571857197417621984096b861a5849381939173a653765398436352862184a082a021a091749783827352738073615287a175a154a152a1a471a371a05121a0 box27686_26_gram2338_run0_eq (box27686_26_gram2338_run32_eq)

def box27686_26_gram2338 : Tree 12 := .close 40 0x98b69675867595749783857387a185a19571857197417621984096b861a5849381939173a653765398436352862184a082a021a091749783827352738073615287a175a154a152a1a471a371a05121a0
private theorem box27686_26_gram2338_checked : box27686_26_gram2338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2337_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2338_run (by decide +kernel)

private def box27686_26_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2337_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a185a1862176219840974061a584938193a6537653954391439043635295715371403184a082a021a043a797838573a2735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2339_run0 : Option (Grid 12) := box27686_26_gram2339_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2339_run0_eq : (box27686_26_gram2337_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a185a1862176219840974061a584938193a6537653954391439043635295715371403184a082a021a043a797838573a2735273a073807387a175a154a1a471a371a051)) = box27686_26_gram2339_run0 := by decide +kernel

private def box27686_26_gram2339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2339_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967586759783857387a185a1))).map Grid.toRows)
private def box27686_26_gram2339_run32 : Option (Grid 12) := box27686_26_gram2339_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2339_run32_eq : (box27686_26_gram2339_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967586759783857387a185a1)) = box27686_26_gram2339_run32 := by decide +kernel

private theorem box27686_26_gram2339_run : box27686_26_gram2337_right.bind (run row27686Orientation.signs 41 0x86b996b898b6967586759783857387a185a1862176219840974061a584938193a6537653954391439043635295715371403184a082a021a043a797838573a2735273a073807387a175a154a1a471a371a051) = box27686_26_gram2339_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b6967586759783857387a185a1862176219840974061a584938193a6537653954391439043635295715371403184a082a021a043a797838573a2735273a073807387a175a154a1a471a371a051 box27686_26_gram2339_run0_eq (box27686_26_gram2339_run32_eq)

def box27686_26_gram2339 : Tree 12 := .close 41 0x86b996b898b6967586759783857387a185a1862176219840974061a584938193a6537653954391439043635295715371403184a082a021a043a797838573a2735273a073807387a175a154a1a471a371a051
private theorem box27686_26_gram2339_checked : box27686_26_gram2339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2337_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2339_run (by decide +kernel)

def box27686_26_gram2337 : Tree 12 := .split 16 0x6372765363728193a2735273217391434031327043a7a073a371537132717031 1 10 (123887935485335) box27686_26_gram2338 box27686_26_gram2339
private theorem box27686_26_gram2337_checked : box27686_26_gram2337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2333_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2337_run box27686_26_gram2337_left_eq box27686_26_gram2337_right_eq box27686_26_gram2338_checked box27686_26_gram2339_checked

def box27686_26_gram2333 : Tree 12 := .split 18 0x984084a080738493a051984084a787a3a0738073504375a154a1a471a371437132717031 3 7 (84961771122275) box27686_26_gram2334 box27686_26_gram2337
private theorem box27686_26_gram2333_checked : box27686_26_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2332_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2333_run box27686_26_gram2333_left_eq box27686_26_gram2333_right_eq box27686_26_gram2334_checked box27686_26_gram2337_checked

private def box27686_26_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2332_right.bind (run row27686Orientation.signs 8 0x403184a743a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram2340_run0 : Option (Grid 12) := box27686_26_gram2340_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2340_run0_eq : (box27686_26_gram2332_right.bind (run row27686Orientation.signs 8 0x403184a743a787a387a175a1a471a371)) = box27686_26_gram2340_run0 := by decide +kernel

private theorem box27686_26_gram2340_run : box27686_26_gram2332_right.bind (run row27686Orientation.signs 8 0x403184a743a787a387a175a1a471a371) = box27686_26_gram2340_run0 :=
  box27686_26_gram2340_run0_eq

private def box27686_26_gram2340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2340_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2340_left : Option (Grid 12) := box27686_26_gram2340_leftRows.map Grid.ofRows
private theorem box27686_26_gram2340_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2340_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2340_left := by decide +kernel

private def box27686_26_gram2340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2340_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2340_right : Option (Grid 12) := box27686_26_gram2340_rightRows.map Grid.ofRows
private theorem box27686_26_gram2340_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2340_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2340_right := by decide +kernel

private def box27686_26_gram2341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2340_left.bind (run row27686Orientation.signs 19 0x637281932173765391436372857184a03270984043a7a07380739043a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2341_run0 : Option (Grid 12) := box27686_26_gram2341_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2341_run0_eq : (box27686_26_gram2340_left.bind (run row27686Orientation.signs 19 0x637281932173765391436372857184a03270984043a7a07380739043a072a371537143717031)) = box27686_26_gram2341_run0 := by decide +kernel

private theorem box27686_26_gram2341_run : box27686_26_gram2340_left.bind (run row27686Orientation.signs 19 0x637281932173765391436372857184a03270984043a7a07380739043a072a371537143717031) = box27686_26_gram2341_run0 :=
  box27686_26_gram2341_run0_eq

private def box27686_26_gram2341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2341_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2341_left : Option (Grid 12) := box27686_26_gram2341_leftRows.map Grid.ofRows
private theorem box27686_26_gram2341_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2341_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2341_left := by decide +kernel

private def box27686_26_gram2341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2341_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2341_right : Option (Grid 12) := box27686_26_gram2341_rightRows.map Grid.ofRows
private theorem box27686_26_gram2341_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2341_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2341_right := by decide +kernel

private def box27686_26_gram2342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2341_left.bind (run row27686Orientation.signs 32 0x862186b996b89675867561759783827387a185a196719571973186217621984061a5849381938273a653765391439043635253714031984043a75273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_26_gram2342_run0 : Option (Grid 12) := box27686_26_gram2342_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2342_run0_eq : (box27686_26_gram2341_left.bind (run row27686Orientation.signs 32 0x862186b996b89675867561759783827387a185a196719571973186217621984061a5849381938273a653765391439043635253714031984043a75273807387a175a184a1a471a371)) = box27686_26_gram2342_run0 := by decide +kernel

private def box27686_26_gram2342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2342_run0.bind (run row27686Orientation.signs 4 0x862186b996b89675))).map Grid.toRows)
private def box27686_26_gram2342_run32 : Option (Grid 12) := box27686_26_gram2342_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2342_run32_eq : (box27686_26_gram2342_run0.bind (run row27686Orientation.signs 4 0x862186b996b89675)) = box27686_26_gram2342_run32 := by decide +kernel

private theorem box27686_26_gram2342_run : box27686_26_gram2341_left.bind (run row27686Orientation.signs 36 0x862186b996b89675867561759783827387a185a196719571973186217621984061a5849381938273a653765391439043635253714031984043a75273807387a175a184a1a471a371) = box27686_26_gram2342_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b89675867561759783827387a185a196719571973186217621984061a5849381938273a653765391439043635253714031984043a75273807387a175a184a1a471a371 box27686_26_gram2342_run0_eq (box27686_26_gram2342_run32_eq)

def box27686_26_gram2342 : Tree 12 := .close 36 0x862186b996b89675867561759783827387a185a196719571973186217621984061a5849381938273a653765391439043635253714031984043a75273807387a175a184a1a471a371
private theorem box27686_26_gram2342_checked : box27686_26_gram2342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2341_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2342_run (by decide +kernel)

private def box27686_26_gram2343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2341_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617598a397838273984387a1967195719541973186217621a94061a5849381938273a65376539143904363525371403132a043a75273a07387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2343_run0 : Option (Grid 12) := box27686_26_gram2343_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2343_run0_eq : (box27686_26_gram2341_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617598a397838273984387a1967195719541973186217621a94061a5849381938273a65376539143904363525371403132a043a75273a07387a175a184a154a182a1a471a371)) = box27686_26_gram2343_run0 := by decide +kernel

private def box27686_26_gram2343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2343_run0.bind (run row27686Orientation.signs 7 0x826186b996b89675617598a39783))).map Grid.toRows)
private def box27686_26_gram2343_run32 : Option (Grid 12) := box27686_26_gram2343_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2343_run32_eq : (box27686_26_gram2343_run0.bind (run row27686Orientation.signs 7 0x826186b996b89675617598a39783)) = box27686_26_gram2343_run32 := by decide +kernel

private theorem box27686_26_gram2343_run : box27686_26_gram2341_right.bind (run row27686Orientation.signs 39 0x826186b996b89675617598a397838273984387a1967195719541973186217621a94061a5849381938273a65376539143904363525371403132a043a75273a07387a175a184a154a182a1a471a371) = box27686_26_gram2343_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b89675617598a397838273984387a1967195719541973186217621a94061a5849381938273a65376539143904363525371403132a043a75273a07387a175a184a154a182a1a471a371 box27686_26_gram2343_run0_eq (box27686_26_gram2343_run32_eq)

def box27686_26_gram2343 : Tree 12 := .close 39 0x826186b996b89675617598a397838273984387a1967195719541973186217621a94061a5849381938273a65376539143904363525371403132a043a75273a07387a175a184a154a182a1a471a371
private theorem box27686_26_gram2343_checked : box27686_26_gram2343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2341_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2343_run (by decide +kernel)

def box27686_26_gram2341 : Tree 12 := .split 19 0x637281932173765391436372857184a03270984043a7a07380739043a072a371537143717031 1 10 (123887935485335) box27686_26_gram2342 box27686_26_gram2343
private theorem box27686_26_gram2341_checked : box27686_26_gram2341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2340_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2341_run box27686_26_gram2341_left_eq box27686_26_gram2341_right_eq box27686_26_gram2342_checked box27686_26_gram2343_checked

private def box27686_26_gram2344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2340_right.bind (run row27686Orientation.signs 22 0x63727653637276536372849381932173765391436372403132a03270984043a7a0738073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram2344_run0 : Option (Grid 12) := box27686_26_gram2344_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2344_run0_eq : (box27686_26_gram2340_right.bind (run row27686Orientation.signs 22 0x63727653637276536372849381932173765391436372403132a03270984043a7a0738073a072a37153717031)) = box27686_26_gram2344_run0 := by decide +kernel

private theorem box27686_26_gram2344_run : box27686_26_gram2340_right.bind (run row27686Orientation.signs 22 0x63727653637276536372849381932173765391436372403132a03270984043a7a0738073a072a37153717031) = box27686_26_gram2344_run0 :=
  box27686_26_gram2344_run0_eq

private def box27686_26_gram2344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2344_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2344_left : Option (Grid 12) := box27686_26_gram2344_leftRows.map Grid.ofRows
private theorem box27686_26_gram2344_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2344_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2344_left := by decide +kernel

private def box27686_26_gram2344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2344_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2344_right : Option (Grid 12) := box27686_26_gram2344_rightRows.map Grid.ofRows
private theorem box27686_26_gram2344_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2344_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2344_right := by decide +kernel

private def box27686_26_gram2345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2344_left.bind (run row27686Orientation.signs 32 0x409898b6967595718621762184a096b861a597838273807387a195419731a621862121a0984061a584938193a2738273a6539143904363525371403184a032a0984043a75273a0738073765387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2345_run0 : Option (Grid 12) := box27686_26_gram2345_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2345_run0_eq : (box27686_26_gram2344_left.bind (run row27686Orientation.signs 32 0x409898b6967595718621762184a096b861a597838273807387a195419731a621862121a0984061a584938193a2738273a6539143904363525371403184a032a0984043a75273a0738073765387a175a154a182a1a471a371)) = box27686_26_gram2345_run0 := by decide +kernel

private def box27686_26_gram2345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2345_run0.bind (run row27686Orientation.signs 12 0x409898b6967595718621762184a096b861a5978382738073))).map Grid.toRows)
private def box27686_26_gram2345_run32 : Option (Grid 12) := box27686_26_gram2345_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2345_run32_eq : (box27686_26_gram2345_run0.bind (run row27686Orientation.signs 12 0x409898b6967595718621762184a096b861a5978382738073)) = box27686_26_gram2345_run32 := by decide +kernel

private theorem box27686_26_gram2345_run : box27686_26_gram2344_left.bind (run row27686Orientation.signs 44 0x409898b6967595718621762184a096b861a597838273807387a195419731a621862121a0984061a584938193a2738273a6539143904363525371403184a032a0984043a75273a0738073765387a175a154a182a1a471a371) = box27686_26_gram2345_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b6967595718621762184a096b861a597838273807387a195419731a621862121a0984061a584938193a2738273a6539143904363525371403184a032a0984043a75273a0738073765387a175a154a182a1a471a371 box27686_26_gram2345_run0_eq (box27686_26_gram2345_run32_eq)

def box27686_26_gram2345 : Tree 12 := .close 44 0x409898b6967595718621762184a096b861a597838273807387a195419731a621862121a0984061a584938193a2738273a6539143904363525371403184a032a0984043a75273a0738073765387a175a154a182a1a471a371
private theorem box27686_26_gram2345_checked : box27686_26_gram2345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2344_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2345_run (by decide +kernel)

private def box27686_26_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2344_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617598a39783827387a1957197418621762121a0a94061a58193a2738273a653765398439143904363525371403184a043a732a787a35273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2346_run0 : Option (Grid 12) := box27686_26_gram2346_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2346_run0_eq : (box27686_26_gram2344_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617598a39783827387a1957197418621762121a0a94061a58193a2738273a653765398439143904363525371403184a043a732a787a35273a07375a182a1a471a371)) = box27686_26_gram2346_run0 := by decide +kernel

private def box27686_26_gram2346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2346_run0.bind (run row27686Orientation.signs 5 0x826186b996b896756175))).map Grid.toRows)
private def box27686_26_gram2346_run32 : Option (Grid 12) := box27686_26_gram2346_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2346_run32_eq : (box27686_26_gram2346_run0.bind (run row27686Orientation.signs 5 0x826186b996b896756175)) = box27686_26_gram2346_run32 := by decide +kernel

private theorem box27686_26_gram2346_run : box27686_26_gram2344_right.bind (run row27686Orientation.signs 37 0x826186b996b89675617598a39783827387a1957197418621762121a0a94061a58193a2738273a653765398439143904363525371403184a043a732a787a35273a07375a182a1a471a371) = box27686_26_gram2346_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b89675617598a39783827387a1957197418621762121a0a94061a58193a2738273a653765398439143904363525371403184a043a732a787a35273a07375a182a1a471a371 box27686_26_gram2346_run0_eq (box27686_26_gram2346_run32_eq)

def box27686_26_gram2346 : Tree 12 := .close 37 0x826186b996b89675617598a39783827387a1957197418621762121a0a94061a58193a2738273a653765398439143904363525371403184a043a732a787a35273a07375a182a1a471a371
private theorem box27686_26_gram2346_checked : box27686_26_gram2346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2344_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2346_run (by decide +kernel)

def box27686_26_gram2344 : Tree 12 := .split 22 0x63727653637276536372849381932173765391436372403132a03270984043a7a0738073a072a37153717031 1 10 (123887935485335) box27686_26_gram2345 box27686_26_gram2346
private theorem box27686_26_gram2344_checked : box27686_26_gram2344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2340_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2344_run box27686_26_gram2344_left_eq box27686_26_gram2344_right_eq box27686_26_gram2345_checked box27686_26_gram2346_checked

def box27686_26_gram2340 : Tree 12 := .split 8 0x403184a743a787a387a175a1a471a371 3 7 (84961771122275) box27686_26_gram2341 box27686_26_gram2344
private theorem box27686_26_gram2340_checked : box27686_26_gram2340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2332_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2340_run box27686_26_gram2340_left_eq box27686_26_gram2340_right_eq box27686_26_gram2341_checked box27686_26_gram2344_checked

def box27686_26_gram2332 : Tree 12 := .split 0 0x0 1 7 (-61474421511911) box27686_26_gram2333 box27686_26_gram2340
private theorem box27686_26_gram2332_checked : box27686_26_gram2332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2331_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2332_run box27686_26_gram2332_left_eq box27686_26_gram2332_right_eq box27686_26_gram2333_checked box27686_26_gram2340_checked

private def box27686_26_gram2347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2331_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_26_gram2347_run0 : Option (Grid 12) := box27686_26_gram2347_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2347_run0_eq : (box27686_26_gram2331_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_26_gram2347_run0 := by decide +kernel

private theorem box27686_26_gram2347_run : box27686_26_gram2331_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_26_gram2347_run0 :=
  box27686_26_gram2347_run0_eq

private def box27686_26_gram2347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2347_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2347_left : Option (Grid 12) := box27686_26_gram2347_leftRows.map Grid.ofRows
private theorem box27686_26_gram2347_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2347_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2347_left := by decide +kernel

private def box27686_26_gram2347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2347_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2347_right : Option (Grid 12) := box27686_26_gram2347_rightRows.map Grid.ofRows
private theorem box27686_26_gram2347_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2347_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2347_right := by decide +kernel

private def box27686_26_gram2348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2347_left.bind (run row27686Orientation.signs 10 0xa051403143a7507375a1a471a371637132717031))).map Grid.toRows)
private def box27686_26_gram2348_run0 : Option (Grid 12) := box27686_26_gram2348_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2348_run0_eq : (box27686_26_gram2347_left.bind (run row27686Orientation.signs 10 0xa051403143a7507375a1a471a371637132717031)) = box27686_26_gram2348_run0 := by decide +kernel

private theorem box27686_26_gram2348_run : box27686_26_gram2347_left.bind (run row27686Orientation.signs 10 0xa051403143a7507375a1a471a371637132717031) = box27686_26_gram2348_run0 :=
  box27686_26_gram2348_run0_eq

private def box27686_26_gram2348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2348_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2348_left : Option (Grid 12) := box27686_26_gram2348_leftRows.map Grid.ofRows
private theorem box27686_26_gram2348_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2348_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2348_left := by decide +kernel

private def box27686_26_gram2348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2348_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2348_right : Option (Grid 12) := box27686_26_gram2348_rightRows.map Grid.ofRows
private theorem box27686_26_gram2348_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2348_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2348_right := by decide +kernel

private def box27686_26_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2348_left.bind (run row27686Orientation.signs 22 0x8193914390436372503140313270984084a743a787a380a32173a073765390436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2349_run0 : Option (Grid 12) := box27686_26_gram2349_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2349_run0_eq : (box27686_26_gram2348_left.bind (run row27686Orientation.signs 22 0x8193914390436372503140313270984084a743a787a380a32173a073765390436372a3715371437170313270)) = box27686_26_gram2349_run0 := by decide +kernel

private theorem box27686_26_gram2349_run : box27686_26_gram2348_left.bind (run row27686Orientation.signs 22 0x8193914390436372503140313270984084a743a787a380a32173a073765390436372a3715371437170313270) = box27686_26_gram2349_run0 :=
  box27686_26_gram2349_run0_eq

private def box27686_26_gram2349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2349_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2349_left : Option (Grid 12) := box27686_26_gram2349_leftRows.map Grid.ofRows
private theorem box27686_26_gram2349_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2349_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2349_left := by decide +kernel

private def box27686_26_gram2349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2349_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2349_right : Option (Grid 12) := box27686_26_gram2349_rightRows.map Grid.ofRows
private theorem box27686_26_gram2349_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2349_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2349_right := by decide +kernel

private def box27686_26_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2349_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6967561759783b18387a195718741862176219840974086b9b39861a596a3849381939783a653765398439143904363525371403184a021a0a94043a7a675a27382735273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2350_run0 : Option (Grid 12) := box27686_26_gram2350_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2350_run0_eq : (box27686_26_gram2349_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6967561759783b18387a195718741862176219840974086b9b39861a596a3849381939783a653765398439143904363525371403184a021a0a94043a7a675a27382735273807387a175a1a471a371a051)) = box27686_26_gram2350_run0 := by decide +kernel

private def box27686_26_gram2350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2350_run0.bind (run row27686Orientation.signs 11 0x61b8b19898b6967561759783b18387a1957187418621))).map Grid.toRows)
private def box27686_26_gram2350_run32 : Option (Grid 12) := box27686_26_gram2350_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2350_run32_eq : (box27686_26_gram2350_run0.bind (run row27686Orientation.signs 11 0x61b8b19898b6967561759783b18387a1957187418621)) = box27686_26_gram2350_run32 := by decide +kernel

private theorem box27686_26_gram2350_run : box27686_26_gram2349_left.bind (run row27686Orientation.signs 43 0x61b8b19898b6967561759783b18387a195718741862176219840974086b9b39861a596a3849381939783a653765398439143904363525371403184a021a0a94043a7a675a27382735273807387a175a1a471a371a051) = box27686_26_gram2350_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61b8b19898b6967561759783b18387a195718741862176219840974086b9b39861a596a3849381939783a653765398439143904363525371403184a021a0a94043a7a675a27382735273807387a175a1a471a371a051 box27686_26_gram2350_run0_eq (box27686_26_gram2350_run32_eq)

def box27686_26_gram2350 : Tree 12 := .close 43 0x61b8b19898b6967561759783b18387a195718741862176219840974086b9b39861a596a3849381939783a653765398439143904363525371403184a021a0a94043a7a675a27382735273807387a175a1a471a371a051
private theorem box27686_26_gram2350_checked : box27686_26_gram2350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2349_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2350_run (by decide +kernel)

private def box27686_26_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2349_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a732a75273807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2351_run0 : Option (Grid 12) := box27686_26_gram2351_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2351_run0_eq : (box27686_26_gram2349_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a732a75273807387a175a182a1a471a371a051)) = box27686_26_gram2351_run0 := by decide +kernel

private def box27686_26_gram2351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2351_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_26_gram2351_run32 : Option (Grid 12) := box27686_26_gram2351_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2351_run32_eq : (box27686_26_gram2351_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_26_gram2351_run32 := by decide +kernel

private theorem box27686_26_gram2351_run : box27686_26_gram2349_right.bind (run row27686Orientation.signs 33 0x86b996b898b696759783984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a732a75273807387a175a182a1a471a371a051) = box27686_26_gram2351_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b696759783984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a732a75273807387a175a182a1a471a371a051 box27686_26_gram2351_run0_eq (box27686_26_gram2351_run32_eq)

def box27686_26_gram2351 : Tree 12 := .close 33 0x86b996b898b696759783984387a184a1957197418621762184a021a061a58193a2738273a653765391436352537143a732a75273807387a175a182a1a471a371a051
private theorem box27686_26_gram2351_checked : box27686_26_gram2351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2349_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2351_run (by decide +kernel)

def box27686_26_gram2349 : Tree 12 := .split 22 0x8193914390436372503140313270984084a743a787a380a32173a073765390436372a3715371437170313270 1 10 (135206246471571) box27686_26_gram2350 box27686_26_gram2351
private theorem box27686_26_gram2349_checked : box27686_26_gram2349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2348_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2349_run box27686_26_gram2349_left_eq box27686_26_gram2349_right_eq box27686_26_gram2350_checked box27686_26_gram2351_checked

private def box27686_26_gram2352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2348_right.bind (run row27686Orientation.signs 20 0x637281937653914390436372503140313270984084a743a787a380a32173a073a371537132717031))).map Grid.toRows)
private def box27686_26_gram2352_run0 : Option (Grid 12) := box27686_26_gram2352_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2352_run0_eq : (box27686_26_gram2348_right.bind (run row27686Orientation.signs 20 0x637281937653914390436372503140313270984084a743a787a380a32173a073a371537132717031)) = box27686_26_gram2352_run0 := by decide +kernel

private theorem box27686_26_gram2352_run : box27686_26_gram2348_right.bind (run row27686Orientation.signs 20 0x637281937653914390436372503140313270984084a743a787a380a32173a073a371537132717031) = box27686_26_gram2352_run0 :=
  box27686_26_gram2352_run0_eq

private def box27686_26_gram2352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2352_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2352_left : Option (Grid 12) := box27686_26_gram2352_leftRows.map Grid.ofRows
private theorem box27686_26_gram2352_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2352_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2352_left := by decide +kernel

private def box27686_26_gram2352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2352_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2352_right : Option (Grid 12) := box27686_26_gram2352_rightRows.map Grid.ofRows
private theorem box27686_26_gram2352_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2352_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2352_right := by decide +kernel

private def box27686_26_gram2353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2352_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1957186217621974086b961a596a38193a653765398439543914363529571537184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2353_run0 : Option (Grid 12) := box27686_26_gram2353_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2353_run0_eq : (box27686_26_gram2352_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1957186217621974086b961a596a38193a653765398439543914363529571537184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051)) = box27686_26_gram2353_run0 := by decide +kernel

private def box27686_26_gram2353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2353_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978387a19571))).map Grid.toRows)
private def box27686_26_gram2353_run32 : Option (Grid 12) := box27686_26_gram2353_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2353_run32_eq : (box27686_26_gram2353_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978387a19571)) = box27686_26_gram2353_run32 := by decide +kernel

private theorem box27686_26_gram2353_run : box27686_26_gram2352_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696756375978387a1957186217621974086b961a596a38193a653765398439543914363529571537184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051) = box27686_26_gram2353_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696756375978387a1957186217621974086b961a596a38193a653765398439543914363529571537184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051 box27686_26_gram2353_run0_eq (box27686_26_gram2353_run32_eq)

def box27686_26_gram2353 : Tree 12 := .close 41 0x63b996b8b39898b696756375978387a1957186217621974086b961a596a38193a653765398439543914363529571537184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051
private theorem box27686_26_gram2353_checked : box27686_26_gram2353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2352_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2353_run (by decide +kernel)

private def box27686_26_gram2354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2352_right.bind (run row27686Orientation.signs 32 0x8621213086b996b832a7967561758273984387a1957197418621762184a082a021a0327061a58193a273a6537653914363525371705143a75273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2354_run0 : Option (Grid 12) := box27686_26_gram2354_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2354_run0_eq : (box27686_26_gram2352_right.bind (run row27686Orientation.signs 32 0x8621213086b996b832a7967561758273984387a1957197418621762184a082a021a0327061a58193a273a6537653914363525371705143a75273a073807387a175a1a471a371a051)) = box27686_26_gram2354_run0 := by decide +kernel

private def box27686_26_gram2354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2354_run0.bind (run row27686Orientation.signs 4 0x8621213086b996b8))).map Grid.toRows)
private def box27686_26_gram2354_run32 : Option (Grid 12) := box27686_26_gram2354_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2354_run32_eq : (box27686_26_gram2354_run0.bind (run row27686Orientation.signs 4 0x8621213086b996b8)) = box27686_26_gram2354_run32 := by decide +kernel

private theorem box27686_26_gram2354_run : box27686_26_gram2352_right.bind (run row27686Orientation.signs 36 0x8621213086b996b832a7967561758273984387a1957197418621762184a082a021a0327061a58193a273a6537653914363525371705143a75273a073807387a175a1a471a371a051) = box27686_26_gram2354_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8621213086b996b832a7967561758273984387a1957197418621762184a082a021a0327061a58193a273a6537653914363525371705143a75273a073807387a175a1a471a371a051 box27686_26_gram2354_run0_eq (box27686_26_gram2354_run32_eq)

def box27686_26_gram2354 : Tree 12 := .close 36 0x8621213086b996b832a7967561758273984387a1957197418621762184a082a021a0327061a58193a273a6537653914363525371705143a75273a073807387a175a1a471a371a051
private theorem box27686_26_gram2354_checked : box27686_26_gram2354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2352_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2354_run (by decide +kernel)

def box27686_26_gram2352 : Tree 12 := .split 20 0x637281937653914390436372503140313270984084a743a787a380a32173a073a371537132717031 1 10 (135206246471571) box27686_26_gram2353 box27686_26_gram2354
private theorem box27686_26_gram2352_checked : box27686_26_gram2352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2348_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2352_run box27686_26_gram2352_left_eq box27686_26_gram2352_right_eq box27686_26_gram2353_checked box27686_26_gram2354_checked

def box27686_26_gram2348 : Tree 12 := .split 10 0xa051403143a7507375a1a471a371637132717031 3 7 (84961771122275) box27686_26_gram2349 box27686_26_gram2352
private theorem box27686_26_gram2348_checked : box27686_26_gram2348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2347_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2348_run box27686_26_gram2348_left_eq box27686_26_gram2348_right_eq box27686_26_gram2349_checked box27686_26_gram2352_checked

private def box27686_26_gram2355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2347_right.bind (run row27686Orientation.signs 6 0x5471a07375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2355_run0 : Option (Grid 12) := box27686_26_gram2355_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2355_run0_eq : (box27686_26_gram2347_right.bind (run row27686Orientation.signs 6 0x5471a07375a1a471a3717031)) = box27686_26_gram2355_run0 := by decide +kernel

private theorem box27686_26_gram2355_run : box27686_26_gram2347_right.bind (run row27686Orientation.signs 6 0x5471a07375a1a471a3717031) = box27686_26_gram2355_run0 :=
  box27686_26_gram2355_run0_eq

private def box27686_26_gram2355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2355_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2355_left : Option (Grid 12) := box27686_26_gram2355_leftRows.map Grid.ofRows
private theorem box27686_26_gram2355_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2355_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2355_left := by decide +kernel

private def box27686_26_gram2355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2355_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2355_right : Option (Grid 12) := box27686_26_gram2355_rightRows.map Grid.ofRows
private theorem box27686_26_gram2355_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2355_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2355_right := by decide +kernel

private def box27686_26_gram2356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2355_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471a62184a061a584938193a653765363529571973198a0a940a27382735273217380739143904363724031327043a732a787a376536372a072a371537170313270))).map Grid.toRows)
private def box27686_26_gram2356_run0 : Option (Grid 12) := box27686_26_gram2356_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2356_run0_eq : (box27686_26_gram2355_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471a62184a061a584938193a653765363529571973198a0a940a27382735273217380739143904363724031327043a732a787a376536372a072a371537170313270)) = box27686_26_gram2356_run0 := by decide +kernel

private def box27686_26_gram2356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2356_run0.bind (run row27686Orientation.signs 20 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471))).map Grid.toRows)
private def box27686_26_gram2356_run32 : Option (Grid 12) := box27686_26_gram2356_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2356_run32_eq : (box27686_26_gram2356_run0.bind (run row27686Orientation.signs 20 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471)) = box27686_26_gram2356_run32 := by decide +kernel

private theorem box27686_26_gram2356_run : box27686_26_gram2355_left.bind (run row27686Orientation.signs 52 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471a62184a061a584938193a653765363529571973198a0a940a27382735273217380739143904363724031327043a732a787a376536372a072a371537170313270) = box27686_26_gram2356_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471a62184a061a584938193a653765363529571973198a0a940a27382735273217380739143904363724031327043a732a787a376536372a072a371537170313270 box27686_26_gram2356_run0_eq (box27686_26_gram2356_run32_eq)

def box27686_26_gram2356 : Tree 12 := .close 52 0x70627681608186b996b898b6617596718621762186b9967561759671762161a5a621984061a58471a62184a061a584938193a653765363529571973198a0a940a27382735273217380739143904363724031327043a732a787a376536372a072a371537170313270
private theorem box27686_26_gram2356_checked : box27686_26_gram2356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2355_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2356_run (by decide +kernel)

private def box27686_26_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2355_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571973198a084a0a940974021308493a273827352738073954391439043637295714031327043a732a787a3a073765391436372a072a37153714371973170313270))).map Grid.toRows)
private def box27686_26_gram2357_run0 : Option (Grid 12) := box27686_26_gram2357_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2357_run0_eq : (box27686_26_gram2355_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571973198a084a0a940974021308493a273827352738073954391439043637295714031327043a732a787a3a073765391436372a072a37153714371973170313270)) = box27686_26_gram2357_run0 := by decide +kernel

private def box27686_26_gram2357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2357_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571))).map Grid.toRows)
private def box27686_26_gram2357_run32 : Option (Grid 12) := box27686_26_gram2357_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2357_run32_eq : (box27686_26_gram2357_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571)) = box27686_26_gram2357_run32 := by decide +kernel

private theorem box27686_26_gram2357_run : box27686_26_gram2355_right.bind (run row27686Orientation.signs 52 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571973198a084a0a940974021308493a273827352738073954391439043637295714031327043a732a787a3a073765391436372a072a37153714371973170313270) = box27686_26_gram2357_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571973198a084a0a940974021308493a273827352738073954391439043637295714031327043a732a787a3a073765391436372a072a37153714371973170313270 box27686_26_gram2357_run0_eq (box27686_26_gram2357_run32_eq)

def box27686_26_gram2357 : Tree 12 := .close 52 0x86b996b898b696718621762186b9967561757621984061a5a62161a584938193a653765363529571973198a084a0a940974021308493a273827352738073954391439043637295714031327043a732a787a3a073765391436372a072a37153714371973170313270
private theorem box27686_26_gram2357_checked : box27686_26_gram2357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2355_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2357_run (by decide +kernel)

def box27686_26_gram2355 : Tree 12 := .split 6 0x5471a07375a1a471a3717031 3 7 (84961771122275) box27686_26_gram2356 box27686_26_gram2357
private theorem box27686_26_gram2355_checked : box27686_26_gram2355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2347_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2355_run box27686_26_gram2355_left_eq box27686_26_gram2355_right_eq box27686_26_gram2356_checked box27686_26_gram2357_checked

def box27686_26_gram2347 : Tree 12 := .split 1 0x82a1 1 7 (-61474421511911) box27686_26_gram2348 box27686_26_gram2355
private theorem box27686_26_gram2347_checked : box27686_26_gram2347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2331_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2347_run box27686_26_gram2347_left_eq box27686_26_gram2347_right_eq box27686_26_gram2348_checked box27686_26_gram2355_checked

def box27686_26_gram2331 : Tree 12 := .split 2 0x95419173 1 10 (129547090978453) box27686_26_gram2332 box27686_26_gram2347
theorem box27686_26_gram2331_checked : box27686_26_gram2331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2311_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2331_run box27686_26_gram2331_left_eq box27686_26_gram2331_right_eq box27686_26_gram2332_checked box27686_26_gram2347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
