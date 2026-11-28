module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2431_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_27_gram2432_run0 : Option (Grid 12) := box27686_27_gram2432_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2432_run0_eq : (box27686_27_gram2431_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram2432_run0 := by decide +kernel

private theorem box27686_27_gram2432_run : box27686_27_gram2431_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram2432_run0 :=
  box27686_27_gram2432_run0_eq

private def box27686_27_gram2432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2432_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2432_left : Option (Grid 12) := box27686_27_gram2432_leftRows.map Grid.ofRows
private theorem box27686_27_gram2432_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2432_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2432_left := by decide +kernel

private def box27686_27_gram2432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2432_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2432_right : Option (Grid 12) := box27686_27_gram2432_rightRows.map Grid.ofRows
private theorem box27686_27_gram2432_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2432_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2432_right := by decide +kernel

private theorem box27686_27_gram2433_run : box27686_27_gram2432_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2432_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2432_left

private def box27686_27_gram2433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2432_left 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2433_left : Option (Grid 12) := box27686_27_gram2433_leftRows.map Grid.ofRows
private theorem box27686_27_gram2433_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2432_left 0 0 1 7 (-61789466856046) false = box27686_27_gram2433_left := by decide +kernel

private def box27686_27_gram2433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2432_left 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2433_right : Option (Grid 12) := box27686_27_gram2433_rightRows.map Grid.ofRows
private theorem box27686_27_gram2433_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2432_left 0 0 1 7 (-61789466856046) true = box27686_27_gram2433_right := by decide +kernel

private def box27686_27_gram2434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2433_left.bind (run row27686Orientation.signs 12 0x84a08073a051973184a787a3a073507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2434_run0 : Option (Grid 12) := box27686_27_gram2434_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2434_run0_eq : (box27686_27_gram2433_left.bind (run row27686Orientation.signs 12 0x84a08073a051973184a787a3a073507375a1a471a3717031)) = box27686_27_gram2434_run0 := by decide +kernel

private theorem box27686_27_gram2434_run : box27686_27_gram2433_left.bind (run row27686Orientation.signs 12 0x84a08073a051973184a787a3a073507375a1a471a3717031) = box27686_27_gram2434_run0 :=
  box27686_27_gram2434_run0_eq

private def box27686_27_gram2434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2434_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2434_left : Option (Grid 12) := box27686_27_gram2434_leftRows.map Grid.ofRows
private theorem box27686_27_gram2434_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2434_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2434_left := by decide +kernel

private def box27686_27_gram2434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2434_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2434_right : Option (Grid 12) := box27686_27_gram2434_rightRows.map Grid.ofRows
private theorem box27686_27_gram2434_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2434_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2434_right := by decide +kernel

private def box27686_27_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2434_left.bind (run row27686Orientation.signs 24 0x819398406352847181936372a94098409740527321738073765363724031327087a3765391436372a371537143717031))).map Grid.toRows)
private def box27686_27_gram2435_run0 : Option (Grid 12) := box27686_27_gram2435_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2435_run0_eq : (box27686_27_gram2434_left.bind (run row27686Orientation.signs 24 0x819398406352847181936372a94098409740527321738073765363724031327087a3765391436372a371537143717031)) = box27686_27_gram2435_run0 := by decide +kernel

private theorem box27686_27_gram2435_run : box27686_27_gram2434_left.bind (run row27686Orientation.signs 24 0x819398406352847181936372a94098409740527321738073765363724031327087a3765391436372a371537143717031) = box27686_27_gram2435_run0 :=
  box27686_27_gram2435_run0_eq

private def box27686_27_gram2435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2435_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2435_left : Option (Grid 12) := box27686_27_gram2435_leftRows.map Grid.ofRows
private theorem box27686_27_gram2435_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2435_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2435_left := by decide +kernel

private def box27686_27_gram2435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2435_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2435_right : Option (Grid 12) := box27686_27_gram2435_rightRows.map Grid.ofRows
private theorem box27686_27_gram2435_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2435_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2435_right := by decide +kernel

private def box27686_27_gram2436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2435_left.bind (run row27686Orientation.signs 32 0x98b696758675957497839873857387a185a154a19671957185718741762196b861a5849381939173a6537692635253719731862192a032a061a5917492a3a9839783a27382735273a073a653984387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2436_run0 : Option (Grid 12) := box27686_27_gram2436_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2436_run0_eq : (box27686_27_gram2435_left.bind (run row27686Orientation.signs 32 0x98b696758675957497839873857387a185a154a19671957185718741762196b861a5849381939173a6537692635253719731862192a032a061a5917492a3a9839783a27382735273a073a653984387a175a184a182a1a471a371)) = box27686_27_gram2436_run0 := by decide +kernel

private def box27686_27_gram2436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2436_run0.bind (run row27686Orientation.signs 13 0x98b696758675957497839873857387a185a154a1967195718571))).map Grid.toRows)
private def box27686_27_gram2436_run32 : Option (Grid 12) := box27686_27_gram2436_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2436_run32_eq : (box27686_27_gram2436_run0.bind (run row27686Orientation.signs 13 0x98b696758675957497839873857387a185a154a1967195718571)) = box27686_27_gram2436_run32 := by decide +kernel

private theorem box27686_27_gram2436_run : box27686_27_gram2435_left.bind (run row27686Orientation.signs 45 0x98b696758675957497839873857387a185a154a19671957185718741762196b861a5849381939173a6537692635253719731862192a032a061a5917492a3a9839783a27382735273a073a653984387a175a184a182a1a471a371) = box27686_27_gram2436_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696758675957497839873857387a185a154a19671957185718741762196b861a5849381939173a6537692635253719731862192a032a061a5917492a3a9839783a27382735273a073a653984387a175a184a182a1a471a371 box27686_27_gram2436_run0_eq (box27686_27_gram2436_run32_eq)

def box27686_27_gram2436 : Tree 12 := .close 45 0x98b696758675957497839873857387a185a154a19671957185718741762196b861a5849381939173a6537692635253719731862192a032a061a5917492a3a9839783a27382735273a073a653984387a175a184a182a1a471a371
private theorem box27686_27_gram2436_checked : box27686_27_gram2436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2435_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2436_run (by decide +kernel)

private def box27686_27_gram2437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2435_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b8617587a1967186217621974061a598a381938073a6539143769263525371403192a032a0a94043a792a3a9839783a27382735273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2437_run0 : Option (Grid 12) := box27686_27_gram2437_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2437_run0_eq : (box27686_27_gram2435_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b8617587a1967186217621974061a598a381938073a6539143769263525371403192a032a0a94043a792a3a9839783a27382735273a07387a175a182a1a471a371a051)) = box27686_27_gram2437_run0 := by decide +kernel

private def box27686_27_gram2437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2437_run0.bind (run row27686Orientation.signs 9 0x60828072607276816081826186b996b86175))).map Grid.toRows)
private def box27686_27_gram2437_run32 : Option (Grid 12) := box27686_27_gram2437_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2437_run32_eq : (box27686_27_gram2437_run0.bind (run row27686Orientation.signs 9 0x60828072607276816081826186b996b86175)) = box27686_27_gram2437_run32 := by decide +kernel

private theorem box27686_27_gram2437_run : box27686_27_gram2435_right.bind (run row27686Orientation.signs 41 0x60828072607276816081826186b996b8617587a1967186217621974061a598a381938073a6539143769263525371403192a032a0a94043a792a3a9839783a27382735273a07387a175a182a1a471a371a051) = box27686_27_gram2437_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x60828072607276816081826186b996b8617587a1967186217621974061a598a381938073a6539143769263525371403192a032a0a94043a792a3a9839783a27382735273a07387a175a182a1a471a371a051 box27686_27_gram2437_run0_eq (box27686_27_gram2437_run32_eq)

def box27686_27_gram2437 : Tree 12 := .close 41 0x60828072607276816081826186b996b8617587a1967186217621974061a598a381938073a6539143769263525371403192a032a0a94043a792a3a9839783a27382735273a07387a175a182a1a471a371a051
private theorem box27686_27_gram2437_checked : box27686_27_gram2437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2435_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2437_run (by decide +kernel)

def box27686_27_gram2435 : Tree 12 := .split 24 0x819398406352847181936372a94098409740527321738073765363724031327087a3765391436372a371537143717031 1 10 (124242844696180) box27686_27_gram2436 box27686_27_gram2437
private theorem box27686_27_gram2435_checked : box27686_27_gram2435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2434_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2435_run box27686_27_gram2435_left_eq box27686_27_gram2435_right_eq box27686_27_gram2436_checked box27686_27_gram2437_checked

private def box27686_27_gram2438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2434_right.bind (run row27686Orientation.signs 17 0x63728193984021737653403184a032a03270a073807391436372a371537143717031))).map Grid.toRows)
private def box27686_27_gram2438_run0 : Option (Grid 12) := box27686_27_gram2438_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2438_run0_eq : (box27686_27_gram2434_right.bind (run row27686Orientation.signs 17 0x63728193984021737653403184a032a03270a073807391436372a371537143717031)) = box27686_27_gram2438_run0 := by decide +kernel

private theorem box27686_27_gram2438_run : box27686_27_gram2434_right.bind (run row27686Orientation.signs 17 0x63728193984021737653403184a032a03270a073807391436372a371537143717031) = box27686_27_gram2438_run0 :=
  box27686_27_gram2438_run0_eq

private def box27686_27_gram2438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2438_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2438_left : Option (Grid 12) := box27686_27_gram2438_leftRows.map Grid.ofRows
private theorem box27686_27_gram2438_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2438_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2438_left := by decide +kernel

private def box27686_27_gram2438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2438_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2438_right : Option (Grid 12) := box27686_27_gram2438_rightRows.map Grid.ofRows
private theorem box27686_27_gram2438_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2438_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2438_right := by decide +kernel

private def box27686_27_gram2439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2438_left.bind (run row27686Orientation.signs 32 0x862121a086b996b896a561a5957497839873827387a154a19571a051973187315031a621862182a0a94061a58193a27382739173a6536352537132a098409174a98397835273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2439_run0 : Option (Grid 12) := box27686_27_gram2439_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2439_run0_eq : (box27686_27_gram2438_left.bind (run row27686Orientation.signs 32 0x862121a086b996b896a561a5957497839873827387a154a19571a051973187315031a621862182a0a94061a58193a27382739173a6536352537132a098409174a98397835273a073807387a175a1a471a371a051)) = box27686_27_gram2439_run0 := by decide +kernel

private def box27686_27_gram2439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2439_run0.bind (run row27686Orientation.signs 10 0x862121a086b996b896a561a59574978398738273))).map Grid.toRows)
private def box27686_27_gram2439_run32 : Option (Grid 12) := box27686_27_gram2439_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2439_run32_eq : (box27686_27_gram2439_run0.bind (run row27686Orientation.signs 10 0x862121a086b996b896a561a59574978398738273)) = box27686_27_gram2439_run32 := by decide +kernel

private theorem box27686_27_gram2439_run : box27686_27_gram2438_left.bind (run row27686Orientation.signs 42 0x862121a086b996b896a561a5957497839873827387a154a19571a051973187315031a621862182a0a94061a58193a27382739173a6536352537132a098409174a98397835273a073807387a175a1a471a371a051) = box27686_27_gram2439_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862121a086b996b896a561a5957497839873827387a154a19571a051973187315031a621862182a0a94061a58193a27382739173a6536352537132a098409174a98397835273a073807387a175a1a471a371a051 box27686_27_gram2439_run0_eq (box27686_27_gram2439_run32_eq)

def box27686_27_gram2439 : Tree 12 := .close 42 0x862121a086b996b896a561a5957497839873827387a154a19571a051973187315031a621862182a0a94061a58193a27382739173a6536352537132a098409174a98397835273a073807387a175a1a471a371a051
private theorem box27686_27_gram2439_checked : box27686_27_gram2439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2438_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2439_run (by decide +kernel)

private def box27686_27_gram2440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2438_right.bind (run row27686Orientation.signs 32 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a581939783a2738273a65376539143635287a1537143a7527375a1a471a371))).map Grid.toRows)
private def box27686_27_gram2440_run0 : Option (Grid 12) := box27686_27_gram2440_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2440_run0_eq : (box27686_27_gram2438_right.bind (run row27686Orientation.signs 32 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a581939783a2738273a65376539143635287a1537143a7527375a1a471a371)) = box27686_27_gram2440_run0 := by decide +kernel

private def box27686_27_gram2440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2440_run0.bind (run row27686Orientation.signs 2 0x862121a0))).map Grid.toRows)
private def box27686_27_gram2440_run32 : Option (Grid 12) := box27686_27_gram2440_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2440_run32_eq : (box27686_27_gram2440_run0.bind (run row27686Orientation.signs 2 0x862121a0)) = box27686_27_gram2440_run32 := by decide +kernel

private theorem box27686_27_gram2440_run : box27686_27_gram2438_right.bind (run row27686Orientation.signs 34 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a581939783a2738273a65376539143635287a1537143a7527375a1a471a371) = box27686_27_gram2440_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a581939783a2738273a65376539143635287a1537143a7527375a1a471a371 box27686_27_gram2440_run0_eq (box27686_27_gram2440_run32_eq)

def box27686_27_gram2440 : Tree 12 := .close 34 0x862121a086b996b89675617597838273984387a184a196719571a051503186217621974061a581939783a2738273a65376539143635287a1537143a7527375a1a471a371
private theorem box27686_27_gram2440_checked : box27686_27_gram2440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2438_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2440_run (by decide +kernel)

def box27686_27_gram2438 : Tree 12 := .split 17 0x63728193984021737653403184a032a03270a073807391436372a371537143717031 1 10 (124242844696180) box27686_27_gram2439 box27686_27_gram2440
private theorem box27686_27_gram2438_checked : box27686_27_gram2438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2434_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2438_run box27686_27_gram2438_left_eq box27686_27_gram2438_right_eq box27686_27_gram2439_checked box27686_27_gram2440_checked

def box27686_27_gram2434 : Tree 12 := .split 12 0x84a08073a051973184a787a3a073507375a1a471a3717031 3 7 (73526531741824) box27686_27_gram2435 box27686_27_gram2438
private theorem box27686_27_gram2434_checked : box27686_27_gram2434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2433_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2434_run box27686_27_gram2434_left_eq box27686_27_gram2434_right_eq box27686_27_gram2435_checked box27686_27_gram2438_checked

private def box27686_27_gram2441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2433_right.bind (run row27686Orientation.signs 22 0x84a08493807376536372a051503153714031984084a743a787a380a3a0735073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2441_run0 : Option (Grid 12) := box27686_27_gram2441_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2441_run0_eq : (box27686_27_gram2433_right.bind (run row27686Orientation.signs 22 0x84a08493807376536372a051503153714031984084a743a787a380a3a0735073a07287a175a1a471a3717031)) = box27686_27_gram2441_run0 := by decide +kernel

private theorem box27686_27_gram2441_run : box27686_27_gram2433_right.bind (run row27686Orientation.signs 22 0x84a08493807376536372a051503153714031984084a743a787a380a3a0735073a07287a175a1a471a3717031) = box27686_27_gram2441_run0 :=
  box27686_27_gram2441_run0_eq

private def box27686_27_gram2441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2441_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2441_left : Option (Grid 12) := box27686_27_gram2441_leftRows.map Grid.ofRows
private theorem box27686_27_gram2441_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2441_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2441_left := by decide +kernel

private def box27686_27_gram2441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2441_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2441_right : Option (Grid 12) := box27686_27_gram2441_rightRows.map Grid.ofRows
private theorem box27686_27_gram2441_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2441_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2441_right := by decide +kernel

private def box27686_27_gram2442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2441_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a5978382738073a6537653635287a18193a2735273217398439143904384719731403184a0327043a787a384938193a073807391436372a072a37153714371703132709840))).map Grid.toRows)
private def box27686_27_gram2442_run0 : Option (Grid 12) := box27686_27_gram2442_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2442_run0_eq : (box27686_27_gram2441_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a5978382738073a6537653635287a18193a2735273217398439143904384719731403184a0327043a787a384938193a073807391436372a072a37153714371703132709840)) = box27686_27_gram2442_run0 := by decide +kernel

private def box27686_27_gram2442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2442_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a597838273))).map Grid.toRows)
private def box27686_27_gram2442_run32 : Option (Grid 12) := box27686_27_gram2442_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2442_run32_eq : (box27686_27_gram2442_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a597838273)) = box27686_27_gram2442_run32 := by decide +kernel

private theorem box27686_27_gram2442_run : box27686_27_gram2441_left.bind (run row27686Orientation.signs 51 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a5978382738073a6537653635287a18193a2735273217398439143904384719731403184a0327043a787a384938193a073807391436372a072a37153714371703132709840) = box27686_27_gram2442_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a5978382738073a6537653635287a18193a2735273217398439143904384719731403184a0327043a787a384938193a073807391436372a072a37153714371703132709840 box27686_27_gram2442_run0_eq (box27686_27_gram2442_run32_eq)

def box27686_27_gram2442 : Tree 12 := .close 51 0x98b696718621762186b996b8617596718621762161a5a621984061a58471a62161a5978382738073a6537653635287a18193a2735273217398439143904384719731403184a0327043a787a384938193a073807391436372a072a37153714371703132709840
private theorem box27686_27_gram2442_checked : box27686_27_gram2442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2441_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2442_run (by decide +kernel)

private def box27686_27_gram2443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2441_right.bind (run row27686Orientation.signs 25 0x9840635284a18493819352732173914390436372403184a03270984043a7a073807376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2443_run0 : Option (Grid 12) := box27686_27_gram2443_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2443_run0_eq : (box27686_27_gram2441_right.bind (run row27686Orientation.signs 25 0x9840635284a18493819352732173914390436372403184a03270984043a7a073807376536372a072a3715371437170313270)) = box27686_27_gram2443_run0 := by decide +kernel

private theorem box27686_27_gram2443_run : box27686_27_gram2441_right.bind (run row27686Orientation.signs 25 0x9840635284a18493819352732173914390436372403184a03270984043a7a073807376536372a072a3715371437170313270) = box27686_27_gram2443_run0 :=
  box27686_27_gram2443_run0_eq

private def box27686_27_gram2443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2443_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2443_left : Option (Grid 12) := box27686_27_gram2443_leftRows.map Grid.ofRows
private theorem box27686_27_gram2443_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2443_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2443_left := by decide +kernel

private def box27686_27_gram2443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2443_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2443_right : Option (Grid 12) := box27686_27_gram2443_rightRows.map Grid.ofRows
private theorem box27686_27_gram2443_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2443_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2443_right := by decide +kernel

private def box27686_27_gram2444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2443_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1967195719541973186217621984096b861a584938193a65376539143904363528471537140318621984043a761a59783827352738073a65387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2444_run0 : Option (Grid 12) := box27686_27_gram2444_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2444_run0_eq : (box27686_27_gram2443_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1967195719541973186217621984096b861a584938193a65376539143904363528471537140318621984043a761a59783827352738073a65387a175a184a154a182a1a471a371)) = box27686_27_gram2444_run0 := by decide +kernel

private def box27686_27_gram2444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2444_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675978387a1967195719541))).map Grid.toRows)
private def box27686_27_gram2444_run32 : Option (Grid 12) := box27686_27_gram2444_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2444_run32_eq : (box27686_27_gram2444_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675978387a1967195719541)) = box27686_27_gram2444_run32 := by decide +kernel

private theorem box27686_27_gram2444_run : box27686_27_gram2443_left.bind (run row27686Orientation.signs 41 0x86b996b898b69675978387a1967195719541973186217621984096b861a584938193a65376539143904363528471537140318621984043a761a59783827352738073a65387a175a184a154a182a1a471a371) = box27686_27_gram2444_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b69675978387a1967195719541973186217621984096b861a584938193a65376539143904363528471537140318621984043a761a59783827352738073a65387a175a184a154a182a1a471a371 box27686_27_gram2444_run0_eq (box27686_27_gram2444_run32_eq)

def box27686_27_gram2444 : Tree 12 := .close 41 0x86b996b898b69675978387a1967195719541973186217621984096b861a584938193a65376539143904363528471537140318621984043a761a59783827352738073a65387a175a184a154a182a1a471a371
private theorem box27686_27_gram2444_checked : box27686_27_gram2444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2443_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2444_run (by decide +kernel)

private def box27686_27_gram2445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2443_right.bind (run row27686Orientation.signs 30 0x826186b996b89675617598a39783827387a196719571973186217621a94061a581938273a653765391439043635243a75273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram2445_run0 : Option (Grid 12) := box27686_27_gram2445_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2445_run0_eq : (box27686_27_gram2443_right.bind (run row27686Orientation.signs 30 0x826186b996b89675617598a39783827387a196719571973186217621a94061a581938273a653765391439043635243a75273a07387a175a1a471a371)) = box27686_27_gram2445_run0 := by decide +kernel

private theorem box27686_27_gram2445_run : box27686_27_gram2443_right.bind (run row27686Orientation.signs 30 0x826186b996b89675617598a39783827387a196719571973186217621a94061a581938273a653765391439043635243a75273a07387a175a1a471a371) = box27686_27_gram2445_run0 :=
  box27686_27_gram2445_run0_eq

def box27686_27_gram2445 : Tree 12 := .close 30 0x826186b996b89675617598a39783827387a196719571973186217621a94061a581938273a653765391439043635243a75273a07387a175a1a471a371
private theorem box27686_27_gram2445_checked : box27686_27_gram2445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2443_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2445_run (by decide +kernel)

def box27686_27_gram2443 : Tree 12 := .split 25 0x9840635284a18493819352732173914390436372403184a03270984043a7a073807376536372a072a3715371437170313270 1 10 (124242844696180) box27686_27_gram2444 box27686_27_gram2445
private theorem box27686_27_gram2443_checked : box27686_27_gram2443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2441_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2443_run box27686_27_gram2443_left_eq box27686_27_gram2443_right_eq box27686_27_gram2444_checked box27686_27_gram2445_checked

def box27686_27_gram2441 : Tree 12 := .split 22 0x84a08493807376536372a051503153714031984084a743a787a380a3a0735073a07287a175a1a471a3717031 3 7 (73526531741824) box27686_27_gram2442 box27686_27_gram2443
private theorem box27686_27_gram2441_checked : box27686_27_gram2441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2433_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2441_run box27686_27_gram2441_left_eq box27686_27_gram2441_right_eq box27686_27_gram2442_checked box27686_27_gram2443_checked

def box27686_27_gram2433 : Tree 12 := .split 0 0x0 1 7 (-61789466856046) box27686_27_gram2434 box27686_27_gram2441
private theorem box27686_27_gram2433_checked : box27686_27_gram2433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2432_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2433_run box27686_27_gram2433_left_eq box27686_27_gram2433_right_eq box27686_27_gram2434_checked box27686_27_gram2441_checked

private def box27686_27_gram2446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2432_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_27_gram2446_run0 : Option (Grid 12) := box27686_27_gram2446_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2446_run0_eq : (box27686_27_gram2432_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_27_gram2446_run0 := by decide +kernel

private theorem box27686_27_gram2446_run : box27686_27_gram2432_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_27_gram2446_run0 :=
  box27686_27_gram2446_run0_eq

private def box27686_27_gram2446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2446_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2446_left : Option (Grid 12) := box27686_27_gram2446_leftRows.map Grid.ofRows
private theorem box27686_27_gram2446_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2446_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2446_left := by decide +kernel

private def box27686_27_gram2446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2446_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2446_right : Option (Grid 12) := box27686_27_gram2446_rightRows.map Grid.ofRows
private theorem box27686_27_gram2446_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2446_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2446_right := by decide +kernel

private def box27686_27_gram2447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2446_left.bind (run row27686Orientation.signs 9 0x9731403143a7507375a1a471a37163717031))).map Grid.toRows)
private def box27686_27_gram2447_run0 : Option (Grid 12) := box27686_27_gram2447_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2447_run0_eq : (box27686_27_gram2446_left.bind (run row27686Orientation.signs 9 0x9731403143a7507375a1a471a37163717031)) = box27686_27_gram2447_run0 := by decide +kernel

private theorem box27686_27_gram2447_run : box27686_27_gram2446_left.bind (run row27686Orientation.signs 9 0x9731403143a7507375a1a471a37163717031) = box27686_27_gram2447_run0 :=
  box27686_27_gram2447_run0_eq

private def box27686_27_gram2447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2447_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2447_left : Option (Grid 12) := box27686_27_gram2447_leftRows.map Grid.ofRows
private theorem box27686_27_gram2447_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2447_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2447_left := by decide +kernel

private def box27686_27_gram2447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2447_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2447_right : Option (Grid 12) := box27686_27_gram2447_rightRows.map Grid.ofRows
private theorem box27686_27_gram2447_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2447_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2447_right := by decide +kernel

private def box27686_27_gram2448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2447_left.bind (run row27686Orientation.signs 32 0x8471819387a19840819380738471984087a18471819398406352847184a08493527321738073914390436372a051503140313270984084a743a787a3807376536372a371537170313270))).map Grid.toRows)
private def box27686_27_gram2448_run0 : Option (Grid 12) := box27686_27_gram2448_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2448_run0_eq : (box27686_27_gram2447_left.bind (run row27686Orientation.signs 32 0x8471819387a19840819380738471984087a18471819398406352847184a08493527321738073914390436372a051503140313270984084a743a787a3807376536372a371537170313270)) = box27686_27_gram2448_run0 := by decide +kernel

private def box27686_27_gram2448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2448_run0.bind (run row27686Orientation.signs 5 0x8471819387a198408193))).map Grid.toRows)
private def box27686_27_gram2448_run32 : Option (Grid 12) := box27686_27_gram2448_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2448_run32_eq : (box27686_27_gram2448_run0.bind (run row27686Orientation.signs 5 0x8471819387a198408193)) = box27686_27_gram2448_run32 := by decide +kernel

private theorem box27686_27_gram2448_run : box27686_27_gram2447_left.bind (run row27686Orientation.signs 37 0x8471819387a19840819380738471984087a18471819398406352847184a08493527321738073914390436372a051503140313270984084a743a787a3807376536372a371537170313270) = box27686_27_gram2448_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8471819387a19840819380738471984087a18471819398406352847184a08493527321738073914390436372a051503140313270984084a743a787a3807376536372a371537170313270 box27686_27_gram2448_run0_eq (box27686_27_gram2448_run32_eq)

private def box27686_27_gram2448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2448_run32 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2448_left : Option (Grid 12) := box27686_27_gram2448_leftRows.map Grid.ofRows
private theorem box27686_27_gram2448_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2448_run32 0 0 1 10 (135538463514766) false = box27686_27_gram2448_left := by decide +kernel

private def box27686_27_gram2448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2448_run32 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2448_right : Option (Grid 12) := box27686_27_gram2448_rightRows.map Grid.ofRows
private theorem box27686_27_gram2448_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2448_run32 0 0 1 10 (135538463514766) true = box27686_27_gram2448_right := by decide +kernel

private def box27686_27_gram2449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2448_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a19571862176219840974086b996b861a596a384938193827391439043635253714031a621862132a0a940984043a761a5a675a273827352738073a653765387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2449_run0 : Option (Grid 12) := box27686_27_gram2449_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2449_run0_eq : (box27686_27_gram2448_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a19571862176219840974086b996b861a596a384938193827391439043635253714031a621862132a0a940984043a761a5a675a273827352738073a653765387a175a184a182a1a471a371a051)) = box27686_27_gram2449_run0 := by decide +kernel

private def box27686_27_gram2449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2449_run0.bind (run row27686Orientation.signs 13 0x409898b696759783807387a184a19571862176219840974086b9))).map Grid.toRows)
private def box27686_27_gram2449_run32 : Option (Grid 12) := box27686_27_gram2449_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2449_run32_eq : (box27686_27_gram2449_run0.bind (run row27686Orientation.signs 13 0x409898b696759783807387a184a19571862176219840974086b9)) = box27686_27_gram2449_run32 := by decide +kernel

private theorem box27686_27_gram2449_run : box27686_27_gram2448_left.bind (run row27686Orientation.signs 45 0x409898b696759783807387a184a19571862176219840974086b996b861a596a384938193827391439043635253714031a621862132a0a940984043a761a5a675a273827352738073a653765387a175a184a182a1a471a371a051) = box27686_27_gram2449_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696759783807387a184a19571862176219840974086b996b861a596a384938193827391439043635253714031a621862132a0a940984043a761a5a675a273827352738073a653765387a175a184a182a1a471a371a051 box27686_27_gram2449_run0_eq (box27686_27_gram2449_run32_eq)

def box27686_27_gram2449 : Tree 12 := .close 45 0x409898b696759783807387a184a19571862176219840974086b996b861a596a384938193827391439043635253714031a621862132a0a940984043a761a5a675a273827352738073a653765387a175a184a182a1a471a371a051
private theorem box27686_27_gram2449_checked : box27686_27_gram2449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2448_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2449_run (by decide +kernel)

private def box27686_27_gram2450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2448_right.bind (run row27686Orientation.signs 31 0x826186b996b89675617597838273984387a184a19671957186217621974061a581938273a65376539843914363525371403143a7527375a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2450_run0 : Option (Grid 12) := box27686_27_gram2450_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2450_run0_eq : (box27686_27_gram2448_right.bind (run row27686Orientation.signs 31 0x826186b996b89675617597838273984387a184a19671957186217621974061a581938273a65376539843914363525371403143a7527375a182a1a471a371)) = box27686_27_gram2450_run0 := by decide +kernel

private theorem box27686_27_gram2450_run : box27686_27_gram2448_right.bind (run row27686Orientation.signs 31 0x826186b996b89675617597838273984387a184a19671957186217621974061a581938273a65376539843914363525371403143a7527375a182a1a471a371) = box27686_27_gram2450_run0 :=
  box27686_27_gram2450_run0_eq

def box27686_27_gram2450 : Tree 12 := .close 31 0x826186b996b89675617597838273984387a184a19671957186217621974061a581938273a65376539843914363525371403143a7527375a182a1a471a371
private theorem box27686_27_gram2450_checked : box27686_27_gram2450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2448_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2450_run (by decide +kernel)

def box27686_27_gram2448 : Tree 12 := .split 37 0x8471819387a19840819380738471984087a18471819398406352847184a08493527321738073914390436372a051503140313270984084a743a787a3807376536372a371537170313270 1 10 (135538463514766) box27686_27_gram2449 box27686_27_gram2450
private theorem box27686_27_gram2448_checked : box27686_27_gram2448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2447_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2448_run box27686_27_gram2448_left_eq box27686_27_gram2448_right_eq box27686_27_gram2449_checked box27686_27_gram2450_checked

private def box27686_27_gram2451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2447_right.bind (run row27686Orientation.signs 26 0x63728193765398436372847132a084938193217391439043a0513270984084a743a787a380a3a0739043a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram2451_run0 : Option (Grid 12) := box27686_27_gram2451_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2451_run0_eq : (box27686_27_gram2447_right.bind (run row27686Orientation.signs 26 0x63728193765398436372847132a084938193217391439043a0513270984084a743a787a380a3a0739043a3716371537143717031)) = box27686_27_gram2451_run0 := by decide +kernel

private theorem box27686_27_gram2451_run : box27686_27_gram2447_right.bind (run row27686Orientation.signs 26 0x63728193765398436372847132a084938193217391439043a0513270984084a743a787a380a3a0739043a3716371537143717031) = box27686_27_gram2451_run0 :=
  box27686_27_gram2451_run0_eq

private def box27686_27_gram2451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2451_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2451_left : Option (Grid 12) := box27686_27_gram2451_leftRows.map Grid.ofRows
private theorem box27686_27_gram2451_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2451_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2451_left := by decide +kernel

private def box27686_27_gram2451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2451_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2451_right : Option (Grid 12) := box27686_27_gram2451_rightRows.map Grid.ofRows
private theorem box27686_27_gram2451_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2451_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2451_right := by decide +kernel

private def box27686_27_gram2452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2451_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19571862176219840974086b961a596a3849381938273a6537653914363525371403132a0a940984043a7a6755273807387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2452_run0 : Option (Grid 12) := box27686_27_gram2452_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2452_run0_eq : (box27686_27_gram2451_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19571862176219840974086b961a596a3849381938273a6537653914363525371403132a0a940984043a7a6755273807387a175a184a182a1a471a371a051)) = box27686_27_gram2452_run0 := by decide +kernel

private def box27686_27_gram2452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2452_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759783))).map Grid.toRows)
private def box27686_27_gram2452_run32 : Option (Grid 12) := box27686_27_gram2452_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2452_run32_eq : (box27686_27_gram2452_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759783)) = box27686_27_gram2452_run32 := by decide +kernel

private theorem box27686_27_gram2452_run : box27686_27_gram2451_left.bind (run row27686Orientation.signs 37 0x86b996b898b69675978387a19571862176219840974086b961a596a3849381938273a6537653914363525371403132a0a940984043a7a6755273807387a175a184a182a1a471a371a051) = box27686_27_gram2452_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b69675978387a19571862176219840974086b961a596a3849381938273a6537653914363525371403132a0a940984043a7a6755273807387a175a184a182a1a471a371a051 box27686_27_gram2452_run0_eq (box27686_27_gram2452_run32_eq)

def box27686_27_gram2452 : Tree 12 := .close 37 0x86b996b898b69675978387a19571862176219840974086b961a596a3849381938273a6537653914363525371403132a0a940984043a7a6755273807387a175a184a182a1a471a371a051
private theorem box27686_27_gram2452_checked : box27686_27_gram2452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2451_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2452_run (by decide +kernel)

private def box27686_27_gram2453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2451_right.bind (run row27686Orientation.signs 30 0x862186b996b89675617597838273984387a184a1957186217621974061a581938273a65376539843914363525371403143a7527387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram2453_run0 : Option (Grid 12) := box27686_27_gram2453_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2453_run0_eq : (box27686_27_gram2451_right.bind (run row27686Orientation.signs 30 0x862186b996b89675617597838273984387a184a1957186217621974061a581938273a65376539843914363525371403143a7527387a175a1a471a371)) = box27686_27_gram2453_run0 := by decide +kernel

private theorem box27686_27_gram2453_run : box27686_27_gram2451_right.bind (run row27686Orientation.signs 30 0x862186b996b89675617597838273984387a184a1957186217621974061a581938273a65376539843914363525371403143a7527387a175a1a471a371) = box27686_27_gram2453_run0 :=
  box27686_27_gram2453_run0_eq

def box27686_27_gram2453 : Tree 12 := .close 30 0x862186b996b89675617597838273984387a184a1957186217621974061a581938273a65376539843914363525371403143a7527387a175a1a471a371
private theorem box27686_27_gram2453_checked : box27686_27_gram2453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2451_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2453_run (by decide +kernel)

def box27686_27_gram2451 : Tree 12 := .split 26 0x63728193765398436372847132a084938193217391439043a0513270984084a743a787a380a3a0739043a3716371537143717031 1 10 (135538463514766) box27686_27_gram2452 box27686_27_gram2453
private theorem box27686_27_gram2451_checked : box27686_27_gram2451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2447_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2451_run box27686_27_gram2451_left_eq box27686_27_gram2451_right_eq box27686_27_gram2452_checked box27686_27_gram2453_checked

def box27686_27_gram2447 : Tree 12 := .split 9 0x9731403143a7507375a1a471a37163717031 3 7 (73526531741824) box27686_27_gram2448 box27686_27_gram2451
private theorem box27686_27_gram2447_checked : box27686_27_gram2447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2446_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2447_run box27686_27_gram2447_left_eq box27686_27_gram2447_right_eq box27686_27_gram2448_checked box27686_27_gram2451_checked

private def box27686_27_gram2454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2446_right.bind (run row27686Orientation.signs 9 0x76536372547143a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2454_run0 : Option (Grid 12) := box27686_27_gram2454_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2454_run0_eq : (box27686_27_gram2446_right.bind (run row27686Orientation.signs 9 0x76536372547143a7507375a1a471a3717031)) = box27686_27_gram2454_run0 := by decide +kernel

private theorem box27686_27_gram2454_run : box27686_27_gram2446_right.bind (run row27686Orientation.signs 9 0x76536372547143a7507375a1a471a3717031) = box27686_27_gram2454_run0 :=
  box27686_27_gram2454_run0_eq

private def box27686_27_gram2454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2454_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2454_left : Option (Grid 12) := box27686_27_gram2454_leftRows.map Grid.ofRows
private theorem box27686_27_gram2454_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2454_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2454_left := by decide +kernel

private def box27686_27_gram2454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2454_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2454_right : Option (Grid 12) := box27686_27_gram2454_rightRows.map Grid.ofRows
private theorem box27686_27_gram2454_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2454_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2454_right := by decide +kernel

private def box27686_27_gram2455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2454_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984086b996b898b66175807387a1967186217621617581937621984061a59731a62184a061a58493a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2455_run0 : Option (Grid 12) := box27686_27_gram2455_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2455_run0_eq : (box27686_27_gram2454_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984086b996b898b66175807387a1967186217621617581937621984061a59731a62184a061a58493a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270)) = box27686_27_gram2455_run0 := by decide +kernel

private def box27686_27_gram2455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2455_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b66175967186217621984086b996b898b66175807387a19671862176216175))).map Grid.toRows)
private def box27686_27_gram2455_run32 : Option (Grid 12) := box27686_27_gram2455_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2455_run32_eq : (box27686_27_gram2455_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b66175967186217621984086b996b898b66175807387a19671862176216175)) = box27686_27_gram2455_run32 := by decide +kernel

private theorem box27686_27_gram2455_run : box27686_27_gram2454_left.bind (run row27686Orientation.signs 51 0x826186b996b898b66175967186217621984086b996b898b66175807387a1967186217621617581937621984061a59731a62184a061a58493a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270) = box27686_27_gram2455_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826186b996b898b66175967186217621984086b996b898b66175807387a1967186217621617581937621984061a59731a62184a061a58493a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270 box27686_27_gram2455_run0_eq (box27686_27_gram2455_run32_eq)

def box27686_27_gram2455 : Tree 12 := .close 51 0x826186b996b898b66175967186217621984086b996b898b66175807387a1967186217621617581937621984061a59731a62184a061a58493a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270
private theorem box27686_27_gram2455_checked : box27686_27_gram2455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2454_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2455_run (by decide +kernel)

private def box27686_27_gram2456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2454_right.bind (run row27686Orientation.signs 32 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621984061a58493a2738273a653635295719541973198a084a032a0a940527321738073914390436372a05150314031327084a743a787a3a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2456_run0 : Option (Grid 12) := box27686_27_gram2456_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2456_run0_eq : (box27686_27_gram2454_right.bind (run row27686Orientation.signs 32 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621984061a58493a2738273a653635295719541973198a084a032a0a940527321738073914390436372a05150314031327084a743a787a3a072a371537143717031)) = box27686_27_gram2456_run0 := by decide +kernel

private def box27686_27_gram2456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2456_run0.bind (run row27686Orientation.signs 29 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621))).map Grid.toRows)
private def box27686_27_gram2456_run32 : Option (Grid 12) := box27686_27_gram2456_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2456_run32_eq : (box27686_27_gram2456_run0.bind (run row27686Orientation.signs 29 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621)) = box27686_27_gram2456_run32 := by decide +kernel

private theorem box27686_27_gram2456_run : box27686_27_gram2454_right.bind (run row27686Orientation.signs 61 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621984061a58493a2738273a653635295719541973198a084a032a0a940527321738073914390436372a05150314031327084a743a787a3a072a371537143717031) = box27686_27_gram2456_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621984061a58493a2738273a653635295719541973198a084a032a0a940527321738073914390436372a05150314031327084a743a787a3a072a371537143717031 box27686_27_gram2456_run0_eq (box27686_27_gram2456_run32_eq)

def box27686_27_gram2456 : Tree 12 := .close 61 0x2186617575a382a38193a273a3828261762186b996b898b6617596718621762186b99675617596717621984061a58471a62161a581937653a621984061a58493a2738273a653635295719541973198a084a032a0a940527321738073914390436372a05150314031327084a743a787a3a072a371537143717031
private theorem box27686_27_gram2456_checked : box27686_27_gram2456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2454_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2456_run (by decide +kernel)

def box27686_27_gram2454 : Tree 12 := .split 9 0x76536372547143a7507375a1a471a3717031 3 7 (73526531741824) box27686_27_gram2455 box27686_27_gram2456
private theorem box27686_27_gram2454_checked : box27686_27_gram2454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2446_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2454_run box27686_27_gram2454_left_eq box27686_27_gram2454_right_eq box27686_27_gram2455_checked box27686_27_gram2456_checked

def box27686_27_gram2446 : Tree 12 := .split 1 0x82a1 1 7 (-61789466856046) box27686_27_gram2447 box27686_27_gram2454
private theorem box27686_27_gram2446_checked : box27686_27_gram2446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2432_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2446_run box27686_27_gram2446_left_eq box27686_27_gram2446_right_eq box27686_27_gram2447_checked box27686_27_gram2454_checked

def box27686_27_gram2432 : Tree 12 := .split 3 0x923032707031 1 10 (129890654105473) box27686_27_gram2433 box27686_27_gram2446
theorem box27686_27_gram2432_checked : box27686_27_gram2432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2431_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2432_run box27686_27_gram2432_left_eq box27686_27_gram2432_right_eq box27686_27_gram2433_checked box27686_27_gram2446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
