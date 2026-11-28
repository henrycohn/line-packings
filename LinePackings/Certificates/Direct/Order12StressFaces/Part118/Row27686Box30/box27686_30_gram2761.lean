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
private def box27686_30_gram2761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2760_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2761_run0 : Option (Grid 12) := box27686_30_gram2761_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2761_run0_eq : (box27686_30_gram2760_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_30_gram2761_run0 := by decide +kernel

private theorem box27686_30_gram2761_run : box27686_30_gram2760_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_30_gram2761_run0 :=
  box27686_30_gram2761_run0_eq

private def box27686_30_gram2761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2761_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2761_left : Option (Grid 12) := box27686_30_gram2761_leftRows.map Grid.ofRows
private theorem box27686_30_gram2761_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2761_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2761_left := by decide +kernel

private def box27686_30_gram2761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2761_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2761_right : Option (Grid 12) := box27686_30_gram2761_rightRows.map Grid.ofRows
private theorem box27686_30_gram2761_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2761_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2761_right := by decide +kernel

private def box27686_30_gram2762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2761_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a6537653914390436352973150314031327043a787a352739143a37153717031))).map Grid.toRows)
private def box27686_30_gram2762_run0 : Option (Grid 12) := box27686_30_gram2762_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2762_run0_eq : (box27686_30_gram2761_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a6537653914390436352973150314031327043a787a352739143a37153717031)) = box27686_30_gram2762_run0 := by decide +kernel

private theorem box27686_30_gram2762_run : box27686_30_gram2761_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a6537653914390436352973150314031327043a787a352739143a37153717031) = box27686_30_gram2762_run0 :=
  box27686_30_gram2762_run0_eq

private def box27686_30_gram2762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2762_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2762_left : Option (Grid 12) := box27686_30_gram2762_leftRows.map Grid.ofRows
private theorem box27686_30_gram2762_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2762_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2762_left := by decide +kernel

private def box27686_30_gram2762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2762_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2762_right : Option (Grid 12) := box27686_30_gram2762_rightRows.map Grid.ofRows
private theorem box27686_30_gram2762_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2762_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2762_right := by decide +kernel

private def box27686_30_gram2763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2762_left.bind (run row27686Orientation.signs 32 0x9761973196b898b6862186b996b898b661a58193987382739671a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a621984084a743a761a587a3a273807387a1a471a371a6217621))).map Grid.toRows)
private def box27686_30_gram2763_run0 : Option (Grid 12) := box27686_30_gram2763_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2763_run0_eq : (box27686_30_gram2762_left.bind (run row27686Orientation.signs 32 0x9761973196b898b6862186b996b898b661a58193987382739671a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a621984084a743a761a587a3a273807387a1a471a371a6217621)) = box27686_30_gram2763_run0 := by decide +kernel

private def box27686_30_gram2763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2763_run0.bind (run row27686Orientation.signs 13 0x9761973196b898b6862186b996b898b661a58193987382739671))).map Grid.toRows)
private def box27686_30_gram2763_run32 : Option (Grid 12) := box27686_30_gram2763_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2763_run32_eq : (box27686_30_gram2763_run0.bind (run row27686Orientation.signs 13 0x9761973196b898b6862186b996b898b661a58193987382739671)) = box27686_30_gram2763_run32 := by decide +kernel

private theorem box27686_30_gram2763_run : box27686_30_gram2762_left.bind (run row27686Orientation.signs 45 0x9761973196b898b6862186b996b898b661a58193987382739671a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a621984084a743a761a587a3a273807387a1a471a371a6217621) = box27686_30_gram2763_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9761973196b898b6862186b996b898b661a58193987382739671a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a621984084a743a761a587a3a273807387a1a471a371a6217621 box27686_30_gram2763_run0_eq (box27686_30_gram2763_run32_eq)

def box27686_30_gram2763 : Tree 12 := .close 45 0x9761973196b898b6862186b996b898b661a58193987382739671a6218621762198409740914086b984a761a587a38193a27382738073914390439671a3414031a621984084a743a761a587a3a273807387a1a471a371a6217621
private theorem box27686_30_gram2763_checked : box27686_30_gram2763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2762_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2763_run (by decide +kernel)

private def box27686_30_gram2764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2762_right.bind (run row27686Orientation.signs 32 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a761a587a381939873a2738273914390439671a051a3415341504197314031a62176219840914084a743a761a5a67587a3a273807387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2764_run0 : Option (Grid 12) := box27686_30_gram2764_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2764_run0_eq : (box27686_30_gram2762_right.bind (run row27686Orientation.signs 32 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a761a587a381939873a2738273914390439671a051a3415341504197314031a62176219840914084a743a761a5a67587a3a273807387a175a154a1a471a371a621)) = box27686_30_gram2764_run0 := by decide +kernel

private def box27686_30_gram2764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2764_run0.bind (run row27686Orientation.signs 32 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a7))).map Grid.toRows)
private def box27686_30_gram2764_run32 : Option (Grid 12) := box27686_30_gram2764_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2764_run32_eq : (box27686_30_gram2764_run0.bind (run row27686Orientation.signs 32 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a7)) = box27686_30_gram2764_run32 := by decide +kernel

private def box27686_30_gram2764_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2764_run32.bind (run row27686Orientation.signs 1 0x8654))).map Grid.toRows)
private def box27686_30_gram2764_run64 : Option (Grid 12) := box27686_30_gram2764_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2764_run64_eq : (box27686_30_gram2764_run32.bind (run row27686Orientation.signs 1 0x8654)) = box27686_30_gram2764_run64 := by decide +kernel

private theorem box27686_30_gram2764_run : box27686_30_gram2762_right.bind (run row27686Orientation.signs 65 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a761a587a381939873a2738273914390439671a051a3415341504197314031a62176219840914084a743a761a5a67587a3a273807387a175a154a1a471a371a621) = box27686_30_gram2764_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a761a587a381939873a2738273914390439671a051a3415341504197314031a62176219840914084a743a761a5a67587a3a273807387a175a154a1a471a371a621 box27686_30_gram2764_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a7 box27686_30_gram2764_run32_eq (box27686_30_gram2764_run64_eq))

def box27686_30_gram2764 : Tree 12 := .close 65 0x86548593849364938573986364726372873264a1769196719571826186b963a996b898b661a59873914396719731a62186217621632142a0a9409740914086b943a761a587a381939873a2738273914390439671a051a3415341504197314031a62176219840914084a743a761a5a67587a3a273807387a175a154a1a471a371a621
private theorem box27686_30_gram2764_checked : box27686_30_gram2764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2762_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2764_run (by decide +kernel)

def box27686_30_gram2762 : Tree 12 := .split 28 0x61a5a62161a5a62161a5a62161a5a621974061a5a2732173a6537653914390436352973150314031327043a787a352739143a37153717031 1 10 (147763657034532) box27686_30_gram2763 box27686_30_gram2764
private theorem box27686_30_gram2762_checked : box27686_30_gram2762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2761_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2762_run box27686_30_gram2762_left_eq box27686_30_gram2762_right_eq box27686_30_gram2763_checked box27686_30_gram2764_checked

private def box27686_30_gram2765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2761_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a35273a371537197317031))).map Grid.toRows)
private def box27686_30_gram2765_run0 : Option (Grid 12) := box27686_30_gram2765_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2765_run0_eq : (box27686_30_gram2761_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a35273a371537197317031)) = box27686_30_gram2765_run0 := by decide +kernel

private theorem box27686_30_gram2765_run : box27686_30_gram2761_right.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a35273a371537197317031) = box27686_30_gram2765_run0 :=
  box27686_30_gram2765_run0_eq

private def box27686_30_gram2765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2765_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2765_left : Option (Grid 12) := box27686_30_gram2765_leftRows.map Grid.ofRows
private theorem box27686_30_gram2765_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2765_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2765_left := by decide +kernel

private def box27686_30_gram2765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2765_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2765_right : Option (Grid 12) := box27686_30_gram2765_rightRows.map Grid.ofRows
private theorem box27686_30_gram2765_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2765_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2765_right := by decide +kernel

private def box27686_30_gram2766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2765_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2766_run0 : Option (Grid 12) := box27686_30_gram2766_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2766_run0_eq : (box27686_30_gram2765_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_30_gram2766_run0 := by decide +kernel

private def box27686_30_gram2766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2766_run0.bind (run row27686Orientation.signs 21 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a1))).map Grid.toRows)
private def box27686_30_gram2766_run32 : Option (Grid 12) := box27686_30_gram2766_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2766_run32_eq : (box27686_30_gram2766_run0.bind (run row27686Orientation.signs 21 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a1)) = box27686_30_gram2766_run32 := by decide +kernel

private theorem box27686_30_gram2766_run : box27686_30_gram2765_left.bind (run row27686Orientation.signs 53 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_30_gram2766_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_30_gram2766_run0_eq (box27686_30_gram2766_run32_eq)

def box27686_30_gram2766 : Tree 12 := .close 53 0x409884a798b687a3a382873296718261862186b996b898b661a581939873984086b984a798b6827387a196719731a621862176219840974086b984a761a587a3819382738073914390439671a3414031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_30_gram2766_checked : box27686_30_gram2766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2765_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2766_run (by decide +kernel)

private def box27686_30_gram2767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2765_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2767_run0 : Option (Grid 12) := box27686_30_gram2767_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2767_run0_eq : (box27686_30_gram2765_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621)) = box27686_30_gram2767_run0 := by decide +kernel

private def box27686_30_gram2767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2767_run0.bind (run row27686Orientation.signs 6 0x96b898b69671862186b996b8))).map Grid.toRows)
private def box27686_30_gram2767_run32 : Option (Grid 12) := box27686_30_gram2767_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2767_run32_eq : (box27686_30_gram2767_run0.bind (run row27686Orientation.signs 6 0x96b898b69671862186b996b8)) = box27686_30_gram2767_run32 := by decide +kernel

private theorem box27686_30_gram2767_run : box27686_30_gram2765_right.bind (run row27686Orientation.signs 38 0x96b898b69671862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621) = box27686_30_gram2767_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b69671862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621 box27686_30_gram2767_run0_eq (box27686_30_gram2767_run32_eq)

def box27686_30_gram2767 : Tree 12 := .close 38 0x96b898b69671862186b996b898b661a58193987396719731a62186217621974086b961a58193987382739143904396714031a6217621984084a743a761a587a3a273807387a1a471a371a621
private theorem box27686_30_gram2767_checked : box27686_30_gram2767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2765_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2767_run (by decide +kernel)

def box27686_30_gram2765 : Tree 12 := .split 27 0x61a5a62161a5a62161a5a62161a5a6219731974061a5a2732173a65376539143904363524031327043a787a35273a371537197317031 1 10 (147763657034532) box27686_30_gram2766 box27686_30_gram2767
private theorem box27686_30_gram2765_checked : box27686_30_gram2765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2761_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2765_run box27686_30_gram2765_left_eq box27686_30_gram2765_right_eq box27686_30_gram2766_checked box27686_30_gram2767_checked

def box27686_30_gram2761 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (51137553204794) box27686_30_gram2762 box27686_30_gram2765
theorem box27686_30_gram2761_checked : box27686_30_gram2761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2760_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2761_run box27686_30_gram2761_left_eq box27686_30_gram2761_right_eq box27686_30_gram2762_checked box27686_30_gram2765_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
