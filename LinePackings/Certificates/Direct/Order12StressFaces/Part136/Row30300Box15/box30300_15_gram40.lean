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
private def box30300_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram39_left.bind (run row30300Orientation.signs 2 0x21944265))).map Grid.toRows)
private def box30300_15_gram40_run0 : Option (Grid 12) := box30300_15_gram40_run0Rows.map Grid.ofRows
private theorem box30300_15_gram40_run0_eq : (box30300_15_gram39_left.bind (run row30300Orientation.signs 2 0x21944265)) = box30300_15_gram40_run0 := by decide +kernel

private theorem box30300_15_gram40_run : box30300_15_gram39_left.bind (run row30300Orientation.signs 2 0x21944265) = box30300_15_gram40_run0 :=
  box30300_15_gram40_run0_eq

private def box30300_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram40_run0 0 0 4 5 (81330347418106) false).map Grid.toRows)
private def box30300_15_gram40_left : Option (Grid 12) := box30300_15_gram40_leftRows.map Grid.ofRows
private theorem box30300_15_gram40_left_eq : splitChild? row30300Orientation.signs box30300_15_gram40_run0 0 0 4 5 (81330347418106) false = box30300_15_gram40_left := by decide +kernel

private def box30300_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram40_run0 0 0 4 5 (81330347418106) true).map Grid.toRows)
private def box30300_15_gram40_right : Option (Grid 12) := box30300_15_gram40_rightRows.map Grid.ofRows
private theorem box30300_15_gram40_right_eq : splitChild? row30300Orientation.signs box30300_15_gram40_run0 0 0 4 5 (81330347418106) true = box30300_15_gram40_right := by decide +kernel

private def box30300_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram40_left.bind (run row30300Orientation.signs 17 0x536153989361316593b853a898649654a361965131205386a6852165856491546154))).map Grid.toRows)
private def box30300_15_gram41_run0 : Option (Grid 12) := box30300_15_gram41_run0Rows.map Grid.ofRows
private theorem box30300_15_gram41_run0_eq : (box30300_15_gram40_left.bind (run row30300Orientation.signs 17 0x536153989361316593b853a898649654a361965131205386a6852165856491546154)) = box30300_15_gram41_run0 := by decide +kernel

private theorem box30300_15_gram41_run : box30300_15_gram40_left.bind (run row30300Orientation.signs 17 0x536153989361316593b853a898649654a361965131205386a6852165856491546154) = box30300_15_gram41_run0 :=
  box30300_15_gram41_run0_eq

private def box30300_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram41_run0 0 0 5 6 (78177058505241) false).map Grid.toRows)
private def box30300_15_gram41_left : Option (Grid 12) := box30300_15_gram41_leftRows.map Grid.ofRows
private theorem box30300_15_gram41_left_eq : splitChild? row30300Orientation.signs box30300_15_gram41_run0 0 0 5 6 (78177058505241) false = box30300_15_gram41_left := by decide +kernel

private def box30300_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram41_run0 0 0 5 6 (78177058505241) true).map Grid.toRows)
private def box30300_15_gram41_right : Option (Grid 12) := box30300_15_gram41_rightRows.map Grid.ofRows
private theorem box30300_15_gram41_right_eq : splitChild? row30300Orientation.signs box30300_15_gram41_run0 0 0 5 6 (78177058505241) true = box30300_15_gram41_right := by decide +kernel

private def box30300_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram41_left.bind (run row30300Orientation.signs 23 0x93b6b163b3a7a365ba615361b198a1953165a9548154a961312053a88196a685a3652165619498648564a6549654))).map Grid.toRows)
private def box30300_15_gram42_run0 : Option (Grid 12) := box30300_15_gram42_run0Rows.map Grid.ofRows
private theorem box30300_15_gram42_run0_eq : (box30300_15_gram41_left.bind (run row30300Orientation.signs 23 0x93b6b163b3a7a365ba615361b198a1953165a9548154a961312053a88196a685a3652165619498648564a6549654)) = box30300_15_gram42_run0 := by decide +kernel

private theorem box30300_15_gram42_run : box30300_15_gram41_left.bind (run row30300Orientation.signs 23 0x93b6b163b3a7a365ba615361b198a1953165a9548154a961312053a88196a685a3652165619498648564a6549654) = box30300_15_gram42_run0 :=
  box30300_15_gram42_run0_eq

private def box30300_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram42_run0 0 0 4 5 (76184949871655) false).map Grid.toRows)
private def box30300_15_gram42_left : Option (Grid 12) := box30300_15_gram42_leftRows.map Grid.ofRows
private theorem box30300_15_gram42_left_eq : splitChild? row30300Orientation.signs box30300_15_gram42_run0 0 0 4 5 (76184949871655) false = box30300_15_gram42_left := by decide +kernel

private def box30300_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram42_run0 0 0 4 5 (76184949871655) true).map Grid.toRows)
private def box30300_15_gram42_right : Option (Grid 12) := box30300_15_gram42_rightRows.map Grid.ofRows
private theorem box30300_15_gram42_right_eq : splitChild? row30300Orientation.signs box30300_15_gram42_run0 0 0 4 5 (76184949871655) true = box30300_15_gram42_right := by decide +kernel

private def box30300_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram42_left.bind (run row30300Orientation.signs 28 0x63b993b86398b3a7ba73ba61b361a3619361312093b8b198b3a7b8968196a195a985a685816531652165619498648564a95496549154ba61))).map Grid.toRows)
private def box30300_15_gram43_run0 : Option (Grid 12) := box30300_15_gram43_run0Rows.map Grid.ofRows
private theorem box30300_15_gram43_run0_eq : (box30300_15_gram42_left.bind (run row30300Orientation.signs 28 0x63b993b86398b3a7ba73ba61b361a3619361312093b8b198b3a7b8968196a195a985a685816531652165619498648564a95496549154ba61)) = box30300_15_gram43_run0 := by decide +kernel

private theorem box30300_15_gram43_run : box30300_15_gram42_left.bind (run row30300Orientation.signs 28 0x63b993b86398b3a7ba73ba61b361a3619361312093b8b198b3a7b8968196a195a985a685816531652165619498648564a95496549154ba61) = box30300_15_gram43_run0 :=
  box30300_15_gram43_run0_eq

def box30300_15_gram43 : Tree 12 := .close 28 0x63b993b86398b3a7ba73ba61b361a3619361312093b8b198b3a7b8968196a195a985a685816531652165619498648564a95496549154ba61
private theorem box30300_15_gram43_checked : box30300_15_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram43_run (by decide +kernel)

private def box30300_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram42_right.bind (run row30300Orientation.signs 32 0xa65353626352321031b853a86398a3b7b3a7b1948154ba73ba61b361a3619361312093b8b198b3a7b896b496b196a195a985a685a365816531652165619498648564a954a65496549154))).map Grid.toRows)
private def box30300_15_gram44_run0 : Option (Grid 12) := box30300_15_gram44_run0Rows.map Grid.ofRows
private theorem box30300_15_gram44_run0_eq : (box30300_15_gram42_right.bind (run row30300Orientation.signs 32 0xa65353626352321031b853a86398a3b7b3a7b1948154ba73ba61b361a3619361312093b8b198b3a7b896b496b196a195a985a685a365816531652165619498648564a954a65496549154)) = box30300_15_gram44_run0 := by decide +kernel

private def box30300_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram44_run0.bind (run row30300Orientation.signs 5 0xa65353626352321031b8))).map Grid.toRows)
private def box30300_15_gram44_run32 : Option (Grid 12) := box30300_15_gram44_run32Rows.map Grid.ofRows
private theorem box30300_15_gram44_run32_eq : (box30300_15_gram44_run0.bind (run row30300Orientation.signs 5 0xa65353626352321031b8)) = box30300_15_gram44_run32 := by decide +kernel

private theorem box30300_15_gram44_run : box30300_15_gram42_right.bind (run row30300Orientation.signs 37 0xa65353626352321031b853a86398a3b7b3a7b1948154ba73ba61b361a3619361312093b8b198b3a7b896b496b196a195a985a685a365816531652165619498648564a954a65496549154) = box30300_15_gram44_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0xa65353626352321031b853a86398a3b7b3a7b1948154ba73ba61b361a3619361312093b8b198b3a7b896b496b196a195a985a685a365816531652165619498648564a954a65496549154 box30300_15_gram44_run0_eq (box30300_15_gram44_run32_eq)

def box30300_15_gram44 : Tree 12 := .close 37 0xa65353626352321031b853a86398a3b7b3a7b1948154ba73ba61b361a3619361312093b8b198b3a7b896b496b196a195a985a685a365816531652165619498648564a954a65496549154
private theorem box30300_15_gram44_checked : box30300_15_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram44_run (by decide +kernel)

def box30300_15_gram42 : Tree 12 := .split 23 0x93b6b163b3a7a365ba615361b198a1953165a9548154a961312053a88196a685a3652165619498648564a6549654 4 5 (76184949871655) box30300_15_gram43 box30300_15_gram44
private theorem box30300_15_gram42_checked : box30300_15_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram42_run box30300_15_gram42_left_eq box30300_15_gram42_right_eq box30300_15_gram43_checked box30300_15_gram44_checked

private def box30300_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram41_right.bind (run row30300Orientation.signs 8 0xa96153a8a3658564a65496546154b561))).map Grid.toRows)
private def box30300_15_gram45_run0 : Option (Grid 12) := box30300_15_gram45_run0Rows.map Grid.ofRows
private theorem box30300_15_gram45_run0_eq : (box30300_15_gram41_right.bind (run row30300Orientation.signs 8 0xa96153a8a3658564a65496546154b561)) = box30300_15_gram45_run0 := by decide +kernel

private theorem box30300_15_gram45_run : box30300_15_gram41_right.bind (run row30300Orientation.signs 8 0xa96153a8a3658564a65496546154b561) = box30300_15_gram45_run0 :=
  box30300_15_gram45_run0_eq

private def box30300_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram45_run0 0 0 4 5 (76184949871655) false).map Grid.toRows)
private def box30300_15_gram45_left : Option (Grid 12) := box30300_15_gram45_leftRows.map Grid.ofRows
private theorem box30300_15_gram45_left_eq : splitChild? row30300Orientation.signs box30300_15_gram45_run0 0 0 4 5 (76184949871655) false = box30300_15_gram45_left := by decide +kernel

private def box30300_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram45_run0 0 0 4 5 (76184949871655) true).map Grid.toRows)
private def box30300_15_gram45_right : Option (Grid 12) := box30300_15_gram45_rightRows.map Grid.ofRows
private theorem box30300_15_gram45_right_eq : splitChild? row30300Orientation.signs box30300_15_gram45_run0 0 0 4 5 (76184949871655) true = box30300_15_gram45_right := by decide +kernel

private def box30300_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram45_left.bind (run row30300Orientation.signs 30 0x98329361321093b831b8b198b3a79385a365925481545362ba6131203210b896b1968196a195a985a685826542653165216561949864856496549154))).map Grid.toRows)
private def box30300_15_gram46_run0 : Option (Grid 12) := box30300_15_gram46_run0Rows.map Grid.ofRows
private theorem box30300_15_gram46_run0_eq : (box30300_15_gram45_left.bind (run row30300Orientation.signs 30 0x98329361321093b831b8b198b3a79385a365925481545362ba6131203210b896b1968196a195a985a685826542653165216561949864856496549154)) = box30300_15_gram46_run0 := by decide +kernel

private theorem box30300_15_gram46_run : box30300_15_gram45_left.bind (run row30300Orientation.signs 30 0x98329361321093b831b8b198b3a79385a365925481545362ba6131203210b896b1968196a195a985a685826542653165216561949864856496549154) = box30300_15_gram46_run0 :=
  box30300_15_gram46_run0_eq

def box30300_15_gram46 : Tree 12 := .close 30 0x98329361321093b831b8b198b3a79385a365925481545362ba6131203210b896b1968196a195a985a685826542653165216561949864856496549154
private theorem box30300_15_gram46_checked : box30300_15_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram46_run (by decide +kernel)

private def box30300_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram45_right.bind (run row30300Orientation.signs 32 0xb293b283b263b853825393825362b361321093b853b831b8b3a79385a365b1949254815421545362ba613120321053a8b598b896b496b1968196a195a985a685826542653165216598648564a954a65496546154))).map Grid.toRows)
private def box30300_15_gram47_run0 : Option (Grid 12) := box30300_15_gram47_run0Rows.map Grid.ofRows
private theorem box30300_15_gram47_run0_eq : (box30300_15_gram45_right.bind (run row30300Orientation.signs 32 0xb293b283b263b853825393825362b361321093b853b831b8b3a79385a365b1949254815421545362ba613120321053a8b598b896b496b1968196a195a985a685826542653165216598648564a954a65496546154)) = box30300_15_gram47_run0 := by decide +kernel

private def box30300_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram47_run0.bind (run row30300Orientation.signs 10 0xb293b283b263b853825393825362b361321093b8))).map Grid.toRows)
private def box30300_15_gram47_run32 : Option (Grid 12) := box30300_15_gram47_run32Rows.map Grid.ofRows
private theorem box30300_15_gram47_run32_eq : (box30300_15_gram47_run0.bind (run row30300Orientation.signs 10 0xb293b283b263b853825393825362b361321093b8)) = box30300_15_gram47_run32 := by decide +kernel

private theorem box30300_15_gram47_run : box30300_15_gram45_right.bind (run row30300Orientation.signs 42 0xb293b283b263b853825393825362b361321093b853b831b8b3a79385a365b1949254815421545362ba613120321053a8b598b896b496b1968196a195a985a685826542653165216598648564a954a65496546154) = box30300_15_gram47_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0xb293b283b263b853825393825362b361321093b853b831b8b3a79385a365b1949254815421545362ba613120321053a8b598b896b496b1968196a195a985a685826542653165216598648564a954a65496546154 box30300_15_gram47_run0_eq (box30300_15_gram47_run32_eq)

def box30300_15_gram47 : Tree 12 := .close 42 0xb293b283b263b853825393825362b361321093b853b831b8b3a79385a365b1949254815421545362ba613120321053a8b598b896b496b1968196a195a985a685826542653165216598648564a954a65496546154
private theorem box30300_15_gram47_checked : box30300_15_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram47_run (by decide +kernel)

def box30300_15_gram45 : Tree 12 := .split 8 0xa96153a8a3658564a65496546154b561 4 5 (76184949871655) box30300_15_gram46 box30300_15_gram47
private theorem box30300_15_gram45_checked : box30300_15_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram45_run box30300_15_gram45_left_eq box30300_15_gram45_right_eq box30300_15_gram46_checked box30300_15_gram47_checked

def box30300_15_gram41 : Tree 12 := .split 17 0x536153989361316593b853a898649654a361965131205386a6852165856491546154 5 6 (78177058505241) box30300_15_gram42 box30300_15_gram45
private theorem box30300_15_gram41_checked : box30300_15_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram41_run box30300_15_gram41_left_eq box30300_15_gram41_right_eq box30300_15_gram42_checked box30300_15_gram45_checked

private def box30300_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram40_right.bind (run row30300Orientation.signs 2 0xb594a654))).map Grid.toRows)
private def box30300_15_gram48_run0 : Option (Grid 12) := box30300_15_gram48_run0Rows.map Grid.ofRows
private theorem box30300_15_gram48_run0_eq : (box30300_15_gram40_right.bind (run row30300Orientation.signs 2 0xb594a654)) = box30300_15_gram48_run0 := by decide +kernel

private theorem box30300_15_gram48_run : box30300_15_gram40_right.bind (run row30300Orientation.signs 2 0xb594a654) = box30300_15_gram48_run0 :=
  box30300_15_gram48_run0_eq

private def box30300_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram48_run0 0 0 5 6 (78177058505241) false).map Grid.toRows)
private def box30300_15_gram48_left : Option (Grid 12) := box30300_15_gram48_leftRows.map Grid.ofRows
private theorem box30300_15_gram48_left_eq : splitChild? row30300Orientation.signs box30300_15_gram48_run0 0 0 5 6 (78177058505241) false = box30300_15_gram48_left := by decide +kernel

private def box30300_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram48_run0 0 0 5 6 (78177058505241) true).map Grid.toRows)
private def box30300_15_gram48_right : Option (Grid 12) := box30300_15_gram48_rightRows.map Grid.ofRows
private theorem box30300_15_gram48_right_eq : splitChild? row30300Orientation.signs box30300_15_gram48_run0 0 0 5 6 (78177058505241) true = box30300_15_gram48_right := by decide +kernel

private def box30300_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram48_left.bind (run row30300Orientation.signs 14 0x53a8a365a964536131205386a6853165216553848564965461545362))).map Grid.toRows)
private def box30300_15_gram49_run0 : Option (Grid 12) := box30300_15_gram49_run0Rows.map Grid.ofRows
private theorem box30300_15_gram49_run0_eq : (box30300_15_gram48_left.bind (run row30300Orientation.signs 14 0x53a8a365a964536131205386a6853165216553848564965461545362)) = box30300_15_gram49_run0 := by decide +kernel

private theorem box30300_15_gram49_run : box30300_15_gram48_left.bind (run row30300Orientation.signs 14 0x53a8a365a964536131205386a6853165216553848564965461545362) = box30300_15_gram49_run0 :=
  box30300_15_gram49_run0_eq

private def box30300_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram49_run0 0 0 4 5 (86475744964556) false).map Grid.toRows)
private def box30300_15_gram49_left : Option (Grid 12) := box30300_15_gram49_leftRows.map Grid.ofRows
private theorem box30300_15_gram49_left_eq : splitChild? row30300Orientation.signs box30300_15_gram49_run0 0 0 4 5 (86475744964556) false = box30300_15_gram49_left := by decide +kernel

private def box30300_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram49_run0 0 0 4 5 (86475744964556) true).map Grid.toRows)
private def box30300_15_gram49_right : Option (Grid 12) := box30300_15_gram49_rightRows.map Grid.ofRows
private theorem box30300_15_gram49_right_eq : splitChild? row30300Orientation.signs box30300_15_gram49_run0 0 0 4 5 (86475744964556) true = box30300_15_gram49_right := by decide +kernel

private def box30300_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram49_left.bind (run row30300Orientation.signs 32 0x8563536263528532321031b853a8a3b7b3a7a365b1948154ba61b3615361312053a8b19831a6b896b496b196a195a985a68582658165216598648564a954965491546154))).map Grid.toRows)
private def box30300_15_gram50_run0 : Option (Grid 12) := box30300_15_gram50_run0Rows.map Grid.ofRows
private theorem box30300_15_gram50_run0_eq : (box30300_15_gram49_left.bind (run row30300Orientation.signs 32 0x8563536263528532321031b853a8a3b7b3a7a365b1948154ba61b3615361312053a8b19831a6b896b496b196a195a985a68582658165216598648564a954965491546154)) = box30300_15_gram50_run0 := by decide +kernel

private def box30300_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram50_run0.bind (run row30300Orientation.signs 2 0x85635362))).map Grid.toRows)
private def box30300_15_gram50_run32 : Option (Grid 12) := box30300_15_gram50_run32Rows.map Grid.ofRows
private theorem box30300_15_gram50_run32_eq : (box30300_15_gram50_run0.bind (run row30300Orientation.signs 2 0x85635362)) = box30300_15_gram50_run32 := by decide +kernel

private theorem box30300_15_gram50_run : box30300_15_gram49_left.bind (run row30300Orientation.signs 34 0x8563536263528532321031b853a8a3b7b3a7a365b1948154ba61b3615361312053a8b19831a6b896b496b196a195a985a68582658165216598648564a954965491546154) = box30300_15_gram50_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x8563536263528532321031b853a8a3b7b3a7a365b1948154ba61b3615361312053a8b19831a6b896b496b196a195a985a68582658165216598648564a954965491546154 box30300_15_gram50_run0_eq (box30300_15_gram50_run32_eq)

def box30300_15_gram50 : Tree 12 := .close 34 0x8563536263528532321031b853a8a3b7b3a7a365b1948154ba61b3615361312053a8b19831a6b896b496b196a195a985a68582658165216598648564a954965491546154
private theorem box30300_15_gram50_checked : box30300_15_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram50_run (by decide +kernel)

private def box30300_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram49_right.bind (run row30300Orientation.signs 32 0x96839382635298329361321093b831b853a8a3b7b3a79385b19492548154ba61b361a361312053a8b198b896b496b196a195a985a68582654265816531652165619498648564a954a65496549154))).map Grid.toRows)
private def box30300_15_gram51_run0 : Option (Grid 12) := box30300_15_gram51_run0Rows.map Grid.ofRows
private theorem box30300_15_gram51_run0_eq : (box30300_15_gram49_right.bind (run row30300Orientation.signs 32 0x96839382635298329361321093b831b853a8a3b7b3a79385b19492548154ba61b361a361312053a8b198b896b496b196a195a985a68582654265816531652165619498648564a954a65496549154)) = box30300_15_gram51_run0 := by decide +kernel

private def box30300_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram51_run0.bind (run row30300Orientation.signs 7 0x96839382635298329361321093b8))).map Grid.toRows)
private def box30300_15_gram51_run32 : Option (Grid 12) := box30300_15_gram51_run32Rows.map Grid.ofRows
private theorem box30300_15_gram51_run32_eq : (box30300_15_gram51_run0.bind (run row30300Orientation.signs 7 0x96839382635298329361321093b8)) = box30300_15_gram51_run32 := by decide +kernel

private theorem box30300_15_gram51_run : box30300_15_gram49_right.bind (run row30300Orientation.signs 39 0x96839382635298329361321093b831b853a8a3b7b3a79385b19492548154ba61b361a361312053a8b198b896b496b196a195a985a68582654265816531652165619498648564a954a65496549154) = box30300_15_gram51_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x96839382635298329361321093b831b853a8a3b7b3a79385b19492548154ba61b361a361312053a8b198b896b496b196a195a985a68582654265816531652165619498648564a954a65496549154 box30300_15_gram51_run0_eq (box30300_15_gram51_run32_eq)

def box30300_15_gram51 : Tree 12 := .close 39 0x96839382635298329361321093b831b853a8a3b7b3a79385b19492548154ba61b361a361312053a8b198b896b496b196a195a985a68582654265816531652165619498648564a954a65496549154
private theorem box30300_15_gram51_checked : box30300_15_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram51_run (by decide +kernel)

def box30300_15_gram49 : Tree 12 := .split 14 0x53a8a365a964536131205386a6853165216553848564965461545362 4 5 (86475744964556) box30300_15_gram50 box30300_15_gram51
private theorem box30300_15_gram49_checked : box30300_15_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram49_run box30300_15_gram49_left_eq box30300_15_gram49_right_eq box30300_15_gram50_checked box30300_15_gram51_checked

private def box30300_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram48_right.bind (run row30300Orientation.signs 26 0x743272a47432321043653165a942536153a85398a2659254a3619361312093b8a68574654265b165216598648564a65496546154))).map Grid.toRows)
private def box30300_15_gram52_run0 : Option (Grid 12) := box30300_15_gram52_run0Rows.map Grid.ofRows
private theorem box30300_15_gram52_run0_eq : (box30300_15_gram48_right.bind (run row30300Orientation.signs 26 0x743272a47432321043653165a942536153a85398a2659254a3619361312093b8a68574654265b165216598648564a65496546154)) = box30300_15_gram52_run0 := by decide +kernel

private theorem box30300_15_gram52_run : box30300_15_gram48_right.bind (run row30300Orientation.signs 26 0x743272a47432321043653165a942536153a85398a2659254a3619361312093b8a68574654265b165216598648564a65496546154) = box30300_15_gram52_run0 :=
  box30300_15_gram52_run0_eq

private def box30300_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram52_run0 0 0 4 5 (86475744964556) false).map Grid.toRows)
private def box30300_15_gram52_left : Option (Grid 12) := box30300_15_gram52_leftRows.map Grid.ofRows
private theorem box30300_15_gram52_left_eq : splitChild? row30300Orientation.signs box30300_15_gram52_run0 0 0 4 5 (86475744964556) false = box30300_15_gram52_left := by decide +kernel

private def box30300_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram52_run0 0 0 4 5 (86475744964556) true).map Grid.toRows)
private def box30300_15_gram52_right : Option (Grid 12) := box30300_15_gram52_rightRows.map Grid.ofRows
private theorem box30300_15_gram52_right_eq : splitChild? row30300Orientation.signs box30300_15_gram52_run0 0 0 4 5 (86475744964556) true = box30300_15_gram52_right := by decide +kernel

private def box30300_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram52_left.bind (run row30300Orientation.signs 32 0x32b9b286b89382939382321093b831b8b398b3a793b66385a36593825362ba613210b3a73165b19492548154ba61a361312053a8b896b496b1968196a195a985a68582654265216598648564a954965491546154))).map Grid.toRows)
private def box30300_15_gram53_run0 : Option (Grid 12) := box30300_15_gram53_run0Rows.map Grid.ofRows
private theorem box30300_15_gram53_run0_eq : (box30300_15_gram52_left.bind (run row30300Orientation.signs 32 0x32b9b286b89382939382321093b831b8b398b3a793b66385a36593825362ba613210b3a73165b19492548154ba61a361312053a8b896b496b1968196a195a985a68582654265216598648564a954965491546154)) = box30300_15_gram53_run0 := by decide +kernel

private def box30300_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram53_run0.bind (run row30300Orientation.signs 10 0x32b9b286b89382939382321093b831b8b398b3a7))).map Grid.toRows)
private def box30300_15_gram53_run32 : Option (Grid 12) := box30300_15_gram53_run32Rows.map Grid.ofRows
private theorem box30300_15_gram53_run32_eq : (box30300_15_gram53_run0.bind (run row30300Orientation.signs 10 0x32b9b286b89382939382321093b831b8b398b3a7)) = box30300_15_gram53_run32 := by decide +kernel

private theorem box30300_15_gram53_run : box30300_15_gram52_left.bind (run row30300Orientation.signs 42 0x32b9b286b89382939382321093b831b8b398b3a793b66385a36593825362ba613210b3a73165b19492548154ba61a361312053a8b896b496b1968196a195a985a68582654265216598648564a954965491546154) = box30300_15_gram53_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x32b9b286b89382939382321093b831b8b398b3a793b66385a36593825362ba613210b3a73165b19492548154ba61a361312053a8b896b496b1968196a195a985a68582654265216598648564a954965491546154 box30300_15_gram53_run0_eq (box30300_15_gram53_run32_eq)

def box30300_15_gram53 : Tree 12 := .close 42 0x32b9b286b89382939382321093b831b8b398b3a793b66385a36593825362ba613210b3a73165b19492548154ba61a361312053a8b896b496b1968196a195a985a68582654265216598648564a954965491546154
private theorem box30300_15_gram53_checked : box30300_15_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram53_run (by decide +kernel)

private def box30300_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram52_right.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254815497327432a36193613120321053a8b598b298b4968196a195a985a685938574654365826542653165216572a498648564a954a6549654a254925491546154))).map Grid.toRows)
private def box30300_15_gram54_run0 : Option (Grid 12) := box30300_15_gram54_run0Rows.map Grid.ofRows
private theorem box30300_15_gram54_run0_eq : (box30300_15_gram52_right.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254815497327432a36193613120321053a8b598b298b4968196a195a985a685938574654365826542653165216572a498648564a954a6549654a254925491546154)) = box30300_15_gram54_run0 := by decide +kernel

private def box30300_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run0.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254))).map Grid.toRows)
private def box30300_15_gram54_run32 : Option (Grid 12) := box30300_15_gram54_run32Rows.map Grid.ofRows
private theorem box30300_15_gram54_run32_eq : (box30300_15_gram54_run0.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254)) = box30300_15_gram54_run32 := by decide +kernel

private def box30300_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run32.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a49382))).map Grid.toRows)
private def box30300_15_gram54_run64 : Option (Grid 12) := box30300_15_gram54_run64Rows.map Grid.ofRows
private theorem box30300_15_gram54_run64_eq : (box30300_15_gram54_run32.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a49382)) = box30300_15_gram54_run64 := by decide +kernel

private def box30300_15_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run64.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a482937183938243825362))).map Grid.toRows)
private def box30300_15_gram54_run96 : Option (Grid 12) := box30300_15_gram54_run96Rows.map Grid.ofRows
private theorem box30300_15_gram54_run96_eq : (box30300_15_gram54_run64.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a482937183938243825362)) = box30300_15_gram54_run96 := by decide +kernel

private def box30300_15_gram54_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run96.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b96398))).map Grid.toRows)
private def box30300_15_gram54_run128 : Option (Grid 12) := box30300_15_gram54_run128Rows.map Grid.ofRows
private theorem box30300_15_gram54_run128_eq : (box30300_15_gram54_run96.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b96398)) = box30300_15_gram54_run128 := by decide +kernel

private def box30300_15_gram54_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run128.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a4829372637163))).map Grid.toRows)
private def box30300_15_gram54_run160 : Option (Grid 12) := box30300_15_gram54_run160Rows.map Grid.ofRows
private theorem box30300_15_gram54_run160_eq : (box30300_15_gram54_run128.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a4829372637163)) = box30300_15_gram54_run160 := by decide +kernel

private def box30300_15_gram54_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run160.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195))).map Grid.toRows)
private def box30300_15_gram54_run192 : Option (Grid 12) := box30300_15_gram54_run192Rows.map Grid.ofRows
private theorem box30300_15_gram54_run192_eq : (box30300_15_gram54_run160.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195)) = box30300_15_gram54_run192 := by decide +kernel

private def box30300_15_gram54_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run192.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a7))).map Grid.toRows)
private def box30300_15_gram54_run224 : Option (Grid 12) := box30300_15_gram54_run224Rows.map Grid.ofRows
private theorem box30300_15_gram54_run224_eq : (box30300_15_gram54_run192.bind (run row30300Orientation.signs 32 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a7)) = box30300_15_gram54_run224 := by decide +kernel

private def box30300_15_gram54_run256Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_run224.bind (run row30300Orientation.signs 5 0x85ba87b974b975a863a8))).map Grid.toRows)
private def box30300_15_gram54_run256 : Option (Grid 12) := box30300_15_gram54_run256Rows.map Grid.ofRows
private theorem box30300_15_gram54_run256_eq : (box30300_15_gram54_run224.bind (run row30300Orientation.signs 5 0x85ba87b974b975a863a8)) = box30300_15_gram54_run256 := by decide +kernel

private theorem box30300_15_gram54_run : box30300_15_gram52_right.bind (run row30300Orientation.signs 261 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254815497327432a36193613120321053a8b598b298b4968196a195a985a685938574654365826542653165216572a498648564a954a6549654a254925491546154) = box30300_15_gram54_run256 :=
  run_from_eq row30300Orientation.signs 32 229 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254815497327432a36193613120321053a8b598b298b4968196a195a985a685938574654365826542653165216572a498648564a954a6549654a254925491546154 box30300_15_gram54_run0_eq (run_from_eq row30300Orientation.signs 32 197 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254 box30300_15_gram54_run32_eq (run_from_eq row30300Orientation.signs 32 165 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a49382 box30300_15_gram54_run64_eq (run_from_eq row30300Orientation.signs 32 133 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a482937183938243825362 box30300_15_gram54_run96_eq (run_from_eq row30300Orientation.signs 32 101 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b96398 box30300_15_gram54_run128_eq (run_from_eq row30300Orientation.signs 32 69 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a4829372637163 box30300_15_gram54_run160_eq (run_from_eq row30300Orientation.signs 32 37 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195 box30300_15_gram54_run192_eq (run_from_eq row30300Orientation.signs 32 5 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a7 box30300_15_gram54_run224_eq (box30300_15_gram54_run256_eq))))))))

private def box30300_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram54_run256 0 0 5 6 (83007127160405) false).map Grid.toRows)
private def box30300_15_gram54_left : Option (Grid 12) := box30300_15_gram54_leftRows.map Grid.ofRows
private theorem box30300_15_gram54_left_eq : splitChild? row30300Orientation.signs box30300_15_gram54_run256 0 0 5 6 (83007127160405) false = box30300_15_gram54_left := by decide +kernel

private def box30300_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram54_run256 0 0 5 6 (83007127160405) true).map Grid.toRows)
private def box30300_15_gram54_right : Option (Grid 12) := box30300_15_gram54_rightRows.map Grid.ofRows
private theorem box30300_15_gram54_right_eq : splitChild? row30300Orientation.signs box30300_15_gram54_run256 0 0 5 6 (83007127160405) true = box30300_15_gram54_right := by decide +kernel

private def box30300_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_left.bind (run row30300Orientation.signs 8 0x876575a4758385738753536276b13210))).map Grid.toRows)
private def box30300_15_gram55_run0 : Option (Grid 12) := box30300_15_gram55_run0Rows.map Grid.ofRows
private theorem box30300_15_gram55_run0_eq : (box30300_15_gram54_left.bind (run row30300Orientation.signs 8 0x876575a4758385738753536276b13210)) = box30300_15_gram55_run0 := by decide +kernel

private theorem box30300_15_gram55_run : box30300_15_gram54_left.bind (run row30300Orientation.signs 8 0x876575a4758385738753536276b13210) = box30300_15_gram55_run0 :=
  box30300_15_gram55_run0_eq

def box30300_15_gram55 : Tree 12 := .close 8 0x876575a4758385738753536276b13210
private theorem box30300_15_gram55_checked : box30300_15_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram55_run (by decide +kernel)

private def box30300_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram54_right.bind (run row30300Orientation.signs 3 0x875353623210))).map Grid.toRows)
private def box30300_15_gram56_run0 : Option (Grid 12) := box30300_15_gram56_run0Rows.map Grid.ofRows
private theorem box30300_15_gram56_run0_eq : (box30300_15_gram54_right.bind (run row30300Orientation.signs 3 0x875353623210)) = box30300_15_gram56_run0 := by decide +kernel

private theorem box30300_15_gram56_run : box30300_15_gram54_right.bind (run row30300Orientation.signs 3 0x875353623210) = box30300_15_gram56_run0 :=
  box30300_15_gram56_run0_eq

def box30300_15_gram56 : Tree 12 := .close 3 0x875353623210
private theorem box30300_15_gram56_checked : box30300_15_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram56_run (by decide +kernel)

def box30300_15_gram54 : Tree 12 := .split 261 0x85ba87b974b975a863a853a8b598a3b7a486317697a587a57195a985a685b385a36575637163b8535362973276b176a1ba71a671ba61b361321085ba87b975a863a853a8b59893b7b3a77196317687a5a195a985a685b385a36572a4a954756372637163938253629732743276b1ba71a671ba61321085ba87b974b975a863a893b7b3a77196a486a195b385a365316572a4a95482937263716393824382536297328732743276b1ba71a671321087b974b963a893b7b3a77196a486b385a365316572a482937263716393824382536297327432a6b176b1ba71321074b9639893b7b3a77196b385a365316572a487a38293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a48293726371639382438253629732743276b1ba71321074b9639893b7b3a77196b385a365316572a4829371839382438253629732743276b1321087b974b9639893b7b3a7b385a365316572a47183716393824382536297327432321087b976b974b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a772b6b385a365316572a44392938253629732ba619361321074b963a8b29872b6b2969385a265316572a4b1949254815497327432a36193613120321053a8b598b298b4968196a195a985a685938574654365826542653165216572a498648564a954a6549654a254925491546154 5 6 (83007127160405) box30300_15_gram55 box30300_15_gram56
private theorem box30300_15_gram54_checked : box30300_15_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram54_run box30300_15_gram54_left_eq box30300_15_gram54_right_eq box30300_15_gram55_checked box30300_15_gram56_checked

def box30300_15_gram52 : Tree 12 := .split 26 0x743272a47432321043653165a942536153a85398a2659254a3619361312093b8a68574654265b165216598648564a65496546154 4 5 (86475744964556) box30300_15_gram53 box30300_15_gram54
private theorem box30300_15_gram52_checked : box30300_15_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram52_run box30300_15_gram52_left_eq box30300_15_gram52_right_eq box30300_15_gram53_checked box30300_15_gram54_checked

def box30300_15_gram48 : Tree 12 := .split 2 0xb594a654 5 6 (78177058505241) box30300_15_gram49 box30300_15_gram52
private theorem box30300_15_gram48_checked : box30300_15_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram48_run box30300_15_gram48_left_eq box30300_15_gram48_right_eq box30300_15_gram49_checked box30300_15_gram52_checked

def box30300_15_gram40 : Tree 12 := .split 2 0x21944265 4 5 (81330347418106) box30300_15_gram41 box30300_15_gram48
theorem box30300_15_gram40_checked : box30300_15_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram40_run box30300_15_gram40_left_eq box30300_15_gram40_right_eq box30300_15_gram41_checked box30300_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
