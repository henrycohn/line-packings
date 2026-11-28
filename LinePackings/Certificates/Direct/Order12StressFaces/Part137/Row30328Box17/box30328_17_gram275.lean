module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram267_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_17_gram275_run0 : Option (Grid 12) := box30328_17_gram275_run0Rows.map Grid.ofRows
private theorem box30328_17_gram275_run0_eq : (box30328_17_gram267_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_17_gram275_run0 := by decide +kernel

private theorem box30328_17_gram275_run : box30328_17_gram267_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_17_gram275_run0 :=
  box30328_17_gram275_run0_eq

private def box30328_17_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram275_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram275_left : Option (Grid 12) := box30328_17_gram275_leftRows.map Grid.ofRows
private theorem box30328_17_gram275_left_eq : splitChild? row30328Orientation.signs box30328_17_gram275_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram275_left := by decide +kernel

private def box30328_17_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram275_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram275_right : Option (Grid 12) := box30328_17_gram275_rightRows.map Grid.ofRows
private theorem box30328_17_gram275_right_eq : splitChild? row30328Orientation.signs box30328_17_gram275_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram275_right := by decide +kernel

private def box30328_17_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram275_left.bind (run row30328Orientation.signs 10 0x6372327072b5b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram276_run0 : Option (Grid 12) := box30328_17_gram276_run0Rows.map Grid.ofRows
private theorem box30328_17_gram276_run0_eq : (box30328_17_gram275_left.bind (run row30328Orientation.signs 10 0x6372327072b5b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_17_gram276_run0 := by decide +kernel

private theorem box30328_17_gram276_run : box30328_17_gram275_left.bind (run row30328Orientation.signs 10 0x6372327072b5b2a072a0a0b5b052b2a5b0a5ba75) = box30328_17_gram276_run0 :=
  box30328_17_gram276_run0_eq

private def box30328_17_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram276_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram276_left : Option (Grid 12) := box30328_17_gram276_leftRows.map Grid.ofRows
private theorem box30328_17_gram276_left_eq : splitChild? row30328Orientation.signs box30328_17_gram276_run0 0 0 0 7 (103422215487222) false = box30328_17_gram276_left := by decide +kernel

private def box30328_17_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram276_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram276_right : Option (Grid 12) := box30328_17_gram276_rightRows.map Grid.ofRows
private theorem box30328_17_gram276_right_eq : splitChild? row30328Orientation.signs box30328_17_gram276_run0 0 0 0 7 (103422215487222) true = box30328_17_gram276_right := by decide +kernel

private def box30328_17_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram276_left.bind (run row30328Orientation.signs 31 0xa072b052b2a072a072b5a072b2a072b5a072b052b2a072a072b5a072b052b2a072b5a072b052b2a072a0a072b05272b5b2a0a072b05272b5b2a072a0b052))).map Grid.toRows)
private def box30328_17_gram277_run0 : Option (Grid 12) := box30328_17_gram277_run0Rows.map Grid.ofRows
private theorem box30328_17_gram277_run0_eq : (box30328_17_gram276_left.bind (run row30328Orientation.signs 31 0xa072b052b2a072a072b5a072b2a072b5a072b052b2a072a072b5a072b052b2a072b5a072b052b2a072a0a072b05272b5b2a0a072b05272b5b2a072a0b052)) = box30328_17_gram277_run0 := by decide +kernel

private theorem box30328_17_gram277_run : box30328_17_gram276_left.bind (run row30328Orientation.signs 31 0xa072b052b2a072a072b5a072b2a072b5a072b052b2a072a072b5a072b052b2a072b5a072b052b2a072a0a072b05272b5b2a0a072b05272b5b2a072a0b052) = box30328_17_gram277_run0 :=
  box30328_17_gram277_run0_eq

private def box30328_17_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram277_run0 0 0 0 5 (172549276029679) false).map Grid.toRows)
private def box30328_17_gram277_left : Option (Grid 12) := box30328_17_gram277_leftRows.map Grid.ofRows
private theorem box30328_17_gram277_left_eq : splitChild? row30328Orientation.signs box30328_17_gram277_run0 0 0 0 5 (172549276029679) false = box30328_17_gram277_left := by decide +kernel

private def box30328_17_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram277_run0 0 0 0 5 (172549276029679) true).map Grid.toRows)
private def box30328_17_gram277_right : Option (Grid 12) := box30328_17_gram277_rightRows.map Grid.ofRows
private theorem box30328_17_gram277_right_eq : splitChild? row30328Orientation.signs box30328_17_gram277_run0 0 0 0 5 (172549276029679) true = box30328_17_gram277_right := by decide +kernel

private def box30328_17_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram277_left.bind (run row30328Orientation.signs 32 0x807387628052853272a082b686738253637063b8b3a58673827387536072b352a051531032106370317072b5a0b571a5a17231726072b05271b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_17_gram278_run0 : Option (Grid 12) := box30328_17_gram278_run0Rows.map Grid.ofRows
private theorem box30328_17_gram278_run0_eq : (box30328_17_gram277_left.bind (run row30328Orientation.signs 32 0x807387628052853272a082b686738253637063b8b3a58673827387536072b352a051531032106370317072b5a0b571a5a17231726072b05271b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_17_gram278_run0 := by decide +kernel

private def box30328_17_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram278_run0.bind (run row30328Orientation.signs 11 0x807387628052853272a082b686738253637063b8b3a5))).map Grid.toRows)
private def box30328_17_gram278_run32 : Option (Grid 12) := box30328_17_gram278_run32Rows.map Grid.ofRows
private theorem box30328_17_gram278_run32_eq : (box30328_17_gram278_run0.bind (run row30328Orientation.signs 11 0x807387628052853272a082b686738253637063b8b3a5)) = box30328_17_gram278_run32 := by decide +kernel

private theorem box30328_17_gram278_run : box30328_17_gram277_left.bind (run row30328Orientation.signs 43 0x807387628052853272a082b686738253637063b8b3a58673827387536072b352a051531032106370317072b5a0b571a5a17231726072b05271b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_17_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x807387628052853272a082b686738253637063b8b3a58673827387536072b352a051531032106370317072b5a0b571a5a17231726072b05271b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150 box30328_17_gram278_run0_eq (box30328_17_gram278_run32_eq)

def box30328_17_gram278 : Tree 12 := .close 43 0x807387628052853272a082b686738253637063b8b3a58673827387536072b352a051531032106370317072b5a0b571a5a17231726072b05271b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150
private theorem box30328_17_gram278_checked : box30328_17_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram278_run (by decide +kernel)

private def box30328_17_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram277_right.bind (run row30328Orientation.signs 32 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370b310b0a5807331726072b052a05187b0a1b071b0b2a072a0327072b5a0b571a5b0a58073a853b052a05187b0a1b0b2a072a08230a0b5b0a58073537032702150))).map Grid.toRows)
private def box30328_17_gram279_run0 : Option (Grid 12) := box30328_17_gram279_run0Rows.map Grid.ofRows
private theorem box30328_17_gram279_run0_eq : (box30328_17_gram277_right.bind (run row30328Orientation.signs 32 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370b310b0a5807331726072b052a05187b0a1b071b0b2a072a0327072b5a0b571a5b0a58073a853b052a05187b0a1b0b2a072a08230a0b5b0a58073537032702150)) = box30328_17_gram279_run0 := by decide +kernel

private def box30328_17_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram279_run0.bind (run row30328Orientation.signs 32 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370))).map Grid.toRows)
private def box30328_17_gram279_run32 : Option (Grid 12) := box30328_17_gram279_run32Rows.map Grid.ofRows
private theorem box30328_17_gram279_run32_eq : (box30328_17_gram279_run0.bind (run row30328Orientation.signs 32 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370)) = box30328_17_gram279_run32 := by decide +kernel

private def box30328_17_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram279_run32.bind (run row30328Orientation.signs 20 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6))).map Grid.toRows)
private def box30328_17_gram279_run64 : Option (Grid 12) := box30328_17_gram279_run64Rows.map Grid.ofRows
private theorem box30328_17_gram279_run64_eq : (box30328_17_gram279_run32.bind (run row30328Orientation.signs 20 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6)) = box30328_17_gram279_run64 := by decide +kernel

private theorem box30328_17_gram279_run : box30328_17_gram277_right.bind (run row30328Orientation.signs 84 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370b310b0a5807331726072b052a05187b0a1b071b0b2a072a0327072b5a0b571a5b0a58073a853b052a05187b0a1b0b2a072a08230a0b5b0a58073537032702150) = box30328_17_gram279_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370b310b0a5807331726072b052a05187b0a1b071b0b2a072a0327072b5a0b571a5b0a58073a853b052a05187b0a1b0b2a072a08230a0b5b0a58073537032702150 box30328_17_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370 box30328_17_gram279_run32_eq (box30328_17_gram279_run64_eq))

def box30328_17_gram279 : Tree 12 := .close 84 0x7680867087608730763063b887658073607386536572607287628052653272a06520b31063b882b6a2b5b3a5b1a5b0a5867387538253a051a1b0b2a082a06370b3105310321063b8a0b5867380736072b052a051317063b8a8b787b0a1b071b0b2a072a086706370b310b0a5807331726072b052a05187b0a1b071b0b2a072a0327072b5a0b571a5b0a58073a853b052a05187b0a1b0b2a072a08230a0b5b0a58073537032702150
private theorem box30328_17_gram279_checked : box30328_17_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram277_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram279_run (by decide +kernel)

def box30328_17_gram277 : Tree 12 := .split 31 0xa072b052b2a072a072b5a072b2a072b5a072b052b2a072a072b5a072b052b2a072b5a072b052b2a072a0a072b05272b5b2a0a072b05272b5b2a072a0b052 0 5 (172549276029679) box30328_17_gram278 box30328_17_gram279
private theorem box30328_17_gram277_checked : box30328_17_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram277_run box30328_17_gram277_left_eq box30328_17_gram277_right_eq box30328_17_gram278_checked box30328_17_gram279_checked

private def box30328_17_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram276_right.bind (run row30328Orientation.signs 16 0x71a53172a1b03270a8b772b5a0b571a5b05287b0a1b0b2a072a0b0a5a073b052))).map Grid.toRows)
private def box30328_17_gram280_run0 : Option (Grid 12) := box30328_17_gram280_run0Rows.map Grid.ofRows
private theorem box30328_17_gram280_run0_eq : (box30328_17_gram276_right.bind (run row30328Orientation.signs 16 0x71a53172a1b03270a8b772b5a0b571a5b05287b0a1b0b2a072a0b0a5a073b052)) = box30328_17_gram280_run0 := by decide +kernel

private theorem box30328_17_gram280_run : box30328_17_gram276_right.bind (run row30328Orientation.signs 16 0x71a53172a1b03270a8b772b5a0b571a5b05287b0a1b0b2a072a0b0a5a073b052) = box30328_17_gram280_run0 :=
  box30328_17_gram280_run0_eq

private def box30328_17_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram280_run0 0 0 0 5 (172549276029679) false).map Grid.toRows)
private def box30328_17_gram280_left : Option (Grid 12) := box30328_17_gram280_leftRows.map Grid.ofRows
private theorem box30328_17_gram280_left_eq : splitChild? row30328Orientation.signs box30328_17_gram280_run0 0 0 0 5 (172549276029679) false = box30328_17_gram280_left := by decide +kernel

private def box30328_17_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram280_run0 0 0 0 5 (172549276029679) true).map Grid.toRows)
private def box30328_17_gram280_right : Option (Grid 12) := box30328_17_gram280_rightRows.map Grid.ofRows
private theorem box30328_17_gram280_right_eq : splitChild? row30328Orientation.signs box30328_17_gram280_run0 0 0 0 5 (172549276029679) true = box30328_17_gram280_right := by decide +kernel

private def box30328_17_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram280_left.bind (run row30328Orientation.signs 25 0x852082b68673807387628052637063b882b6825372a086708273807387536072b31053103210317071303172b05221507130))).map Grid.toRows)
private def box30328_17_gram281_run0 : Option (Grid 12) := box30328_17_gram281_run0Rows.map Grid.ofRows
private theorem box30328_17_gram281_run0_eq : (box30328_17_gram280_left.bind (run row30328Orientation.signs 25 0x852082b68673807387628052637063b882b6825372a086708273807387536072b31053103210317071303172b05221507130)) = box30328_17_gram281_run0 := by decide +kernel

private theorem box30328_17_gram281_run : box30328_17_gram280_left.bind (run row30328Orientation.signs 25 0x852082b68673807387628052637063b882b6825372a086708273807387536072b31053103210317071303172b05221507130) = box30328_17_gram281_run0 :=
  box30328_17_gram281_run0_eq

def box30328_17_gram281 : Tree 12 := .close 25 0x852082b68673807387628052637063b882b6825372a086708273807387536072b31053103210317071303172b05221507130
private theorem box30328_17_gram281_checked : box30328_17_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram280_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram281_run (by decide +kernel)

private def box30328_17_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram280_right.bind (run row30328Orientation.signs 26 0x852082b680b680738253876286b086a082a082b6a2b5a0b5b0a58073a8538753a672a3726072b052b27153703270725071502150))).map Grid.toRows)
private def box30328_17_gram282_run0 : Option (Grid 12) := box30328_17_gram282_run0Rows.map Grid.ofRows
private theorem box30328_17_gram282_run0_eq : (box30328_17_gram280_right.bind (run row30328Orientation.signs 26 0x852082b680b680738253876286b086a082a082b6a2b5a0b5b0a58073a8538753a672a3726072b052b27153703270725071502150)) = box30328_17_gram282_run0 := by decide +kernel

private theorem box30328_17_gram282_run : box30328_17_gram280_right.bind (run row30328Orientation.signs 26 0x852082b680b680738253876286b086a082a082b6a2b5a0b5b0a58073a8538753a672a3726072b052b27153703270725071502150) = box30328_17_gram282_run0 :=
  box30328_17_gram282_run0_eq

def box30328_17_gram282 : Tree 12 := .close 26 0x852082b680b680738253876286b086a082a082b6a2b5a0b5b0a58073a8538753a672a3726072b052b27153703270725071502150
private theorem box30328_17_gram282_checked : box30328_17_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram282_run (by decide +kernel)

def box30328_17_gram280 : Tree 12 := .split 16 0x71a53172a1b03270a8b772b5a0b571a5b05287b0a1b0b2a072a0b0a5a073b052 0 5 (172549276029679) box30328_17_gram281 box30328_17_gram282
private theorem box30328_17_gram280_checked : box30328_17_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram276_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram280_run box30328_17_gram280_left_eq box30328_17_gram280_right_eq box30328_17_gram281_checked box30328_17_gram282_checked

def box30328_17_gram276 : Tree 12 := .split 10 0x6372327072b5b2a072a0a0b5b052b2a5b0a5ba75 0 7 (103422215487222) box30328_17_gram277 box30328_17_gram280
private theorem box30328_17_gram276_checked : box30328_17_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram275_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram276_run box30328_17_gram276_left_eq box30328_17_gram276_right_eq box30328_17_gram277_checked box30328_17_gram280_checked

private def box30328_17_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram275_right.bind (run row30328Orientation.signs 10 0xa0b5807372a065a7b3a7b0a787b5a1b5a0b5ba75))).map Grid.toRows)
private def box30328_17_gram283_run0 : Option (Grid 12) := box30328_17_gram283_run0Rows.map Grid.ofRows
private theorem box30328_17_gram283_run0_eq : (box30328_17_gram275_right.bind (run row30328Orientation.signs 10 0xa0b5807372a065a7b3a7b0a787b5a1b5a0b5ba75)) = box30328_17_gram283_run0 := by decide +kernel

private theorem box30328_17_gram283_run : box30328_17_gram275_right.bind (run row30328Orientation.signs 10 0xa0b5807372a065a7b3a7b0a787b5a1b5a0b5ba75) = box30328_17_gram283_run0 :=
  box30328_17_gram283_run0_eq

private def box30328_17_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram283_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram283_left : Option (Grid 12) := box30328_17_gram283_leftRows.map Grid.ofRows
private theorem box30328_17_gram283_left_eq : splitChild? row30328Orientation.signs box30328_17_gram283_run0 0 0 0 7 (103422215487222) false = box30328_17_gram283_left := by decide +kernel

private def box30328_17_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram283_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram283_right : Option (Grid 12) := box30328_17_gram283_rightRows.map Grid.ofRows
private theorem box30328_17_gram283_right_eq : splitChild? row30328Orientation.signs box30328_17_gram283_run0 0 0 0 7 (103422215487222) true = box30328_17_gram283_right := by decide +kernel

private def box30328_17_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram283_left.bind (run row30328Orientation.signs 32 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0327071303120b2a771a5a172a07272a03270713072b571a5a0723120b2a772b572a03270b2a7a072a1b072a0a07272a072b5a0b56372b0523270b2a7b0a772a0))).map Grid.toRows)
private def box30328_17_gram284_run0 : Option (Grid 12) := box30328_17_gram284_run0Rows.map Grid.ofRows
private theorem box30328_17_gram284_run0_eq : (box30328_17_gram283_left.bind (run row30328Orientation.signs 32 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0327071303120b2a771a5a172a07272a03270713072b571a5a0723120b2a772b572a03270b2a7a072a1b072a0a07272a072b5a0b56372b0523270b2a7b0a772a0)) = box30328_17_gram284_run0 := by decide +kernel

private def box30328_17_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram284_run0.bind (run row30328Orientation.signs 28 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0))).map Grid.toRows)
private def box30328_17_gram284_run32 : Option (Grid 12) := box30328_17_gram284_run32Rows.map Grid.ofRows
private theorem box30328_17_gram284_run32_eq : (box30328_17_gram284_run0.bind (run row30328Orientation.signs 28 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0)) = box30328_17_gram284_run32 := by decide +kernel

private theorem box30328_17_gram284_run : box30328_17_gram283_left.bind (run row30328Orientation.signs 60 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0327071303120b2a771a5a172a07272a03270713072b571a5a0723120b2a772b572a03270b2a7a072a1b072a0a07272a072b5a0b56372b0523270b2a7b0a772a0) = box30328_17_gram284_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0327071303120b2a771a5a172a07272a03270713072b571a5a0723120b2a772b572a03270b2a7a072a1b072a0a07272a072b5a0b56372b0523270b2a7b0a772a0 box30328_17_gram284_run0_eq (box30328_17_gram284_run32_eq)

private def box30328_17_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram284_run32 0 0 0 5 (172549276029679) false).map Grid.toRows)
private def box30328_17_gram284_left : Option (Grid 12) := box30328_17_gram284_leftRows.map Grid.ofRows
private theorem box30328_17_gram284_left_eq : splitChild? row30328Orientation.signs box30328_17_gram284_run32 0 0 0 5 (172549276029679) false = box30328_17_gram284_left := by decide +kernel

private def box30328_17_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram284_run32 0 0 0 5 (172549276029679) true).map Grid.toRows)
private def box30328_17_gram284_right : Option (Grid 12) := box30328_17_gram284_rightRows.map Grid.ofRows
private theorem box30328_17_gram284_right_eq : splitChild? row30328Orientation.signs box30328_17_gram284_run32 0 0 0 5 (172549276029679) true = box30328_17_gram284_right := by decide +kernel

private def box30328_17_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram284_left.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a032a08730a8b782b680b6a2b5867587656572a372a0726072b052b271b071a05171b032707210a2b572b5b1a571a5a175a172b052b2717120721071a5a1722150))).map Grid.toRows)
private def box30328_17_gram285_run0 : Option (Grid 12) := box30328_17_gram285_run0Rows.map Grid.ofRows
private theorem box30328_17_gram285_run0_eq : (box30328_17_gram284_left.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a032a08730a8b782b680b6a2b5867587656572a372a0726072b052b271b071a05171b032707210a2b572b5b1a571a5a175a172b052b2717120721071a5a1722150)) = box30328_17_gram285_run0 := by decide +kernel

private def box30328_17_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram285_run0.bind (run row30328Orientation.signs 16 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a0))).map Grid.toRows)
private def box30328_17_gram285_run32 : Option (Grid 12) := box30328_17_gram285_run32Rows.map Grid.ofRows
private theorem box30328_17_gram285_run32_eq : (box30328_17_gram285_run0.bind (run row30328Orientation.signs 16 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a0)) = box30328_17_gram285_run32 := by decide +kernel

private theorem box30328_17_gram285_run : box30328_17_gram284_left.bind (run row30328Orientation.signs 48 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a032a08730a8b782b680b6a2b5867587656572a372a0726072b052b271b071a05171b032707210a2b572b5b1a571a5a175a172b052b2717120721071a5a1722150) = box30328_17_gram285_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a032a08730a8b782b680b6a2b5867587656572a372a0726072b052b271b071a05171b032707210a2b572b5b1a571a5a175a172b052b2717120721071a5a1722150 box30328_17_gram285_run0_eq (box30328_17_gram285_run32_eq)

def box30328_17_gram285 : Tree 12 := .close 48 0x652060b8658780b686758765807365726072b0528732b271b07171b082a072a032a08730a8b782b680b6a2b5867587656572a372a0726072b052b271b071a05171b032707210a2b572b5b1a571a5a175a172b052b2717120721071a5a1722150
private theorem box30328_17_gram285_checked : box30328_17_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram284_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram285_run (by decide +kernel)

private def box30328_17_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram284_right.bind (run row30328Orientation.signs 32 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5a1723172b052b271b07172a0327071306520a2b572b5a0b5b1a571a5a17231726072b052b27172a032707130312072b5a0b571a5b0a5a172b052327021507130))).map Grid.toRows)
private def box30328_17_gram286_run0 : Option (Grid 12) := box30328_17_gram286_run0Rows.map Grid.ofRows
private theorem box30328_17_gram286_run0_eq : (box30328_17_gram284_right.bind (run row30328Orientation.signs 32 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5a1723172b052b271b07172a0327071306520a2b572b5a0b5b1a571a5a17231726072b052b27172a032707130312072b5a0b571a5b0a5a172b052327021507130)) = box30328_17_gram286_run0 := by decide +kernel

private def box30328_17_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram286_run0.bind (run row30328Orientation.signs 32 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5))).map Grid.toRows)
private def box30328_17_gram286_run32 : Option (Grid 12) := box30328_17_gram286_run32Rows.map Grid.ofRows
private theorem box30328_17_gram286_run32_eq : (box30328_17_gram286_run0.bind (run row30328Orientation.signs 32 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5)) = box30328_17_gram286_run32 := by decide +kernel

private def box30328_17_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram286_run32.bind (run row30328Orientation.signs 20 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073))).map Grid.toRows)
private def box30328_17_gram286_run64 : Option (Grid 12) := box30328_17_gram286_run64Rows.map Grid.ofRows
private theorem box30328_17_gram286_run64_eq : (box30328_17_gram286_run32.bind (run row30328Orientation.signs 20 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073)) = box30328_17_gram286_run64 := by decide +kernel

private theorem box30328_17_gram286_run : box30328_17_gram284_right.bind (run row30328Orientation.signs 84 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5a1723172b052b271b07172a0327071306520a2b572b5a0b5b1a571a5a17231726072b052b27172a032707130312072b5a0b571a5b0a5a172b052327021507130) = box30328_17_gram286_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5a1723172b052b271b07172a0327071306520a2b572b5a0b5b1a571a5a17231726072b052b27172a032707130312072b5a0b571a5b0a5a172b052327021507130 box30328_17_gram286_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5 box30328_17_gram286_run32_eq (box30328_17_gram286_run64_eq))

def box30328_17_gram286 : Tree 12 := .close 84 0x827676857285867587658763726382538732653282a072a06370873063b8a8b782b680b686738073a85387536072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a1756572a0726072b052b271b07131707130b3107210a2b572b5b1a571a5a1723172b052b271b07172a0327071306520a2b572b5a0b5b1a571a5a17231726072b052b27172a032707130312072b5a0b571a5b0a5a172b052327021507130
private theorem box30328_17_gram286_checked : box30328_17_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram284_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram286_run (by decide +kernel)

def box30328_17_gram284 : Tree 12 := .split 60 0xb2a772b5317272a032707130b2a772b571a5a1723172a07272a032707130b2a772b571a5a1723172a07272a0b2a772b571a5a172a07272a0327071303120b2a771a5a172a07272a03270713072b571a5a0723120b2a772b572a03270b2a7a072a1b072a0a07272a072b5a0b56372b0523270b2a7b0a772a0 0 5 (172549276029679) box30328_17_gram285 box30328_17_gram286
private theorem box30328_17_gram284_checked : box30328_17_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram284_run box30328_17_gram284_left_eq box30328_17_gram284_right_eq box30328_17_gram285_checked box30328_17_gram286_checked

private def box30328_17_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram283_right.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b571a5a172a07272a0327071303120b2a772b5a0b571a5a172b05272a03270b2a7a0b571a5b052b2a072a071303120b0a7b2a6a0b5b0a5a073a672637232707230))).map Grid.toRows)
private def box30328_17_gram287_run0 : Option (Grid 12) := box30328_17_gram287_run0Rows.map Grid.ofRows
private theorem box30328_17_gram287_run0_eq : (box30328_17_gram283_right.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b571a5a172a07272a0327071303120b2a772b5a0b571a5a172b05272a03270b2a7a0b571a5b052b2a072a071303120b0a7b2a6a0b5b0a5a073a672637232707230)) = box30328_17_gram287_run0 := by decide +kernel

private def box30328_17_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram287_run0.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b5))).map Grid.toRows)
private def box30328_17_gram287_run32 : Option (Grid 12) := box30328_17_gram287_run32Rows.map Grid.ofRows
private theorem box30328_17_gram287_run32_eq : (box30328_17_gram287_run0.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b5)) = box30328_17_gram287_run32 := by decide +kernel

private def box30328_17_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram287_run32.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b5))).map Grid.toRows)
private def box30328_17_gram287_run64 : Option (Grid 12) := box30328_17_gram287_run64Rows.map Grid.ofRows
private theorem box30328_17_gram287_run64_eq : (box30328_17_gram287_run32.bind (run row30328Orientation.signs 32 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b5)) = box30328_17_gram287_run64 := by decide +kernel

private def box30328_17_gram287_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram287_run64.bind (run row30328Orientation.signs 19 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8))).map Grid.toRows)
private def box30328_17_gram287_run96 : Option (Grid 12) := box30328_17_gram287_run96Rows.map Grid.ofRows
private theorem box30328_17_gram287_run96_eq : (box30328_17_gram287_run64.bind (run row30328Orientation.signs 19 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8)) = box30328_17_gram287_run96 := by decide +kernel

private theorem box30328_17_gram287_run : box30328_17_gram283_right.bind (run row30328Orientation.signs 115 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b571a5a172a07272a0327071303120b2a772b5a0b571a5a172b05272a03270b2a7a0b571a5b052b2a072a071303120b0a7b2a6a0b5b0a5a073a672637232707230) = box30328_17_gram287_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b571a5a172a07272a0327071303120b2a772b5a0b571a5a172b05272a03270b2a7a0b571a5b052b2a072a071303120b0a7b2a6a0b5b0a5a073a672637232707230 box30328_17_gram287_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b5 box30328_17_gram287_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b5 box30328_17_gram287_run64_eq (box30328_17_gram287_run96_eq)))

def box30328_17_gram287 : Tree 12 := .close 115 0x8752873232707260763063b882b6607386538253653232a063b8867382a06370b310531063b8a8b7867587658073a85387536572a372a0726072b052b07172a0317082307130b31053103210a2b572b5b1a571a5b275a175a172a072b052b27131707130a2b572b5b1a571a5a1723172b27172a032707130a2b572b571a5a1723172a07272a032707130b2a7a2b572b571a5a1723172a07272a0327071303120b2a7a2b572b571a5a172a07272a0327071303120b2a772b5a0b571a5a172b05272a03270b2a7a0b571a5b052b2a072a071303120b0a7b2a6a0b5b0a5a073a672637232707230
private theorem box30328_17_gram287_checked : box30328_17_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram287_run (by decide +kernel)

def box30328_17_gram283 : Tree 12 := .split 10 0xa0b5807372a065a7b3a7b0a787b5a1b5a0b5ba75 0 7 (103422215487222) box30328_17_gram284 box30328_17_gram287
private theorem box30328_17_gram283_checked : box30328_17_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram275_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram283_run box30328_17_gram283_left_eq box30328_17_gram283_right_eq box30328_17_gram284_checked box30328_17_gram287_checked

def box30328_17_gram275 : Tree 12 := .split 2 0xa0737230 5 7 (-142641634079700) box30328_17_gram276 box30328_17_gram283
theorem box30328_17_gram275_checked : box30328_17_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram275_run box30328_17_gram275_left_eq box30328_17_gram275_right_eq box30328_17_gram276_checked box30328_17_gram283_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
