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
private def box27686_30_gram2973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2959_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371))).map Grid.toRows)
private def box27686_30_gram2973_run0 : Option (Grid 12) := box27686_30_gram2973_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2973_run0_eq : (box27686_30_gram2959_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371)) = box27686_30_gram2973_run0 := by decide +kernel

private theorem box27686_30_gram2973_run : box27686_30_gram2959_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371) = box27686_30_gram2973_run0 :=
  box27686_30_gram2973_run0_eq

private def box27686_30_gram2973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2973_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2973_left : Option (Grid 12) := box27686_30_gram2973_leftRows.map Grid.ofRows
private theorem box27686_30_gram2973_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2973_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2973_left := by decide +kernel

private def box27686_30_gram2973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2973_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2973_right : Option (Grid 12) := box27686_30_gram2973_rightRows.map Grid.ofRows
private theorem box27686_30_gram2973_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2973_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2973_right := by decide +kernel

private def box27686_30_gram2974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2973_left.bind (run row27686Orientation.signs 6 0x50736372327075a154717031))).map Grid.toRows)
private def box27686_30_gram2974_run0 : Option (Grid 12) := box27686_30_gram2974_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2974_run0_eq : (box27686_30_gram2973_left.bind (run row27686Orientation.signs 6 0x50736372327075a154717031)) = box27686_30_gram2974_run0 := by decide +kernel

private theorem box27686_30_gram2974_run : box27686_30_gram2973_left.bind (run row27686Orientation.signs 6 0x50736372327075a154717031) = box27686_30_gram2974_run0 :=
  box27686_30_gram2974_run0_eq

private def box27686_30_gram2974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2974_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2974_left : Option (Grid 12) := box27686_30_gram2974_leftRows.map Grid.ofRows
private theorem box27686_30_gram2974_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2974_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2974_left := by decide +kernel

private def box27686_30_gram2974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2974_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2974_right : Option (Grid 12) := box27686_30_gram2974_rightRows.map Grid.ofRows
private theorem box27686_30_gram2974_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2974_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2974_right := by decide +kernel

private def box27686_30_gram2975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2974_left.bind (run row27686Orientation.signs 27 0x762161752173762132a061a5a2732173a073a65376536352705197315031403132a0a2735273a0739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2975_run0 : Option (Grid 12) := box27686_30_gram2975_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2975_run0_eq : (box27686_30_gram2974_left.bind (run row27686Orientation.signs 27 0x762161752173762132a061a5a2732173a073a65376536352705197315031403132a0a2735273a0739143a072a3715371437170313270)) = box27686_30_gram2975_run0 := by decide +kernel

private theorem box27686_30_gram2975_run : box27686_30_gram2974_left.bind (run row27686Orientation.signs 27 0x762161752173762132a061a5a2732173a073a65376536352705197315031403132a0a2735273a0739143a072a3715371437170313270) = box27686_30_gram2975_run0 :=
  box27686_30_gram2975_run0_eq

private def box27686_30_gram2975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2975_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2975_left : Option (Grid 12) := box27686_30_gram2975_leftRows.map Grid.ofRows
private theorem box27686_30_gram2975_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2975_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2975_left := by decide +kernel

private def box27686_30_gram2975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2975_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2975_right : Option (Grid 12) := box27686_30_gram2975_rightRows.map Grid.ofRows
private theorem box27686_30_gram2975_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2975_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2975_right := by decide +kernel

private def box27686_30_gram2976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2975_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2976_run0 : Option (Grid 12) := box27686_30_gram2976_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2976_run0_eq : (box27686_30_gram2975_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371)) = box27686_30_gram2976_run0 := by decide +kernel

private def box27686_30_gram2976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2976_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621))).map Grid.toRows)
private def box27686_30_gram2976_run32 : Option (Grid 12) := box27686_30_gram2976_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2976_run32_eq : (box27686_30_gram2976_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621)) = box27686_30_gram2976_run32 := by decide +kernel

private def box27686_30_gram2976_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2976_run32.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_30_gram2976_run64 : Option (Grid 12) := box27686_30_gram2976_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2976_run64_eq : (box27686_30_gram2976_run32.bind (run row27686Orientation.signs 1 0x4098)) = box27686_30_gram2976_run64 := by decide +kernel

private theorem box27686_30_gram2976_run : box27686_30_gram2975_left.bind (run row27686Orientation.signs 65 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371) = box27686_30_gram2976_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371 box27686_30_gram2976_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621 box27686_30_gram2976_run32_eq (box27686_30_gram2976_run64_eq))

def box27686_30_gram2976 : Tree 12 := .close 65 0x409884a798b687a390a380a3a07380a2a3828732967182618621762198a0a94086b996b898b66175a273827381732173975387a19671a05170519541973150318621762198a032a0a94021a76175a273827381732173a07380739753914382a15371705195414031762132a043a721a7617587a3a273a07387a175a154a1a471a371
private theorem box27686_30_gram2976_checked : box27686_30_gram2976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2975_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2976_run (by decide +kernel)

private def box27686_30_gram2977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2975_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273817321738073975387a185a182a1a051705195415031762132a021a761758573a27381732173a0735371705132a032a787a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2977_run0 : Option (Grid 12) := box27686_30_gram2977_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2977_run0_eq : (box27686_30_gram2975_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273817321738073975387a185a182a1a051705195415031762132a021a761758573a27381732173a0735371705132a032a787a3a273a07387a175a154a1a471a371)) = box27686_30_gram2977_run0 := by decide +kernel

private def box27686_30_gram2977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2977_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273))).map Grid.toRows)
private def box27686_30_gram2977_run32 : Option (Grid 12) := box27686_30_gram2977_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2977_run32_eq : (box27686_30_gram2977_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273)) = box27686_30_gram2977_run32 := by decide +kernel

private def box27686_30_gram2977_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2977_run32.bind (run row27686Orientation.signs 11 0x81b6b17661a5b175b593b193b783a673763263b996b8))).map Grid.toRows)
private def box27686_30_gram2977_run64 : Option (Grid 12) := box27686_30_gram2977_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2977_run64_eq : (box27686_30_gram2977_run32.bind (run row27686Orientation.signs 11 0x81b6b17661a5b175b593b193b783a673763263b996b8)) = box27686_30_gram2977_run64 := by decide +kernel

private theorem box27686_30_gram2977_run : box27686_30_gram2975_right.bind (run row27686Orientation.signs 75 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273817321738073975387a185a182a1a051705195415031762132a021a761758573a27381732173a0735371705132a032a787a3a273a07387a175a154a1a471a371) = box27686_30_gram2977_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273817321738073975387a185a182a1a051705195415031762132a021a761758573a27381732173a0735371705132a032a787a3a273a07387a175a154a1a471a371 box27686_30_gram2977_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273 box27686_30_gram2977_run32_eq (box27686_30_gram2977_run64_eq))

def box27686_30_gram2977 : Tree 12 := .close 75 0x81b6b17661a5b175b593b193b783a673763263b996b8b39898b6b586957686b996b898b686b996b898b6967186217621632132a086b998b66175a2738273217382a196718621762198a032a0a94021a76175a2738273817321738073975387a185a182a1a051705195415031762132a021a761758573a27381732173a0735371705132a032a787a3a273a07387a175a154a1a471a371
private theorem box27686_30_gram2977_checked : box27686_30_gram2977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2975_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2977_run (by decide +kernel)

def box27686_30_gram2975 : Tree 12 := .split 27 0x762161752173762132a061a5a2732173a073a65376536352705197315031403132a0a2735273a0739143a072a3715371437170313270 1 10 (136536296550634) box27686_30_gram2976 box27686_30_gram2977
private theorem box27686_30_gram2975_checked : box27686_30_gram2975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2974_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2975_run box27686_30_gram2975_left_eq box27686_30_gram2975_right_eq box27686_30_gram2976_checked box27686_30_gram2977_checked

private def box27686_30_gram2978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2974_right.bind (run row27686Orientation.signs 32 0x76216175762132a021a76175a27382732173762132a0974061a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2978_run0 : Option (Grid 12) := box27686_30_gram2978_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2978_run0_eq : (box27686_30_gram2974_right.bind (run row27686Orientation.signs 32 0x76216175762132a021a76175a27382732173762132a0974061a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031)) = box27686_30_gram2978_run0 := by decide +kernel

private def box27686_30_gram2978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2978_run0.bind (run row27686Orientation.signs 3 0x762161757621))).map Grid.toRows)
private def box27686_30_gram2978_run32 : Option (Grid 12) := box27686_30_gram2978_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2978_run32_eq : (box27686_30_gram2978_run0.bind (run row27686Orientation.signs 3 0x762161757621)) = box27686_30_gram2978_run32 := by decide +kernel

private theorem box27686_30_gram2978_run : box27686_30_gram2974_right.bind (run row27686Orientation.signs 35 0x76216175762132a021a76175a27382732173762132a0974061a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031) = box27686_30_gram2978_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x76216175762132a021a76175a27382732173762132a0974061a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031 box27686_30_gram2978_run0_eq (box27686_30_gram2978_run32_eq)

private def box27686_30_gram2978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2978_run32 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2978_left : Option (Grid 12) := box27686_30_gram2978_leftRows.map Grid.ofRows
private theorem box27686_30_gram2978_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2978_run32 0 0 1 10 (136536296550634) false = box27686_30_gram2978_left := by decide +kernel

private def box27686_30_gram2978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2978_run32 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2978_right : Option (Grid 12) := box27686_30_gram2978_rightRows.map Grid.ofRows
private theorem box27686_30_gram2978_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2978_run32 0 0 1 10 (136536296550634) true = box27686_30_gram2978_right := by decide +kernel

private def box27686_30_gram2979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2978_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762198a032a0a94043a721a7617587a382a380a3a273a0738073975387a175a154a182a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2979_run0 : Option (Grid 12) := box27686_30_gram2979_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2979_run0_eq : (box27686_30_gram2978_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762198a032a0a94043a721a7617587a382a380a3a273a0738073975387a175a154a182a150a1a471a371)) = box27686_30_gram2979_run0 := by decide +kernel

private def box27686_30_gram2979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2979_run0.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173))).map Grid.toRows)
private def box27686_30_gram2979_run32 : Option (Grid 12) := box27686_30_gram2979_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2979_run32_eq : (box27686_30_gram2979_run0.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173)) = box27686_30_gram2979_run32 := by decide +kernel

private theorem box27686_30_gram2979_run : box27686_30_gram2978_left.bind (run row27686Orientation.signs 53 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762198a032a0a94043a721a7617587a382a380a3a273a0738073975387a175a154a182a150a1a471a371) = box27686_30_gram2979_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762198a032a0a94043a721a7617587a382a380a3a273a0738073975387a175a154a182a150a1a471a371 box27686_30_gram2979_run0_eq (box27686_30_gram2979_run32_eq)

def box27686_30_gram2979 : Tree 12 := .close 53 0x81628132826186b996b898b6617596718621762198a0a94086b996b821a798b66175a273827381732173a07380739753914382a1967153717051954140318621762198a032a0a94043a721a7617587a382a380a3a273a0738073975387a175a154a182a150a1a471a371
private theorem box27686_30_gram2979_checked : box27686_30_gram2979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2978_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2979_run (by decide +kernel)

private def box27686_30_gram2980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2978_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a940213021a7617587a382a3a27382738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2980_run0 : Option (Grid 12) := box27686_30_gram2980_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2980_run0_eq : (box27686_30_gram2978_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a940213021a7617587a382a3a27382738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371)) = box27686_30_gram2980_run0 := by decide +kernel

private def box27686_30_gram2980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2980_run0.bind (run row27686Orientation.signs 31 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a9402130))).map Grid.toRows)
private def box27686_30_gram2980_run32 : Option (Grid 12) := box27686_30_gram2980_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2980_run32_eq : (box27686_30_gram2980_run0.bind (run row27686Orientation.signs 31 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a9402130)) = box27686_30_gram2980_run32 := by decide +kernel

private theorem box27686_30_gram2980_run : box27686_30_gram2978_right.bind (run row27686Orientation.signs 63 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a940213021a7617587a382a3a27382738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371) = box27686_30_gram2980_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a940213021a7617587a382a3a27382738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371 box27686_30_gram2980_run0_eq (box27686_30_gram2980_run32_eq)

def box27686_30_gram2980 : Tree 12 := .close 63 0x218661a582a3a273a382a3728132a6718261762132a0213086b996b821a798b661a582a3a2738173a372a6719671a05150318621762198a032a0a940213021a7617587a382a3a27382738173a07380739753a37287a182a1537170519541762132a0213032a721a7617587a3a2738173a07387a175a154a150a1a471a371
private theorem box27686_30_gram2980_checked : box27686_30_gram2980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2978_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2980_run (by decide +kernel)

def box27686_30_gram2978 : Tree 12 := .split 35 0x76216175762132a021a76175a27382732173762132a0974061a5a2732173a073a65376536352705195415031403132a032a787a3a2735273a0739143a072a371537143717031 1 10 (136536296550634) box27686_30_gram2979 box27686_30_gram2980
private theorem box27686_30_gram2978_checked : box27686_30_gram2978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2974_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2978_run box27686_30_gram2978_left_eq box27686_30_gram2978_right_eq box27686_30_gram2979_checked box27686_30_gram2980_checked

def box27686_30_gram2974 : Tree 12 := .split 6 0x50736372327075a154717031 3 7 (74600751203487) box27686_30_gram2975 box27686_30_gram2978
private theorem box27686_30_gram2974_checked : box27686_30_gram2974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2973_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2974_run box27686_30_gram2974_left_eq box27686_30_gram2974_right_eq box27686_30_gram2975_checked box27686_30_gram2978_checked

private def box27686_30_gram2981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2973_right.bind (run row27686Orientation.signs 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031))).map Grid.toRows)
private def box27686_30_gram2981_run0 : Option (Grid 12) := box27686_30_gram2981_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2981_run0_eq : (box27686_30_gram2973_right.bind (run row27686Orientation.signs 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031)) = box27686_30_gram2981_run0 := by decide +kernel

private theorem box27686_30_gram2981_run : box27686_30_gram2973_right.bind (run row27686Orientation.signs 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031) = box27686_30_gram2981_run0 :=
  box27686_30_gram2981_run0_eq

private def box27686_30_gram2981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2981_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram2981_left : Option (Grid 12) := box27686_30_gram2981_leftRows.map Grid.ofRows
private theorem box27686_30_gram2981_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2981_run0 0 0 3 7 (74600751203487) false = box27686_30_gram2981_left := by decide +kernel

private def box27686_30_gram2981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2981_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram2981_right : Option (Grid 12) := box27686_30_gram2981_rightRows.map Grid.ofRows
private theorem box27686_30_gram2981_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2981_run0 0 0 3 7 (74600751203487) true = box27686_30_gram2981_right := by decide +kernel

private def box27686_30_gram2982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2981_left.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a372762132a032a7a2732173a073a072a371703132a0))).map Grid.toRows)
private def box27686_30_gram2982_run0 : Option (Grid 12) := box27686_30_gram2982_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2982_run0_eq : (box27686_30_gram2981_left.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a372762132a032a7a2732173a073a072a371703132a0)) = box27686_30_gram2982_run0 := by decide +kernel

private def box27686_30_gram2982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2982_run0.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a76175))).map Grid.toRows)
private def box27686_30_gram2982_run32 : Option (Grid 12) := box27686_30_gram2982_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2982_run32_eq : (box27686_30_gram2982_run0.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a76175)) = box27686_30_gram2982_run32 := by decide +kernel

private theorem box27686_30_gram2982_run : box27686_30_gram2981_left.bind (run row27686Orientation.signs 64 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a372762132a032a7a2732173a073a072a371703132a0) = box27686_30_gram2982_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a372762132a032a7a2732173a073a072a371703132a0 box27686_30_gram2982_run0_eq (box27686_30_gram2982_run32_eq)

def box27686_30_gram2982 : Tree 12 := .close 64 0x96b898b6967586217621984086b996b884a782a721a798b69675617587a382a3a2738173217380739753a37287a1954197318621762132a0984084a721a7617587a382a3a273827381732173a07380739143a37282a14031762132a043a721a7617587a3a2732173a073a372762132a032a7a2732173a073a072a371703132a0
private theorem box27686_30_gram2982_checked : box27686_30_gram2982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2981_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2982_run (by decide +kernel)

private def box27686_30_gram2983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2981_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a372703280a14031762132a0213043a732a721a7617587a3a273a073a372a072a37143717031762132a0))).map Grid.toRows)
private def box27686_30_gram2983_run0 : Option (Grid 12) := box27686_30_gram2983_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2983_run0_eq : (box27686_30_gram2981_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a372703280a14031762132a0213043a732a721a7617587a3a273a073a372a072a37143717031762132a0)) = box27686_30_gram2983_run0 := by decide +kernel

private def box27686_30_gram2983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2983_run0.bind (run row27686Orientation.signs 11 0x63a996b898b696a3a6218621a3216321a94098402130))).map Grid.toRows)
private def box27686_30_gram2983_run32 : Option (Grid 12) := box27686_30_gram2983_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2983_run32_eq : (box27686_30_gram2983_run0.bind (run row27686Orientation.signs 11 0x63a996b898b696a3a6218621a3216321a94098402130)) = box27686_30_gram2983_run32 := by decide +kernel

private theorem box27686_30_gram2983_run : box27686_30_gram2981_right.bind (run row27686Orientation.signs 43 0x63a996b898b696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a372703280a14031762132a0213043a732a721a7617587a3a273a073a372a072a37143717031762132a0) = box27686_30_gram2983_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63a996b898b696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a372703280a14031762132a0213043a732a721a7617587a3a273a073a372a072a37143717031762132a0 box27686_30_gram2983_run0_eq (box27686_30_gram2983_run32_eq)

def box27686_30_gram2983 : Tree 12 := .close 43 0x63a996b898b696a3a6218621a3216321a94098402130321084a721a7617587a382a380a3a27382738173a073a372703280a14031762132a0213043a732a721a7617587a3a273a073a372a072a37143717031762132a0
private theorem box27686_30_gram2983_checked : box27686_30_gram2983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2981_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2983_run (by decide +kernel)

def box27686_30_gram2981 : Tree 12 := .split 23 0xa273217332a061a5a65376536352a0515031a273527363725371534132705043a07287a175a15471a37143717031 3 7 (74600751203487) box27686_30_gram2982 box27686_30_gram2983
private theorem box27686_30_gram2981_checked : box27686_30_gram2981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2973_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2981_run box27686_30_gram2981_left_eq box27686_30_gram2981_right_eq box27686_30_gram2982_checked box27686_30_gram2983_checked

def box27686_30_gram2973 : Tree 12 := .split 4 0x43a754a1a471a371 1 7 (-40828986136859) box27686_30_gram2974 box27686_30_gram2981
theorem box27686_30_gram2973_checked : box27686_30_gram2973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2959_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2973_run box27686_30_gram2973_left_eq box27686_30_gram2973_right_eq box27686_30_gram2974_checked box27686_30_gram2981_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
