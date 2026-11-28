module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram880_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_24_gram950_run0 : Option (Grid 12) := box12112_24_gram950_run0Rows.map Grid.ofRows
private theorem box12112_24_gram950_run0_eq : (box12112_24_gram880_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_24_gram950_run0 := by decide +kernel

private theorem box12112_24_gram950_run : box12112_24_gram880_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_24_gram950_run0 :=
  box12112_24_gram950_run0_eq

private def box12112_24_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram950_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
private def box12112_24_gram950_left : Option (Grid 12) := box12112_24_gram950_leftRows.map Grid.ofRows
private theorem box12112_24_gram950_left_eq : splitChild? row12112Orientation.signs box12112_24_gram950_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram950_left := by decide +kernel

private def box12112_24_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram950_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
private def box12112_24_gram950_right : Option (Grid 12) := box12112_24_gram950_rightRows.map Grid.ofRows
private theorem box12112_24_gram950_right_eq : splitChild? row12112Orientation.signs box12112_24_gram950_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram950_right := by decide +kernel

private def box12112_24_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram950_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_24_gram951_run0 : Option (Grid 12) := box12112_24_gram951_run0Rows.map Grid.ofRows
private theorem box12112_24_gram951_run0_eq : (box12112_24_gram950_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_24_gram951_run0 := by decide +kernel

private theorem box12112_24_gram951_run : box12112_24_gram950_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_24_gram951_run0 :=
  box12112_24_gram951_run0_eq

private def box12112_24_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram951_run0 0 0 2 3 (58568422174871) false).map Grid.toRows)
private def box12112_24_gram951_left : Option (Grid 12) := box12112_24_gram951_leftRows.map Grid.ofRows
private theorem box12112_24_gram951_left_eq : splitChild? row12112Orientation.signs box12112_24_gram951_run0 0 0 2 3 (58568422174871) false = box12112_24_gram951_left := by decide +kernel

private def box12112_24_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram951_run0 0 0 2 3 (58568422174871) true).map Grid.toRows)
private def box12112_24_gram951_right : Option (Grid 12) := box12112_24_gram951_rightRows.map Grid.ofRows
private theorem box12112_24_gram951_right_eq : splitChild? row12112Orientation.signs box12112_24_gram951_run0 0 0 2 3 (58568422174871) true = box12112_24_gram951_right := by decide +kernel

private def box12112_24_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram951_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_24_gram952_run0 : Option (Grid 12) := box12112_24_gram952_run0Rows.map Grid.ofRows
private theorem box12112_24_gram952_run0_eq : (box12112_24_gram951_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_24_gram952_run0 := by decide +kernel

private theorem box12112_24_gram952_run : box12112_24_gram951_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_24_gram952_run0 :=
  box12112_24_gram952_run0_eq

private def box12112_24_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram952_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
private def box12112_24_gram952_left : Option (Grid 12) := box12112_24_gram952_leftRows.map Grid.ofRows
private theorem box12112_24_gram952_left_eq : splitChild? row12112Orientation.signs box12112_24_gram952_run0 0 0 3 6 (90191445375991) false = box12112_24_gram952_left := by decide +kernel

private def box12112_24_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram952_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
private def box12112_24_gram952_right : Option (Grid 12) := box12112_24_gram952_rightRows.map Grid.ofRows
private theorem box12112_24_gram952_right_eq : splitChild? row12112Orientation.signs box12112_24_gram952_run0 0 0 3 6 (90191445375991) true = box12112_24_gram952_right := by decide +kernel

private def box12112_24_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram952_left.bind (run row12112Orientation.signs 10 0x8263638286528632653232868263865286326532))).map Grid.toRows)
private def box12112_24_gram953_run0 : Option (Grid 12) := box12112_24_gram953_run0Rows.map Grid.ofRows
private theorem box12112_24_gram953_run0_eq : (box12112_24_gram952_left.bind (run row12112Orientation.signs 10 0x8263638286528632653232868263865286326532)) = box12112_24_gram953_run0 := by decide +kernel

private theorem box12112_24_gram953_run : box12112_24_gram952_left.bind (run row12112Orientation.signs 10 0x8263638286528632653232868263865286326532) = box12112_24_gram953_run0 :=
  box12112_24_gram953_run0_eq

def box12112_24_gram953 : Tree 12 := .close 10 0x8263638286528632653232868263865286326532
private theorem box12112_24_gram953_checked : box12112_24_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram952_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram953_run (by decide +kernel)

private def box12112_24_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram952_right.bind (run row12112Orientation.signs 12 0x32b77283b2637263b362b3877285b8737563b263b3626532))).map Grid.toRows)
private def box12112_24_gram954_run0 : Option (Grid 12) := box12112_24_gram954_run0Rows.map Grid.ofRows
private theorem box12112_24_gram954_run0_eq : (box12112_24_gram952_right.bind (run row12112Orientation.signs 12 0x32b77283b2637263b362b3877285b8737563b263b3626532)) = box12112_24_gram954_run0 := by decide +kernel

private theorem box12112_24_gram954_run : box12112_24_gram952_right.bind (run row12112Orientation.signs 12 0x32b77283b2637263b362b3877285b8737563b263b3626532) = box12112_24_gram954_run0 :=
  box12112_24_gram954_run0_eq

def box12112_24_gram954 : Tree 12 := .close 12 0x32b77283b2637263b362b3877285b8737563b263b3626532
private theorem box12112_24_gram954_checked : box12112_24_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram952_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram954_run (by decide +kernel)

def box12112_24_gram952 : Tree 12 := .split 1 0xb263 3 6 (90191445375991) box12112_24_gram953 box12112_24_gram954
private theorem box12112_24_gram952_checked : box12112_24_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram951_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram952_run box12112_24_gram952_left_eq box12112_24_gram952_right_eq box12112_24_gram953_checked box12112_24_gram954_checked

private def box12112_24_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram951_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_24_gram955_run0 : Option (Grid 12) := box12112_24_gram955_run0Rows.map Grid.ofRows
private theorem box12112_24_gram955_run0_eq : (box12112_24_gram951_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram955_run0 := by decide +kernel

private theorem box12112_24_gram955_run : box12112_24_gram951_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram955_run0 :=
  box12112_24_gram955_run0_eq

private def box12112_24_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram955_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
private def box12112_24_gram955_left : Option (Grid 12) := box12112_24_gram955_leftRows.map Grid.ofRows
private theorem box12112_24_gram955_left_eq : splitChild? row12112Orientation.signs box12112_24_gram955_run0 0 0 3 6 (90191445375991) false = box12112_24_gram955_left := by decide +kernel

private def box12112_24_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram955_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
private def box12112_24_gram955_right : Option (Grid 12) := box12112_24_gram955_rightRows.map Grid.ofRows
private theorem box12112_24_gram955_right_eq : splitChild? row12112Orientation.signs box12112_24_gram955_run0 0 0 3 6 (90191445375991) true = box12112_24_gram955_right := by decide +kernel

private def box12112_24_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram955_left.bind (run row12112Orientation.signs 5 0x76835063653261326032))).map Grid.toRows)
private def box12112_24_gram956_run0 : Option (Grid 12) := box12112_24_gram956_run0Rows.map Grid.ofRows
private theorem box12112_24_gram956_run0_eq : (box12112_24_gram955_left.bind (run row12112Orientation.signs 5 0x76835063653261326032)) = box12112_24_gram956_run0 := by decide +kernel

private theorem box12112_24_gram956_run : box12112_24_gram955_left.bind (run row12112Orientation.signs 5 0x76835063653261326032) = box12112_24_gram956_run0 :=
  box12112_24_gram956_run0_eq

private def box12112_24_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram956_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram956_left : Option (Grid 12) := box12112_24_gram956_leftRows.map Grid.ofRows
private theorem box12112_24_gram956_left_eq : splitChild? row12112Orientation.signs box12112_24_gram956_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram956_left := by decide +kernel

private def box12112_24_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram956_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram956_right : Option (Grid 12) := box12112_24_gram956_rightRows.map Grid.ofRows
private theorem box12112_24_gram956_right_eq : splitChild? row12112Orientation.signs box12112_24_gram956_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram956_right := by decide +kernel

private def box12112_24_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram956_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_24_gram957_run0 : Option (Grid 12) := box12112_24_gram957_run0Rows.map Grid.ofRows
private theorem box12112_24_gram957_run0_eq : (box12112_24_gram956_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_24_gram957_run0 := by decide +kernel

private theorem box12112_24_gram957_run : box12112_24_gram956_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_24_gram957_run0 :=
  box12112_24_gram957_run0_eq

private def box12112_24_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram957_run0 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram957_left : Option (Grid 12) := box12112_24_gram957_leftRows.map Grid.ofRows
private theorem box12112_24_gram957_left_eq : splitChild? row12112Orientation.signs box12112_24_gram957_run0 0 0 2 3 (74558552520078) false = box12112_24_gram957_left := by decide +kernel

private def box12112_24_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram957_run0 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram957_right : Option (Grid 12) := box12112_24_gram957_rightRows.map Grid.ofRows
private theorem box12112_24_gram957_right_eq : splitChild? row12112Orientation.signs box12112_24_gram957_run0 0 0 2 3 (74558552520078) true = box12112_24_gram957_right := by decide +kernel

private def box12112_24_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram957_left.bind (run row12112Orientation.signs 32 0xb142b432b1324281843143214296648164804081403143b2439142515496b2639582927393b6b983b37293629162b8325186b26381636182b372813286738173b263b3727632713292717283b16072857563b2637263b0636532613251322130))).map Grid.toRows)
private def box12112_24_gram958_run0 : Option (Grid 12) := box12112_24_gram958_run0Rows.map Grid.ofRows
private theorem box12112_24_gram958_run0_eq : (box12112_24_gram957_left.bind (run row12112Orientation.signs 32 0xb142b432b1324281843143214296648164804081403143b2439142515496b2639582927393b6b983b37293629162b8325186b26381636182b372813286738173b263b3727632713292717283b16072857563b2637263b0636532613251322130)) = box12112_24_gram958_run0 := by decide +kernel

private def box12112_24_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram958_run0.bind (run row12112Orientation.signs 16 0xb142b432b1324281843143214296648164804081403143b2439142515496b263))).map Grid.toRows)
private def box12112_24_gram958_run32 : Option (Grid 12) := box12112_24_gram958_run32Rows.map Grid.ofRows
private theorem box12112_24_gram958_run32_eq : (box12112_24_gram958_run0.bind (run row12112Orientation.signs 16 0xb142b432b1324281843143214296648164804081403143b2439142515496b263)) = box12112_24_gram958_run32 := by decide +kernel

private theorem box12112_24_gram958_run : box12112_24_gram957_left.bind (run row12112Orientation.signs 48 0xb142b432b1324281843143214296648164804081403143b2439142515496b2639582927393b6b983b37293629162b8325186b26381636182b372813286738173b263b3727632713292717283b16072857563b2637263b0636532613251322130) = box12112_24_gram958_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb142b432b1324281843143214296648164804081403143b2439142515496b2639582927393b6b983b37293629162b8325186b26381636182b372813286738173b263b3727632713292717283b16072857563b2637263b0636532613251322130 box12112_24_gram958_run0_eq (box12112_24_gram958_run32_eq)

def box12112_24_gram958 : Tree 12 := .close 48 0xb142b432b1324281843143214296648164804081403143b2439142515496b2639582927393b6b983b37293629162b8325186b26381636182b372813286738173b263b3727632713292717283b16072857563b2637263b0636532613251322130
private theorem box12112_24_gram958_checked : box12112_24_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram957_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram958_run (by decide +kernel)

private def box12112_24_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram957_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253513260322130))).map Grid.toRows)
private def box12112_24_gram959_run0 : Option (Grid 12) := box12112_24_gram959_run0Rows.map Grid.ofRows
private theorem box12112_24_gram959_run0_eq : (box12112_24_gram957_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253513260322130)) = box12112_24_gram959_run0 := by decide +kernel

private theorem box12112_24_gram959_run : box12112_24_gram957_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253513260322130) = box12112_24_gram959_run0 :=
  box12112_24_gram959_run0_eq

private def box12112_24_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram959_run0 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram959_left : Option (Grid 12) := box12112_24_gram959_leftRows.map Grid.ofRows
private theorem box12112_24_gram959_left_eq : splitChild? row12112Orientation.signs box12112_24_gram959_run0 0 0 3 6 (78370006716073) false = box12112_24_gram959_left := by decide +kernel

private def box12112_24_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram959_run0 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram959_right : Option (Grid 12) := box12112_24_gram959_rightRows.map Grid.ofRows
private theorem box12112_24_gram959_right_eq : splitChild? row12112Orientation.signs box12112_24_gram959_run0 0 0 3 6 (78370006716073) true = box12112_24_gram959_right := by decide +kernel

private def box12112_24_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram959_left.bind (run row12112Orientation.signs 12 0x403143919362927175217263a19476838163916265326132))).map Grid.toRows)
private def box12112_24_gram960_run0 : Option (Grid 12) := box12112_24_gram960_run0Rows.map Grid.ofRows
private theorem box12112_24_gram960_run0_eq : (box12112_24_gram959_left.bind (run row12112Orientation.signs 12 0x403143919362927175217263a19476838163916265326132)) = box12112_24_gram960_run0 := by decide +kernel

private theorem box12112_24_gram960_run : box12112_24_gram959_left.bind (run row12112Orientation.signs 12 0x403143919362927175217263a19476838163916265326132) = box12112_24_gram960_run0 :=
  box12112_24_gram960_run0_eq

private def box12112_24_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram960_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram960_left : Option (Grid 12) := box12112_24_gram960_leftRows.map Grid.ofRows
private theorem box12112_24_gram960_left_eq : splitChild? row12112Orientation.signs box12112_24_gram960_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram960_left := by decide +kernel

private def box12112_24_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram960_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram960_right : Option (Grid 12) := box12112_24_gram960_rightRows.map Grid.ofRows
private theorem box12112_24_gram960_right_eq : splitChild? row12112Orientation.signs box12112_24_gram960_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram960_right := by decide +kernel

private def box12112_24_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram960_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_24_gram961_run0 : Option (Grid 12) := box12112_24_gram961_run0Rows.map Grid.ofRows
private theorem box12112_24_gram961_run0_eq : (box12112_24_gram960_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_24_gram961_run0 := by decide +kernel

private theorem box12112_24_gram961_run : box12112_24_gram960_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_24_gram961_run0 :=
  box12112_24_gram961_run0_eq

private def box12112_24_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram961_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram961_left : Option (Grid 12) := box12112_24_gram961_leftRows.map Grid.ofRows
private theorem box12112_24_gram961_left_eq : splitChild? row12112Orientation.signs box12112_24_gram961_run0 0 0 2 3 (82553617692681) false = box12112_24_gram961_left := by decide +kernel

private def box12112_24_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram961_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram961_right : Option (Grid 12) := box12112_24_gram961_rightRows.map Grid.ofRows
private theorem box12112_24_gram961_right_eq : splitChild? row12112Orientation.signs box12112_24_gram961_run0 0 0 2 3 (82553617692681) true = box12112_24_gram961_right := by decide +kernel

private def box12112_24_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram961_left.bind (run row12112Orientation.signs 32 0xb4214296b19442b3b963b263b4534253b972b372b17271326451435154ba7283b563b263b372b43243217285b263b37293624391926175214210728571837563b2637263b372916281526532613251322130))).map Grid.toRows)
private def box12112_24_gram962_run0 : Option (Grid 12) := box12112_24_gram962_run0Rows.map Grid.ofRows
private theorem box12112_24_gram962_run0_eq : (box12112_24_gram961_left.bind (run row12112Orientation.signs 32 0xb4214296b19442b3b963b263b4534253b972b372b17271326451435154ba7283b563b263b372b43243217285b263b37293624391926175214210728571837563b2637263b372916281526532613251322130)) = box12112_24_gram962_run0 := by decide +kernel

private def box12112_24_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram962_run0.bind (run row12112Orientation.signs 9 0xb4214296b19442b3b963b263b4534253b972))).map Grid.toRows)
private def box12112_24_gram962_run32 : Option (Grid 12) := box12112_24_gram962_run32Rows.map Grid.ofRows
private theorem box12112_24_gram962_run32_eq : (box12112_24_gram962_run0.bind (run row12112Orientation.signs 9 0xb4214296b19442b3b963b263b4534253b972)) = box12112_24_gram962_run32 := by decide +kernel

private theorem box12112_24_gram962_run : box12112_24_gram961_left.bind (run row12112Orientation.signs 41 0xb4214296b19442b3b963b263b4534253b972b372b17271326451435154ba7283b563b263b372b43243217285b263b37293624391926175214210728571837563b2637263b372916281526532613251322130) = box12112_24_gram962_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb4214296b19442b3b963b263b4534253b972b372b17271326451435154ba7283b563b263b372b43243217285b263b37293624391926175214210728571837563b2637263b372916281526532613251322130 box12112_24_gram962_run0_eq (box12112_24_gram962_run32_eq)

def box12112_24_gram962 : Tree 12 := .close 41 0xb4214296b19442b3b963b263b4534253b972b372b17271326451435154ba7283b563b263b372b43243217285b263b37293624391926175214210728571837563b2637263b372916281526532613251322130
private theorem box12112_24_gram962_checked : box12112_24_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram961_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram962_run (by decide +kernel)

private def box12112_24_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram961_right.bind (run row12112Orientation.signs 22 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372425175214210513260322130))).map Grid.toRows)
private def box12112_24_gram963_run0 : Option (Grid 12) := box12112_24_gram963_run0Rows.map Grid.ofRows
private theorem box12112_24_gram963_run0_eq : (box12112_24_gram961_right.bind (run row12112Orientation.signs 22 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372425175214210513260322130)) = box12112_24_gram963_run0 := by decide +kernel

private theorem box12112_24_gram963_run : box12112_24_gram961_right.bind (run row12112Orientation.signs 22 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372425175214210513260322130) = box12112_24_gram963_run0 :=
  box12112_24_gram963_run0_eq

def box12112_24_gram963 : Tree 12 := .close 22 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372425175214210513260322130
private theorem box12112_24_gram963_checked : box12112_24_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram961_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram963_run (by decide +kernel)

def box12112_24_gram961 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (82553617692681) box12112_24_gram962 box12112_24_gram963
private theorem box12112_24_gram961_checked : box12112_24_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram960_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram961_run box12112_24_gram961_left_eq box12112_24_gram961_right_eq box12112_24_gram962_checked box12112_24_gram963_checked

private def box12112_24_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram960_right.bind (run row12112Orientation.signs 32 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b85496958693865386a8b58465b863b563b263806365825182b3729362863281329271549686738173b2639582b372763271327283b263b3726532728542857563b2635382))).map Grid.toRows)
private def box12112_24_gram964_run0 : Option (Grid 12) := box12112_24_gram964_run0Rows.map Grid.ofRows
private theorem box12112_24_gram964_run0_eq : (box12112_24_gram960_right.bind (run row12112Orientation.signs 32 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b85496958693865386a8b58465b863b563b263806365825182b3729362863281329271549686738173b2639582b372763271327283b263b3726532728542857563b2635382)) = box12112_24_gram964_run0 := by decide +kernel

private def box12112_24_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram964_run0.bind (run row12112Orientation.signs 22 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b854969586))).map Grid.toRows)
private def box12112_24_gram964_run32 : Option (Grid 12) := box12112_24_gram964_run32Rows.map Grid.ofRows
private theorem box12112_24_gram964_run32_eq : (box12112_24_gram964_run0.bind (run row12112Orientation.signs 22 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b854969586)) = box12112_24_gram964_run32 := by decide +kernel

private theorem box12112_24_gram964_run : box12112_24_gram960_right.bind (run row12112Orientation.signs 54 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b85496958693865386a8b58465b863b563b263806365825182b3729362863281329271549686738173b2639582b372763271327283b263b3726532728542857563b2635382) = box12112_24_gram964_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b85496958693865386a8b58465b863b563b263806365825182b3729362863281329271549686738173b2639582b372763271327283b263b3726532728542857563b2635382 box12112_24_gram964_run0_eq (box12112_24_gram964_run32_eq)

def box12112_24_gram964 : Tree 12 := .close 54 0xb241b421b48042968465b1a4b863b263b063b372b172a1526532b432b0324391648140814251a2b85496958693865386a8b58465b863b563b263806365825182b3729362863281329271549686738173b2639582b372763271327283b263b3726532728542857563b2635382
private theorem box12112_24_gram964_checked : box12112_24_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram960_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram964_run (by decide +kernel)

def box12112_24_gram960 : Tree 12 := .split 12 0x403143919362927175217263a19476838163916265326132 2 8 (-106133392324147) box12112_24_gram961 box12112_24_gram964
private theorem box12112_24_gram960_checked : box12112_24_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram959_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram960_run box12112_24_gram960_left_eq box12112_24_gram960_right_eq box12112_24_gram961_checked box12112_24_gram964_checked

private def box12112_24_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram959_right.bind (run row12112Orientation.signs 19 0x4210b263b372439140317285936243919271752172857563b263726393629271768391626132))).map Grid.toRows)
private def box12112_24_gram965_run0 : Option (Grid 12) := box12112_24_gram965_run0Rows.map Grid.ofRows
private theorem box12112_24_gram965_run0_eq : (box12112_24_gram959_right.bind (run row12112Orientation.signs 19 0x4210b263b372439140317285936243919271752172857563b263726393629271768391626132)) = box12112_24_gram965_run0 := by decide +kernel

private theorem box12112_24_gram965_run : box12112_24_gram959_right.bind (run row12112Orientation.signs 19 0x4210b263b372439140317285936243919271752172857563b263726393629271768391626132) = box12112_24_gram965_run0 :=
  box12112_24_gram965_run0_eq

private def box12112_24_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram965_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram965_left : Option (Grid 12) := box12112_24_gram965_leftRows.map Grid.ofRows
private theorem box12112_24_gram965_left_eq : splitChild? row12112Orientation.signs box12112_24_gram965_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram965_left := by decide +kernel

private def box12112_24_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram965_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram965_right : Option (Grid 12) := box12112_24_gram965_rightRows.map Grid.ofRows
private theorem box12112_24_gram965_right_eq : splitChild? row12112Orientation.signs box12112_24_gram965_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram965_right := by decide +kernel

private def box12112_24_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram965_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727285b263b372))).map Grid.toRows)
private def box12112_24_gram966_run0 : Option (Grid 12) := box12112_24_gram966_run0Rows.map Grid.ofRows
private theorem box12112_24_gram966_run0_eq : (box12112_24_gram965_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727285b263b372)) = box12112_24_gram966_run0 := by decide +kernel

private theorem box12112_24_gram966_run : box12112_24_gram965_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727285b263b372) = box12112_24_gram966_run0 :=
  box12112_24_gram966_run0_eq

private def box12112_24_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram966_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram966_left : Option (Grid 12) := box12112_24_gram966_leftRows.map Grid.ofRows
private theorem box12112_24_gram966_left_eq : splitChild? row12112Orientation.signs box12112_24_gram966_run0 0 0 2 3 (82553617692681) false = box12112_24_gram966_left := by decide +kernel

private def box12112_24_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram966_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram966_right : Option (Grid 12) := box12112_24_gram966_rightRows.map Grid.ofRows
private theorem box12112_24_gram966_right_eq : splitChild? row12112Orientation.signs box12112_24_gram966_run0 0 0 2 3 (82553617692681) true = box12112_24_gram966_right := by decide +kernel

private def box12112_24_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram966_left.bind (run row12112Orientation.signs 25 0xb4214296b19442b3b963b263b453b972b372b1729362713292616451425154ba7283b563b26372636532b432613243212130))).map Grid.toRows)
private def box12112_24_gram967_run0 : Option (Grid 12) := box12112_24_gram967_run0Rows.map Grid.ofRows
private theorem box12112_24_gram967_run0_eq : (box12112_24_gram966_left.bind (run row12112Orientation.signs 25 0xb4214296b19442b3b963b263b453b972b372b1729362713292616451425154ba7283b563b26372636532b432613243212130)) = box12112_24_gram967_run0 := by decide +kernel

private theorem box12112_24_gram967_run : box12112_24_gram966_left.bind (run row12112Orientation.signs 25 0xb4214296b19442b3b963b263b453b972b372b1729362713292616451425154ba7283b563b26372636532b432613243212130) = box12112_24_gram967_run0 :=
  box12112_24_gram967_run0_eq

def box12112_24_gram967 : Tree 12 := .close 25 0xb4214296b19442b3b963b263b453b972b372b1729362713292616451425154ba7283b563b26372636532b432613243212130
private theorem box12112_24_gram967_checked : box12112_24_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram966_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram967_run (by decide +kernel)

private def box12112_24_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram966_right.bind (run row12112Orientation.signs 17 0xb241b4214296b172b43264304230421072857283b263b37260324031752143212130))).map Grid.toRows)
private def box12112_24_gram968_run0 : Option (Grid 12) := box12112_24_gram968_run0Rows.map Grid.ofRows
private theorem box12112_24_gram968_run0_eq : (box12112_24_gram966_right.bind (run row12112Orientation.signs 17 0xb241b4214296b172b43264304230421072857283b263b37260324031752143212130)) = box12112_24_gram968_run0 := by decide +kernel

private theorem box12112_24_gram968_run : box12112_24_gram966_right.bind (run row12112Orientation.signs 17 0xb241b4214296b172b43264304230421072857283b263b37260324031752143212130) = box12112_24_gram968_run0 :=
  box12112_24_gram968_run0_eq

def box12112_24_gram968 : Tree 12 := .close 17 0xb241b4214296b172b43264304230421072857283b263b37260324031752143212130
private theorem box12112_24_gram968_checked : box12112_24_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram966_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram968_run (by decide +kernel)

def box12112_24_gram966 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b3727285b263b372 2 3 (82553617692681) box12112_24_gram967 box12112_24_gram968
private theorem box12112_24_gram966_checked : box12112_24_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram965_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram966_run box12112_24_gram966_left_eq box12112_24_gram966_right_eq box12112_24_gram967_checked box12112_24_gram968_checked

private def box12112_24_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram965_right.bind (run row12112Orientation.signs 32 0x615454b3b563658261825182b3728632b43281326451435154ba86738173b563b263b453b37276326532b43271324321549642857283b563b263958265825382b372))).map Grid.toRows)
private def box12112_24_gram969_run0 : Option (Grid 12) := box12112_24_gram969_run0Rows.map Grid.ofRows
private theorem box12112_24_gram969_run0_eq : (box12112_24_gram965_right.bind (run row12112Orientation.signs 32 0x615454b3b563658261825182b3728632b43281326451435154ba86738173b563b263b453b37276326532b43271324321549642857283b563b263958265825382b372)) = box12112_24_gram969_run0 := by decide +kernel

private def box12112_24_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram969_run0.bind (run row12112Orientation.signs 1 0x6154))).map Grid.toRows)
private def box12112_24_gram969_run32 : Option (Grid 12) := box12112_24_gram969_run32Rows.map Grid.ofRows
private theorem box12112_24_gram969_run32_eq : (box12112_24_gram969_run0.bind (run row12112Orientation.signs 1 0x6154)) = box12112_24_gram969_run32 := by decide +kernel

private theorem box12112_24_gram969_run : box12112_24_gram965_right.bind (run row12112Orientation.signs 33 0x615454b3b563658261825182b3728632b43281326451435154ba86738173b563b263b453b37276326532b43271324321549642857283b563b263958265825382b372) = box12112_24_gram969_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x615454b3b563658261825182b3728632b43281326451435154ba86738173b563b263b453b37276326532b43271324321549642857283b563b263958265825382b372 box12112_24_gram969_run0_eq (box12112_24_gram969_run32_eq)

def box12112_24_gram969 : Tree 12 := .close 33 0x615454b3b563658261825182b3728632b43281326451435154ba86738173b563b263b453b37276326532b43271324321549642857283b563b263958265825382b372
private theorem box12112_24_gram969_checked : box12112_24_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram965_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram969_run (by decide +kernel)

def box12112_24_gram965 : Tree 12 := .split 19 0x4210b263b372439140317285936243919271752172857563b263726393629271768391626132 2 8 (-106133392324147) box12112_24_gram966 box12112_24_gram969
private theorem box12112_24_gram965_checked : box12112_24_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram959_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram965_run box12112_24_gram965_left_eq box12112_24_gram965_right_eq box12112_24_gram966_checked box12112_24_gram969_checked

def box12112_24_gram959 : Tree 12 := .split 10 0x9271b160728575637263b0634253513260322130 3 6 (78370006716073) box12112_24_gram960 box12112_24_gram965
private theorem box12112_24_gram959_checked : box12112_24_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram957_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram959_run box12112_24_gram959_left_eq box12112_24_gram959_right_eq box12112_24_gram960_checked box12112_24_gram965_checked

def box12112_24_gram957 : Tree 12 := .split 1 0x5120 2 3 (74558552520078) box12112_24_gram958 box12112_24_gram959
private theorem box12112_24_gram957_checked : box12112_24_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram956_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram957_run box12112_24_gram957_left_eq box12112_24_gram957_right_eq box12112_24_gram958_checked box12112_24_gram959_checked

private def box12112_24_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram956_right.bind (run row12112Orientation.signs 13 0x8132823132803260823081302130328660828162806286528632))).map Grid.toRows)
private def box12112_24_gram970_run0 : Option (Grid 12) := box12112_24_gram970_run0Rows.map Grid.ofRows
private theorem box12112_24_gram970_run0_eq : (box12112_24_gram956_right.bind (run row12112Orientation.signs 13 0x8132823132803260823081302130328660828162806286528632)) = box12112_24_gram970_run0 := by decide +kernel

private theorem box12112_24_gram970_run : box12112_24_gram956_right.bind (run row12112Orientation.signs 13 0x8132823132803260823081302130328660828162806286528632) = box12112_24_gram970_run0 :=
  box12112_24_gram970_run0_eq

def box12112_24_gram970 : Tree 12 := .close 13 0x8132823132803260823081302130328660828162806286528632
private theorem box12112_24_gram970_checked : box12112_24_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram956_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram970_run (by decide +kernel)

def box12112_24_gram956 : Tree 12 := .split 5 0x76835063653261326032 2 8 (-94769787918477) box12112_24_gram957 box12112_24_gram970
private theorem box12112_24_gram956_checked : box12112_24_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram955_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram956_run box12112_24_gram956_left_eq box12112_24_gram956_right_eq box12112_24_gram957_checked box12112_24_gram970_checked

private def box12112_24_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram955_right.bind (run row12112Orientation.signs 8 0x86737632728575637263768365326032))).map Grid.toRows)
private def box12112_24_gram971_run0 : Option (Grid 12) := box12112_24_gram971_run0Rows.map Grid.ofRows
private theorem box12112_24_gram971_run0_eq : (box12112_24_gram955_right.bind (run row12112Orientation.signs 8 0x86737632728575637263768365326032)) = box12112_24_gram971_run0 := by decide +kernel

private theorem box12112_24_gram971_run : box12112_24_gram955_right.bind (run row12112Orientation.signs 8 0x86737632728575637263768365326032) = box12112_24_gram971_run0 :=
  box12112_24_gram971_run0_eq

private def box12112_24_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram971_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram971_left : Option (Grid 12) := box12112_24_gram971_leftRows.map Grid.ofRows
private theorem box12112_24_gram971_left_eq : splitChild? row12112Orientation.signs box12112_24_gram971_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram971_left := by decide +kernel

private def box12112_24_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram971_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram971_right : Option (Grid 12) := box12112_24_gram971_rightRows.map Grid.ofRows
private theorem box12112_24_gram971_right_eq : splitChild? row12112Orientation.signs box12112_24_gram971_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram971_right := by decide +kernel

private def box12112_24_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram971_left.bind (run row12112Orientation.signs 3 0x512072855063))).map Grid.toRows)
private def box12112_24_gram972_run0 : Option (Grid 12) := box12112_24_gram972_run0Rows.map Grid.ofRows
private theorem box12112_24_gram972_run0_eq : (box12112_24_gram971_left.bind (run row12112Orientation.signs 3 0x512072855063)) = box12112_24_gram972_run0 := by decide +kernel

private theorem box12112_24_gram972_run : box12112_24_gram971_left.bind (run row12112Orientation.signs 3 0x512072855063) = box12112_24_gram972_run0 :=
  box12112_24_gram972_run0_eq

private def box12112_24_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram972_run0 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram972_left : Option (Grid 12) := box12112_24_gram972_leftRows.map Grid.ofRows
private theorem box12112_24_gram972_left_eq : splitChild? row12112Orientation.signs box12112_24_gram972_run0 0 0 2 3 (74558552520078) false = box12112_24_gram972_left := by decide +kernel

private def box12112_24_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram972_run0 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram972_right : Option (Grid 12) := box12112_24_gram972_rightRows.map Grid.ofRows
private theorem box12112_24_gram972_right_eq : splitChild? row12112Orientation.signs box12112_24_gram972_run0 0 0 2 3 (74558552520078) true = box12112_24_gram972_right := by decide +kernel

private def box12112_24_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram972_left.bind (run row12112Orientation.signs 7 0x7320728370837063806286326032))).map Grid.toRows)
private def box12112_24_gram973_run0 : Option (Grid 12) := box12112_24_gram973_run0Rows.map Grid.ofRows
private theorem box12112_24_gram973_run0_eq : (box12112_24_gram972_left.bind (run row12112Orientation.signs 7 0x7320728370837063806286326032)) = box12112_24_gram973_run0 := by decide +kernel

private theorem box12112_24_gram973_run : box12112_24_gram972_left.bind (run row12112Orientation.signs 7 0x7320728370837063806286326032) = box12112_24_gram973_run0 :=
  box12112_24_gram973_run0_eq

def box12112_24_gram973 : Tree 12 := .close 7 0x7320728370837063806286326032
private theorem box12112_24_gram973_checked : box12112_24_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram972_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram973_run (by decide +kernel)

private def box12112_24_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram972_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b263b372b263b372421040317285439192717521b120b2637263b0634253936291626132513292712130))).map Grid.toRows)
private def box12112_24_gram974_run0 : Option (Grid 12) := box12112_24_gram974_run0Rows.map Grid.ofRows
private theorem box12112_24_gram974_run0_eq : (box12112_24_gram972_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b263b372b263b372421040317285439192717521b120b2637263b0634253936291626132513292712130)) = box12112_24_gram974_run0 := by decide +kernel

private theorem box12112_24_gram974_run : box12112_24_gram972_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b263b372b263b372421040317285439192717521b120b2637263b0634253936291626132513292712130) = box12112_24_gram974_run0 :=
  box12112_24_gram974_run0_eq

private def box12112_24_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram974_run0 0 0 3 6 (102012884035909) false).map Grid.toRows)
private def box12112_24_gram974_left : Option (Grid 12) := box12112_24_gram974_leftRows.map Grid.ofRows
private theorem box12112_24_gram974_left_eq : splitChild? row12112Orientation.signs box12112_24_gram974_run0 0 0 3 6 (102012884035909) false = box12112_24_gram974_left := by decide +kernel

private def box12112_24_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram974_run0 0 0 3 6 (102012884035909) true).map Grid.toRows)
private def box12112_24_gram974_right : Option (Grid 12) := box12112_24_gram974_rightRows.map Grid.ofRows
private theorem box12112_24_gram974_right_eq : splitChild? row12112Orientation.signs box12112_24_gram974_run0 0 0 3 6 (102012884035909) true = box12112_24_gram974_right := by decide +kernel

private def box12112_24_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram974_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1726451423054bab563b263b372b362b4324321423042104296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b37293629162653261326032))).map Grid.toRows)
private def box12112_24_gram975_run0 : Option (Grid 12) := box12112_24_gram975_run0Rows.map Grid.ofRows
private theorem box12112_24_gram975_run0_eq : (box12112_24_gram974_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1726451423054bab563b263b372b362b4324321423042104296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b37293629162653261326032)) = box12112_24_gram975_run0 := by decide +kernel

private def box12112_24_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram975_run0.bind (run row12112Orientation.signs 12 0xb241b4214296b1726451423054bab563b263b372b362b432))).map Grid.toRows)
private def box12112_24_gram975_run32 : Option (Grid 12) := box12112_24_gram975_run32Rows.map Grid.ofRows
private theorem box12112_24_gram975_run32_eq : (box12112_24_gram975_run0.bind (run row12112Orientation.signs 12 0xb241b4214296b1726451423054bab563b263b372b362b432)) = box12112_24_gram975_run32 := by decide +kernel

private theorem box12112_24_gram975_run : box12112_24_gram974_left.bind (run row12112Orientation.signs 44 0xb241b4214296b1726451423054bab563b263b372b362b4324321423042104296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b37293629162653261326032) = box12112_24_gram975_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb241b4214296b1726451423054bab563b263b372b362b4324321423042104296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b37293629162653261326032 box12112_24_gram975_run0_eq (box12112_24_gram975_run32_eq)

def box12112_24_gram975 : Tree 12 := .close 44 0xb241b4214296b1726451423054bab563b263b372b362b4324321423042104296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b37293629162653261326032
private theorem box12112_24_gram975_checked : box12112_24_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram974_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram975_run (by decide +kernel)

private def box12112_24_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram974_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1726451425154bab563b263b43243214210b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263b372916265326132))).map Grid.toRows)
private def box12112_24_gram976_run0 : Option (Grid 12) := box12112_24_gram976_run0Rows.map Grid.ofRows
private theorem box12112_24_gram976_run0_eq : (box12112_24_gram974_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1726451425154bab563b263b43243214210b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263b372916265326132)) = box12112_24_gram976_run0 := by decide +kernel

private def box12112_24_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram976_run0.bind (run row12112Orientation.signs 3 0xb241b4214296))).map Grid.toRows)
private def box12112_24_gram976_run32 : Option (Grid 12) := box12112_24_gram976_run32Rows.map Grid.ofRows
private theorem box12112_24_gram976_run32_eq : (box12112_24_gram976_run0.bind (run row12112Orientation.signs 3 0xb241b4214296)) = box12112_24_gram976_run32 := by decide +kernel

private theorem box12112_24_gram976_run : box12112_24_gram974_right.bind (run row12112Orientation.signs 35 0xb241b4214296b1726451425154bab563b263b43243214210b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263b372916265326132) = box12112_24_gram976_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb241b4214296b1726451425154bab563b263b43243214210b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263b372916265326132 box12112_24_gram976_run0_eq (box12112_24_gram976_run32_eq)

def box12112_24_gram976 : Tree 12 := .close 35 0xb241b4214296b1726451425154bab563b263b43243214210b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263b372916265326132
private theorem box12112_24_gram976_checked : box12112_24_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram974_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram976_run (by decide +kernel)

def box12112_24_gram974 : Tree 12 := .split 26 0xb263b372b362b263b372b263b372b263b372421040317285439192717521b120b2637263b0634253936291626132513292712130 3 6 (102012884035909) box12112_24_gram975 box12112_24_gram976
private theorem box12112_24_gram974_checked : box12112_24_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram972_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram974_run box12112_24_gram974_left_eq box12112_24_gram974_right_eq box12112_24_gram975_checked box12112_24_gram976_checked

def box12112_24_gram972 : Tree 12 := .split 3 0x512072855063 2 3 (74558552520078) box12112_24_gram973 box12112_24_gram974
private theorem box12112_24_gram972_checked : box12112_24_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram971_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram972_run box12112_24_gram972_left_eq box12112_24_gram972_right_eq box12112_24_gram973_checked box12112_24_gram974_checked

private def box12112_24_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram971_right.bind (run row12112Orientation.signs 10 0x8732728032607230708370636082806286328620))).map Grid.toRows)
private def box12112_24_gram977_run0 : Option (Grid 12) := box12112_24_gram977_run0Rows.map Grid.ofRows
private theorem box12112_24_gram977_run0_eq : (box12112_24_gram971_right.bind (run row12112Orientation.signs 10 0x8732728032607230708370636082806286328620)) = box12112_24_gram977_run0 := by decide +kernel

private theorem box12112_24_gram977_run : box12112_24_gram971_right.bind (run row12112Orientation.signs 10 0x8732728032607230708370636082806286328620) = box12112_24_gram977_run0 :=
  box12112_24_gram977_run0_eq

def box12112_24_gram977 : Tree 12 := .close 10 0x8732728032607230708370636082806286328620
private theorem box12112_24_gram977_checked : box12112_24_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram971_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram977_run (by decide +kernel)

def box12112_24_gram971 : Tree 12 := .split 8 0x86737632728575637263768365326032 2 8 (-94769787918477) box12112_24_gram972 box12112_24_gram977
private theorem box12112_24_gram971_checked : box12112_24_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram955_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram971_run box12112_24_gram971_left_eq box12112_24_gram971_right_eq box12112_24_gram972_checked box12112_24_gram977_checked

def box12112_24_gram955 : Tree 12 := .split 1 0x2130 3 6 (90191445375991) box12112_24_gram956 box12112_24_gram971
private theorem box12112_24_gram955_checked : box12112_24_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram951_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram955_run box12112_24_gram955_left_eq box12112_24_gram955_right_eq box12112_24_gram956_checked box12112_24_gram971_checked

def box12112_24_gram951 : Tree 12 := .split 1 0x6582 2 3 (58568422174871) box12112_24_gram952 box12112_24_gram955
private theorem box12112_24_gram951_checked : box12112_24_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram950_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram951_run box12112_24_gram951_left_eq box12112_24_gram951_right_eq box12112_24_gram952_checked box12112_24_gram955_checked

private theorem box12112_24_gram978_run : box12112_24_gram950_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram950_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram950_right

private def box12112_24_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram950_right 0 0 2 3 (58568422174871) false).map Grid.toRows)
private def box12112_24_gram978_left : Option (Grid 12) := box12112_24_gram978_leftRows.map Grid.ofRows
private theorem box12112_24_gram978_left_eq : splitChild? row12112Orientation.signs box12112_24_gram950_right 0 0 2 3 (58568422174871) false = box12112_24_gram978_left := by decide +kernel

private def box12112_24_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram950_right 0 0 2 3 (58568422174871) true).map Grid.toRows)
private def box12112_24_gram978_right : Option (Grid 12) := box12112_24_gram978_rightRows.map Grid.ofRows
private theorem box12112_24_gram978_right_eq : splitChild? row12112Orientation.signs box12112_24_gram950_right 0 0 2 3 (58568422174871) true = box12112_24_gram978_right := by decide +kernel

private def box12112_24_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram978_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032))).map Grid.toRows)
private def box12112_24_gram979_run0 : Option (Grid 12) := box12112_24_gram979_run0Rows.map Grid.ofRows
private theorem box12112_24_gram979_run0_eq : (box12112_24_gram978_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032)) = box12112_24_gram979_run0 := by decide +kernel

private theorem box12112_24_gram979_run : box12112_24_gram978_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032) = box12112_24_gram979_run0 :=
  box12112_24_gram979_run0_eq

def box12112_24_gram979 : Tree 12 := .close 8 0x60526532658250628620658260826032
private theorem box12112_24_gram979_checked : box12112_24_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram978_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram979_run (by decide +kernel)

private def box12112_24_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram978_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_24_gram980_run0 : Option (Grid 12) := box12112_24_gram980_run0Rows.map Grid.ofRows
private theorem box12112_24_gram980_run0_eq : (box12112_24_gram978_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_24_gram980_run0 := by decide +kernel

private theorem box12112_24_gram980_run : box12112_24_gram978_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_24_gram980_run0 :=
  box12112_24_gram980_run0_eq

def box12112_24_gram980 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_24_gram980_checked : box12112_24_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram978_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram980_run (by decide +kernel)

def box12112_24_gram978 : Tree 12 := .split 0 0x0 2 3 (58568422174871) box12112_24_gram979 box12112_24_gram980
private theorem box12112_24_gram978_checked : box12112_24_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram950_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram978_run box12112_24_gram978_left_eq box12112_24_gram978_right_eq box12112_24_gram979_checked box12112_24_gram980_checked

def box12112_24_gram950 : Tree 12 := .split 2 0x61308673 2 8 (-72042579107137) box12112_24_gram951 box12112_24_gram978
theorem box12112_24_gram950_checked : box12112_24_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram880_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram950_run box12112_24_gram950_left_eq box12112_24_gram950_right_eq box12112_24_gram951_checked box12112_24_gram978_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
