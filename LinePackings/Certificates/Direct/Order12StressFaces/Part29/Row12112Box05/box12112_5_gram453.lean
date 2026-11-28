module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_5_gram453_run : box12112_5_gram452_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram452_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram452_left

private def box12112_5_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram452_left 0 0 2 3 (77451856289956) false).map Grid.toRows)
private def box12112_5_gram453_left : Option (Grid 12) := box12112_5_gram453_leftRows.map Grid.ofRows
private theorem box12112_5_gram453_left_eq : splitChild? row12112Orientation.signs box12112_5_gram452_left 0 0 2 3 (77451856289956) false = box12112_5_gram453_left := by decide +kernel

private def box12112_5_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram452_left 0 0 2 3 (77451856289956) true).map Grid.toRows)
private def box12112_5_gram453_right : Option (Grid 12) := box12112_5_gram453_rightRows.map Grid.ofRows
private theorem box12112_5_gram453_right_eq : splitChild? row12112Orientation.signs box12112_5_gram452_left 0 0 2 3 (77451856289956) true = box12112_5_gram453_right := by decide +kernel

private def box12112_5_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram453_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362))).map Grid.toRows)
private def box12112_5_gram454_run0 : Option (Grid 12) := box12112_5_gram454_run0Rows.map Grid.ofRows
private theorem box12112_5_gram454_run0_eq : (box12112_5_gram453_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362)) = box12112_5_gram454_run0 := by decide +kernel

private theorem box12112_5_gram454_run : box12112_5_gram453_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362) = box12112_5_gram454_run0 :=
  box12112_5_gram454_run0_eq

private def box12112_5_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram454_run0 0 0 3 6 (156536074337516) false).map Grid.toRows)
private def box12112_5_gram454_left : Option (Grid 12) := box12112_5_gram454_leftRows.map Grid.ofRows
private theorem box12112_5_gram454_left_eq : splitChild? row12112Orientation.signs box12112_5_gram454_run0 0 0 3 6 (156536074337516) false = box12112_5_gram454_left := by decide +kernel

private def box12112_5_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram454_run0 0 0 3 6 (156536074337516) true).map Grid.toRows)
private def box12112_5_gram454_right : Option (Grid 12) := box12112_5_gram454_rightRows.map Grid.ofRows
private theorem box12112_5_gram454_right_eq : splitChild? row12112Orientation.signs box12112_5_gram454_run0 0 0 3 6 (156536074337516) true = box12112_5_gram454_right := by decide +kernel

private def box12112_5_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram454_left.bind (run row12112Orientation.signs 32 0xb263658282312130b38732b6b873b362b38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b26332b6b173b362b387b873b263b362b387b873b263b362b2636130))).map Grid.toRows)
private def box12112_5_gram455_run0 : Option (Grid 12) := box12112_5_gram455_run0Rows.map Grid.ofRows
private theorem box12112_5_gram455_run0_eq : (box12112_5_gram454_left.bind (run row12112Orientation.signs 32 0xb263658282312130b38732b6b873b362b38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b26332b6b173b362b387b873b263b362b387b873b263b362b2636130)) = box12112_5_gram455_run0 := by decide +kernel

private def box12112_5_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram455_run0.bind (run row12112Orientation.signs 8 0xb263658282312130b38732b6b873b362))).map Grid.toRows)
private def box12112_5_gram455_run32 : Option (Grid 12) := box12112_5_gram455_run32Rows.map Grid.ofRows
private theorem box12112_5_gram455_run32_eq : (box12112_5_gram455_run0.bind (run row12112Orientation.signs 8 0xb263658282312130b38732b6b873b362)) = box12112_5_gram455_run32 := by decide +kernel

private theorem box12112_5_gram455_run : box12112_5_gram454_left.bind (run row12112Orientation.signs 40 0xb263658282312130b38732b6b873b362b38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b26332b6b173b362b387b873b263b362b387b873b263b362b2636130) = box12112_5_gram455_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb263658282312130b38732b6b873b362b38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b26332b6b173b362b387b873b263b362b387b873b263b362b2636130 box12112_5_gram455_run0_eq (box12112_5_gram455_run32_eq)

private def box12112_5_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram455_run32 0 0 2 8 (-152723273775671) false).map Grid.toRows)
private def box12112_5_gram455_left : Option (Grid 12) := box12112_5_gram455_leftRows.map Grid.ofRows
private theorem box12112_5_gram455_left_eq : splitChild? row12112Orientation.signs box12112_5_gram455_run32 0 0 2 8 (-152723273775671) false = box12112_5_gram455_left := by decide +kernel

private def box12112_5_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram455_run32 0 0 2 8 (-152723273775671) true).map Grid.toRows)
private def box12112_5_gram455_right : Option (Grid 12) := box12112_5_gram455_rightRows.map Grid.ofRows
private theorem box12112_5_gram455_right_eq : splitChild? row12112Orientation.signs box12112_5_gram455_run32 0 0 2 8 (-152723273775671) true = box12112_5_gram455_right := by decide +kernel

private def box12112_5_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram455_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628652))).map Grid.toRows)
private def box12112_5_gram456_run0 : Option (Grid 12) := box12112_5_gram456_run0Rows.map Grid.ofRows
private theorem box12112_5_gram456_run0_eq : (box12112_5_gram455_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628652)) = box12112_5_gram456_run0 := by decide +kernel

private def box12112_5_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram456_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_5_gram456_run32 : Option (Grid 12) := box12112_5_gram456_run32Rows.map Grid.ofRows
private theorem box12112_5_gram456_run32_eq : (box12112_5_gram456_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_5_gram456_run32 := by decide +kernel

private theorem box12112_5_gram456_run : box12112_5_gram455_left.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628652) = box12112_5_gram456_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628652 box12112_5_gram456_run0_eq (box12112_5_gram456_run32_eq)

private def box12112_5_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram456_run32 0 0 3 6 (132356016076618) false).map Grid.toRows)
private def box12112_5_gram456_left : Option (Grid 12) := box12112_5_gram456_leftRows.map Grid.ofRows
private theorem box12112_5_gram456_left_eq : splitChild? row12112Orientation.signs box12112_5_gram456_run32 0 0 3 6 (132356016076618) false = box12112_5_gram456_left := by decide +kernel

private def box12112_5_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram456_run32 0 0 3 6 (132356016076618) true).map Grid.toRows)
private def box12112_5_gram456_right : Option (Grid 12) := box12112_5_gram456_rightRows.map Grid.ofRows
private theorem box12112_5_gram456_right_eq : splitChild? row12112Orientation.signs box12112_5_gram456_run32 0 0 3 6 (132356016076618) true = box12112_5_gram456_right := by decide +kernel

private def box12112_5_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram456_left.bind (run row12112Orientation.signs 32 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b65186a8b5a285728576b372b3b873b5637563b2638653b36281326132823121305120b38732b6a8b576837283b873b563b2635063b36265328132603282312130))).map Grid.toRows)
private def box12112_5_gram457_run0 : Option (Grid 12) := box12112_5_gram457_run0Rows.map Grid.ofRows
private theorem box12112_5_gram457_run0_eq : (box12112_5_gram456_left.bind (run row12112Orientation.signs 32 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b65186a8b5a285728576b372b3b873b5637563b2638653b36281326132823121305120b38732b6a8b576837283b873b563b2635063b36265328132603282312130)) = box12112_5_gram457_run0 := by decide +kernel

private def box12112_5_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram457_run0.bind (run row12112Orientation.signs 32 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b6))).map Grid.toRows)
private def box12112_5_gram457_run32 : Option (Grid 12) := box12112_5_gram457_run32Rows.map Grid.ofRows
private theorem box12112_5_gram457_run32_eq : (box12112_5_gram457_run0.bind (run row12112Orientation.signs 32 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b6)) = box12112_5_gram457_run32 := by decide +kernel

private def box12112_5_gram457_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram457_run32.bind (run row12112Orientation.signs 32 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a1328132))).map Grid.toRows)
private def box12112_5_gram457_run64 : Option (Grid 12) := box12112_5_gram457_run64Rows.map Grid.ofRows
private theorem box12112_5_gram457_run64_eq : (box12112_5_gram457_run32.bind (run row12112Orientation.signs 32 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a1328132)) = box12112_5_gram457_run64 := by decide +kernel

private def box12112_5_gram457_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram457_run64.bind (run row12112Orientation.signs 7 0x82b5b5a3b263a3b2b362a3212130))).map Grid.toRows)
private def box12112_5_gram457_run96 : Option (Grid 12) := box12112_5_gram457_run96Rows.map Grid.ofRows
private theorem box12112_5_gram457_run96_eq : (box12112_5_gram457_run64.bind (run row12112Orientation.signs 7 0x82b5b5a3b263a3b2b362a3212130)) = box12112_5_gram457_run96 := by decide +kernel

private theorem box12112_5_gram457_run : box12112_5_gram456_left.bind (run row12112Orientation.signs 103 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b65186a8b5a285728576b372b3b873b5637563b2638653b36281326132823121305120b38732b6a8b576837283b873b563b2635063b36265328132603282312130) = box12112_5_gram457_run96 :=
  run_from_eq row12112Orientation.signs 32 71 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b65186a8b5a285728576b372b3b873b5637563b2638653b36281326132823121305120b38732b6a8b576837283b873b563b2635063b36265328132603282312130 box12112_5_gram457_run0_eq (run_from_eq row12112Orientation.signs 32 39 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b6 box12112_5_gram457_run32_eq (run_from_eq row12112Orientation.signs 32 7 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a1328132 box12112_5_gram457_run64_eq (box12112_5_gram457_run96_eq)))

def box12112_5_gram457 : Tree 12 := .close 103 0x82b5b5a3b263a3b2b362a3212130b38732b6a194b873b263a2539172b362a132a3212130a2b8a3b7b38732b6a8b5a2857285a19472b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281526532813251328231a7212130b38732b65186a8b5a285728576b372b3b873b5637563b2638653b36281326132823121305120b38732b6a8b576837283b873b563b2635063b36265328132603282312130
private theorem box12112_5_gram457_checked : box12112_5_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram456_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram457_run (by decide +kernel)

private def box12112_5_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram456_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_5_gram458_run0 : Option (Grid 12) := box12112_5_gram458_run0Rows.map Grid.ofRows
private theorem box12112_5_gram458_run0_eq : (box12112_5_gram456_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_5_gram458_run0 := by decide +kernel

private theorem box12112_5_gram458_run : box12112_5_gram456_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_5_gram458_run0 :=
  box12112_5_gram458_run0_eq

def box12112_5_gram458 : Tree 12 := .close 2 0x803232b6
private theorem box12112_5_gram458_checked : box12112_5_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram458_run (by decide +kernel)

def box12112_5_gram456 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3628652 3 6 (132356016076618) box12112_5_gram457 box12112_5_gram458
private theorem box12112_5_gram456_checked : box12112_5_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram456_run box12112_5_gram456_left_eq box12112_5_gram456_right_eq box12112_5_gram457_checked box12112_5_gram458_checked

private def box12112_5_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram455_right.bind (run row12112Orientation.signs 21 0x32b6b387b873b362b387b873b26332b6b362b387b873b263b362b38732b6b873b263b38732b6b873b362))).map Grid.toRows)
private def box12112_5_gram459_run0 : Option (Grid 12) := box12112_5_gram459_run0Rows.map Grid.ofRows
private theorem box12112_5_gram459_run0_eq : (box12112_5_gram455_right.bind (run row12112Orientation.signs 21 0x32b6b387b873b362b387b873b26332b6b362b387b873b263b362b38732b6b873b263b38732b6b873b362)) = box12112_5_gram459_run0 := by decide +kernel

private theorem box12112_5_gram459_run : box12112_5_gram455_right.bind (run row12112Orientation.signs 21 0x32b6b387b873b362b387b873b26332b6b362b387b873b263b362b38732b6b873b263b38732b6b873b362) = box12112_5_gram459_run0 :=
  box12112_5_gram459_run0_eq

private def box12112_5_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram459_run0 0 0 3 6 (132356016076618) false).map Grid.toRows)
private def box12112_5_gram459_left : Option (Grid 12) := box12112_5_gram459_leftRows.map Grid.ofRows
private theorem box12112_5_gram459_left_eq : splitChild? row12112Orientation.signs box12112_5_gram459_run0 0 0 3 6 (132356016076618) false = box12112_5_gram459_left := by decide +kernel

private def box12112_5_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram459_run0 0 0 3 6 (132356016076618) true).map Grid.toRows)
private def box12112_5_gram459_right : Option (Grid 12) := box12112_5_gram459_rightRows.map Grid.ofRows
private theorem box12112_5_gram459_right_eq : splitChild? row12112Orientation.signs box12112_5_gram459_run0 0 0 3 6 (132356016076618) true = box12112_5_gram459_right := by decide +kernel

private def box12112_5_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram459_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b1729172b362653271325132213053b832b67285b873b5637563b263b372728576b372b37563b2637263b36251207683b263506365326032))).map Grid.toRows)
private def box12112_5_gram460_run0 : Option (Grid 12) := box12112_5_gram460_run0Rows.map Grid.ofRows
private theorem box12112_5_gram460_run0_eq : (box12112_5_gram459_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b1729172b362653271325132213053b832b67285b873b5637563b263b372728576b372b37563b2637263b36251207683b263506365326032)) = box12112_5_gram460_run0 := by decide +kernel

private def box12112_5_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram460_run0.bind (run row12112Orientation.signs 2 0xb1a5a194))).map Grid.toRows)
private def box12112_5_gram460_run32 : Option (Grid 12) := box12112_5_gram460_run32Rows.map Grid.ofRows
private theorem box12112_5_gram460_run32_eq : (box12112_5_gram460_run0.bind (run row12112Orientation.signs 2 0xb1a5a194)) = box12112_5_gram460_run32 := by decide +kernel

private theorem box12112_5_gram460_run : box12112_5_gram459_left.bind (run row12112Orientation.signs 34 0xb1a5a194b583b873b563b372b1729172b362653271325132213053b832b67285b873b5637563b263b372728576b372b37563b2637263b36251207683b263506365326032) = box12112_5_gram460_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5a194b583b873b563b372b1729172b362653271325132213053b832b67285b873b5637563b263b372728576b372b37563b2637263b36251207683b263506365326032 box12112_5_gram460_run0_eq (box12112_5_gram460_run32_eq)

def box12112_5_gram460 : Tree 12 := .close 34 0xb1a5a194b583b873b563b372b1729172b362653271325132213053b832b67285b873b5637563b263b372728576b372b37563b2637263b36251207683b263506365326032
private theorem box12112_5_gram460_checked : box12112_5_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram459_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram460_run (by decide +kernel)

private def box12112_5_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram459_right.bind (run row12112Orientation.signs 10 0xb365b583b873b3626532b38732b6b873b263b362))).map Grid.toRows)
private def box12112_5_gram461_run0 : Option (Grid 12) := box12112_5_gram461_run0Rows.map Grid.ofRows
private theorem box12112_5_gram461_run0_eq : (box12112_5_gram459_right.bind (run row12112Orientation.signs 10 0xb365b583b873b3626532b38732b6b873b263b362)) = box12112_5_gram461_run0 := by decide +kernel

private theorem box12112_5_gram461_run : box12112_5_gram459_right.bind (run row12112Orientation.signs 10 0xb365b583b873b3626532b38732b6b873b263b362) = box12112_5_gram461_run0 :=
  box12112_5_gram461_run0_eq

def box12112_5_gram461 : Tree 12 := .close 10 0xb365b583b873b3626532b38732b6b873b263b362
private theorem box12112_5_gram461_checked : box12112_5_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram461_run (by decide +kernel)

def box12112_5_gram459 : Tree 12 := .split 21 0x32b6b387b873b362b387b873b26332b6b362b387b873b263b362b38732b6b873b263b38732b6b873b362 3 6 (132356016076618) box12112_5_gram460 box12112_5_gram461
private theorem box12112_5_gram459_checked : box12112_5_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram459_run box12112_5_gram459_left_eq box12112_5_gram459_right_eq box12112_5_gram460_checked box12112_5_gram461_checked

def box12112_5_gram455 : Tree 12 := .split 40 0xb263658282312130b38732b6b873b362b38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b26332b6b173b362b387b873b263b362b387b873b263b362b2636130 2 8 (-152723273775671) box12112_5_gram456 box12112_5_gram459
private theorem box12112_5_gram455_checked : box12112_5_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram455_run box12112_5_gram455_left_eq box12112_5_gram455_right_eq box12112_5_gram456_checked box12112_5_gram459_checked

private def box12112_5_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram454_right.bind (run row12112Orientation.signs 8 0x628386528231213032b6b38665838673))).map Grid.toRows)
private def box12112_5_gram462_run0 : Option (Grid 12) := box12112_5_gram462_run0Rows.map Grid.ofRows
private theorem box12112_5_gram462_run0_eq : (box12112_5_gram454_right.bind (run row12112Orientation.signs 8 0x628386528231213032b6b38665838673)) = box12112_5_gram462_run0 := by decide +kernel

private theorem box12112_5_gram462_run : box12112_5_gram454_right.bind (run row12112Orientation.signs 8 0x628386528231213032b6b38665838673) = box12112_5_gram462_run0 :=
  box12112_5_gram462_run0_eq

def box12112_5_gram462 : Tree 12 := .close 8 0x628386528231213032b6b38665838673
private theorem box12112_5_gram462_checked : box12112_5_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram462_run (by decide +kernel)

def box12112_5_gram454 : Tree 12 := .split 5 0xb387b873b387b873b362 3 6 (156536074337516) box12112_5_gram455 box12112_5_gram462
private theorem box12112_5_gram454_checked : box12112_5_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram454_run box12112_5_gram454_left_eq box12112_5_gram454_right_eq box12112_5_gram455_checked box12112_5_gram462_checked

private def box12112_5_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram453_right.bind (run row12112Orientation.signs 32 0x3210823121303210b387b873b062603221303210b3877283b8736582b3628132823121303210b29686739271762121306120321072838132613221303210823172302130))).map Grid.toRows)
private def box12112_5_gram463_run0 : Option (Grid 12) := box12112_5_gram463_run0Rows.map Grid.ofRows
private theorem box12112_5_gram463_run0_eq : (box12112_5_gram453_right.bind (run row12112Orientation.signs 32 0x3210823121303210b387b873b062603221303210b3877283b8736582b3628132823121303210b29686739271762121306120321072838132613221303210823172302130)) = box12112_5_gram463_run0 := by decide +kernel

private def box12112_5_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram463_run0.bind (run row12112Orientation.signs 2 0x32108231))).map Grid.toRows)
private def box12112_5_gram463_run32 : Option (Grid 12) := box12112_5_gram463_run32Rows.map Grid.ofRows
private theorem box12112_5_gram463_run32_eq : (box12112_5_gram463_run0.bind (run row12112Orientation.signs 2 0x32108231)) = box12112_5_gram463_run32 := by decide +kernel

private theorem box12112_5_gram463_run : box12112_5_gram453_right.bind (run row12112Orientation.signs 34 0x3210823121303210b387b873b062603221303210b3877283b8736582b3628132823121303210b29686739271762121306120321072838132613221303210823172302130) = box12112_5_gram463_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x3210823121303210b387b873b062603221303210b3877283b8736582b3628132823121303210b29686739271762121306120321072838132613221303210823172302130 box12112_5_gram463_run0_eq (box12112_5_gram463_run32_eq)

private def box12112_5_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram463_run32 0 0 3 6 (156536074337516) false).map Grid.toRows)
private def box12112_5_gram463_left : Option (Grid 12) := box12112_5_gram463_leftRows.map Grid.ofRows
private theorem box12112_5_gram463_left_eq : splitChild? row12112Orientation.signs box12112_5_gram463_run32 0 0 3 6 (156536074337516) false = box12112_5_gram463_left := by decide +kernel

private def box12112_5_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram463_run32 0 0 3 6 (156536074337516) true).map Grid.toRows)
private def box12112_5_gram463_right : Option (Grid 12) := box12112_5_gram463_rightRows.map Grid.ofRows
private theorem box12112_5_gram463_right_eq : splitChild? row12112Orientation.signs box12112_5_gram463_run32 0 0 3 6 (156536074337516) true = box12112_5_gram463_right := by decide +kernel

private def box12112_5_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram463_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b3877285b87343917521b362936251325186a1948673b173b2639162516265326132))).map Grid.toRows)
private def box12112_5_gram464_run0 : Option (Grid 12) := box12112_5_gram464_run0Rows.map Grid.ofRows
private theorem box12112_5_gram464_run0_eq : (box12112_5_gram463_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b3877285b87343917521b362936251325186a1948673b173b2639162516265326132)) = box12112_5_gram464_run0 := by decide +kernel

private def box12112_5_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram464_run0.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b362b387b873b263b362b387))).map Grid.toRows)
private def box12112_5_gram464_run32 : Option (Grid 12) := box12112_5_gram464_run32Rows.map Grid.ofRows
private theorem box12112_5_gram464_run32_eq : (box12112_5_gram464_run0.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b362b387b873b263b362b387)) = box12112_5_gram464_run32 := by decide +kernel

private theorem box12112_5_gram464_run : box12112_5_gram463_left.bind (run row12112Orientation.signs 45 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b3877285b87343917521b362936251325186a1948673b173b2639162516265326132) = box12112_5_gram464_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b3877285b87343917521b362936251325186a1948673b173b2639162516265326132 box12112_5_gram464_run0_eq (box12112_5_gram464_run32_eq)

private def box12112_5_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram464_run32 0 0 3 6 (132356016076618) false).map Grid.toRows)
private def box12112_5_gram464_left : Option (Grid 12) := box12112_5_gram464_leftRows.map Grid.ofRows
private theorem box12112_5_gram464_left_eq : splitChild? row12112Orientation.signs box12112_5_gram464_run32 0 0 3 6 (132356016076618) false = box12112_5_gram464_left := by decide +kernel

private def box12112_5_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram464_run32 0 0 3 6 (132356016076618) true).map Grid.toRows)
private def box12112_5_gram464_right : Option (Grid 12) := box12112_5_gram464_rightRows.map Grid.ofRows
private theorem box12112_5_gram464_right_eq : splitChild? row12112Orientation.signs box12112_5_gram464_run32 0 0 3 6 (132356016076618) true = box12112_5_gram464_right := by decide +kernel

private def box12112_5_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram464_left.bind (run row12112Orientation.signs 32 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873b263b372b362936292717521b98072b3b873b263b063b372b3627285b263b372b36290717521b26372637063b372b3627683b263b36291629062653261326032))).map Grid.toRows)
private def box12112_5_gram465_run0 : Option (Grid 12) := box12112_5_gram465_run0Rows.map Grid.ofRows
private theorem box12112_5_gram465_run0_eq : (box12112_5_gram464_left.bind (run row12112Orientation.signs 32 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873b263b372b362936292717521b98072b3b873b263b063b372b3627285b263b372b36290717521b26372637063b372b3627683b263b36291629062653261326032)) = box12112_5_gram465_run0 := by decide +kernel

private def box12112_5_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram465_run0.bind (run row12112Orientation.signs 32 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873))).map Grid.toRows)
private def box12112_5_gram465_run32 : Option (Grid 12) := box12112_5_gram465_run32Rows.map Grid.ofRows
private theorem box12112_5_gram465_run32_eq : (box12112_5_gram465_run0.bind (run row12112Orientation.signs 32 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873)) = box12112_5_gram465_run32 := by decide +kernel

private def box12112_5_gram465_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram465_run32.bind (run row12112Orientation.signs 32 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521))).map Grid.toRows)
private def box12112_5_gram465_run64 : Option (Grid 12) := box12112_5_gram465_run64Rows.map Grid.ofRows
private theorem box12112_5_gram465_run64_eq : (box12112_5_gram465_run32.bind (run row12112Orientation.signs 32 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521)) = box12112_5_gram465_run64 := by decide +kernel

private def box12112_5_gram465_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram465_run64.bind (run row12112Orientation.signs 29 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0))).map Grid.toRows)
private def box12112_5_gram465_run96 : Option (Grid 12) := box12112_5_gram465_run96Rows.map Grid.ofRows
private theorem box12112_5_gram465_run96_eq : (box12112_5_gram465_run64.bind (run row12112Orientation.signs 29 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0)) = box12112_5_gram465_run96 := by decide +kernel

private theorem box12112_5_gram465_run : box12112_5_gram464_left.bind (run row12112Orientation.signs 125 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873b263b372b362936292717521b98072b3b873b263b063b372b3627285b263b372b36290717521b26372637063b372b3627683b263b36291629062653261326032) = box12112_5_gram465_run96 :=
  run_from_eq row12112Orientation.signs 32 93 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873b263b372b362936292717521b98072b3b873b263b063b372b3627285b263b372b36290717521b26372637063b372b3627683b263b36291629062653261326032 box12112_5_gram465_run0_eq (run_from_eq row12112Orientation.signs 32 61 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873 box12112_5_gram465_run32_eq (run_from_eq row12112Orientation.signs 32 29 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521 box12112_5_gram465_run64_eq (box12112_5_gram465_run96_eq)))

def box12112_5_gram465 : Tree 12 := .close 125 0xb194b972b172b962b43272b142b1927143514251b321b48054ba51ba7285b1a472b3b873b563b263b063b372b172b362a152a2b14031752184b0b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b132439192714031752184b093b6728572b3b873b263b063b372b962b36293624391927140317521b98093b6728572b3b873b263b372b3629362439192717521b98093b6728572b3b873b263b372b362936292717521b98072b3b873b263b063b372b3627285b263b372b36290717521b26372637063b372b3627683b263b36291629062653261326032
private theorem box12112_5_gram465_checked : box12112_5_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram464_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram465_run (by decide +kernel)

private def box12112_5_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram464_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b3628231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b362936290627632653261326032))).map Grid.toRows)
private def box12112_5_gram466_run0 : Option (Grid 12) := box12112_5_gram466_run0Rows.map Grid.ofRows
private theorem box12112_5_gram466_run0_eq : (box12112_5_gram464_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b3628231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b362936290627632653261326032)) = box12112_5_gram466_run0 := by decide +kernel

private def box12112_5_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram466_run0.bind (run row12112Orientation.signs 17 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b57285))).map Grid.toRows)
private def box12112_5_gram466_run32 : Option (Grid 12) := box12112_5_gram466_run32Rows.map Grid.ofRows
private theorem box12112_5_gram466_run32_eq : (box12112_5_gram466_run0.bind (run row12112Orientation.signs 17 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b57285)) = box12112_5_gram466_run32 := by decide +kernel

private theorem box12112_5_gram466_run : box12112_5_gram464_right.bind (run row12112Orientation.signs 49 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b3628231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b362936290627632653261326032) = box12112_5_gram466_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b3628231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b362936290627632653261326032 box12112_5_gram466_run0_eq (box12112_5_gram466_run32_eq)

def box12112_5_gram466 : Tree 12 := .close 49 0xb1a4a194a953b1729172a1525132b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b3628231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b362936290627632653261326032
private theorem box12112_5_gram466_checked : box12112_5_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram464_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram466_run (by decide +kernel)

def box12112_5_gram464 : Tree 12 := .split 45 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b3877285b87343917521b362936251325186a1948673b173b2639162516265326132 3 6 (132356016076618) box12112_5_gram465 box12112_5_gram466
private theorem box12112_5_gram464_checked : box12112_5_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram463_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram464_run box12112_5_gram464_left_eq box12112_5_gram464_right_eq box12112_5_gram465_checked box12112_5_gram466_checked

private def box12112_5_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram463_right.bind (run row12112Orientation.signs 15 0x86536582536286526352653232b653866385826565838673653276216130))).map Grid.toRows)
private def box12112_5_gram467_run0 : Option (Grid 12) := box12112_5_gram467_run0Rows.map Grid.ofRows
private theorem box12112_5_gram467_run0_eq : (box12112_5_gram463_right.bind (run row12112Orientation.signs 15 0x86536582536286526352653232b653866385826565838673653276216130)) = box12112_5_gram467_run0 := by decide +kernel

private theorem box12112_5_gram467_run : box12112_5_gram463_right.bind (run row12112Orientation.signs 15 0x86536582536286526352653232b653866385826565838673653276216130) = box12112_5_gram467_run0 :=
  box12112_5_gram467_run0_eq

def box12112_5_gram467 : Tree 12 := .close 15 0x86536582536286526352653232b653866385826565838673653276216130
private theorem box12112_5_gram467_checked : box12112_5_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram467_run (by decide +kernel)

def box12112_5_gram463 : Tree 12 := .split 34 0x3210823121303210b387b873b062603221303210b3877283b8736582b3628132823121303210b29686739271762121306120321072838132613221303210823172302130 3 6 (156536074337516) box12112_5_gram464 box12112_5_gram467
private theorem box12112_5_gram463_checked : box12112_5_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram463_run box12112_5_gram463_left_eq box12112_5_gram463_right_eq box12112_5_gram464_checked box12112_5_gram467_checked

def box12112_5_gram453 : Tree 12 := .split 0 0x0 2 3 (77451856289956) box12112_5_gram454 box12112_5_gram463
theorem box12112_5_gram453_checked : box12112_5_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram452_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram453_run box12112_5_gram453_left_eq box12112_5_gram453_right_eq box12112_5_gram454_checked box12112_5_gram463_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
