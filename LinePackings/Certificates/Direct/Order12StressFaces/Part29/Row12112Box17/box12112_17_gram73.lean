module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_17_gram73_run : box12112_17_gram72_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram72_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram72_left

private def box12112_17_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram72_left 0 0 2 3 (47652106818755) false).map Grid.toRows)
private def box12112_17_gram73_left : Option (Grid 12) := box12112_17_gram73_leftRows.map Grid.ofRows
private theorem box12112_17_gram73_left_eq : splitChild? row12112Orientation.signs box12112_17_gram72_left 0 0 2 3 (47652106818755) false = box12112_17_gram73_left := by decide +kernel

private def box12112_17_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram72_left 0 0 2 3 (47652106818755) true).map Grid.toRows)
private def box12112_17_gram73_right : Option (Grid 12) := box12112_17_gram73_rightRows.map Grid.ofRows
private theorem box12112_17_gram73_right_eq : splitChild? row12112Orientation.signs box12112_17_gram72_left 0 0 2 3 (47652106818755) true = box12112_17_gram73_right := by decide +kernel

private def box12112_17_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram73_left.bind (run row12112Orientation.signs 3 0x728360322130))).map Grid.toRows)
private def box12112_17_gram74_run0 : Option (Grid 12) := box12112_17_gram74_run0Rows.map Grid.ofRows
private theorem box12112_17_gram74_run0_eq : (box12112_17_gram73_left.bind (run row12112Orientation.signs 3 0x728360322130)) = box12112_17_gram74_run0 := by decide +kernel

private theorem box12112_17_gram74_run : box12112_17_gram73_left.bind (run row12112Orientation.signs 3 0x728360322130) = box12112_17_gram74_run0 :=
  box12112_17_gram74_run0_eq

private def box12112_17_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram74_run0 0 0 3 6 (-55197468148198) false).map Grid.toRows)
private def box12112_17_gram74_left : Option (Grid 12) := box12112_17_gram74_leftRows.map Grid.ofRows
private theorem box12112_17_gram74_left_eq : splitChild? row12112Orientation.signs box12112_17_gram74_run0 0 0 3 6 (-55197468148198) false = box12112_17_gram74_left := by decide +kernel

private def box12112_17_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram74_run0 0 0 3 6 (-55197468148198) true).map Grid.toRows)
private def box12112_17_gram74_right : Option (Grid 12) := box12112_17_gram74_rightRows.map Grid.ofRows
private theorem box12112_17_gram74_right_eq : splitChild? row12112Orientation.signs box12112_17_gram74_run0 0 0 3 6 (-55197468148198) true = box12112_17_gram74_right := by decide +kernel

private def box12112_17_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram74_left.bind (run row12112Orientation.signs 32 0x3120219732967196927693656593768395828632713261329271213032969276936576837263958261726532713261329271639872982197927676838673827372636398729892767683867391726398936271327298927692857683867372638632))).map Grid.toRows)
private def box12112_17_gram75_run0 : Option (Grid 12) := box12112_17_gram75_run0Rows.map Grid.ofRows
private theorem box12112_17_gram75_run0_eq : (box12112_17_gram74_left.bind (run row12112Orientation.signs 32 0x3120219732967196927693656593768395828632713261329271213032969276936576837263958261726532713261329271639872982197927676838673827372636398729892767683867391726398936271327298927692857683867372638632)) = box12112_17_gram75_run0 := by decide +kernel

private def box12112_17_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram75_run0.bind (run row12112Orientation.signs 17 0x31202197329671969276936565937683958286327132613292712130329692769365))).map Grid.toRows)
private def box12112_17_gram75_run32 : Option (Grid 12) := box12112_17_gram75_run32Rows.map Grid.ofRows
private theorem box12112_17_gram75_run32_eq : (box12112_17_gram75_run0.bind (run row12112Orientation.signs 17 0x31202197329671969276936565937683958286327132613292712130329692769365)) = box12112_17_gram75_run32 := by decide +kernel

private theorem box12112_17_gram75_run : box12112_17_gram74_left.bind (run row12112Orientation.signs 49 0x3120219732967196927693656593768395828632713261329271213032969276936576837263958261726532713261329271639872982197927676838673827372636398729892767683867391726398936271327298927692857683867372638632) = box12112_17_gram75_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x3120219732967196927693656593768395828632713261329271213032969276936576837263958261726532713261329271639872982197927676838673827372636398729892767683867391726398936271327298927692857683867372638632 box12112_17_gram75_run0_eq (box12112_17_gram75_run32_eq)

def box12112_17_gram75 : Tree 12 := .close 49 0x3120219732967196927693656593768395828632713261329271213032969276936576837263958261726532713261329271639872982197927676838673827372636398729892767683867391726398936271327298927692857683867372638632
private theorem box12112_17_gram75_checked : box12112_17_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram74_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram75_run (by decide +kernel)

private def box12112_17_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram74_right.bind (run row12112Orientation.signs 3 0x867372636130))).map Grid.toRows)
private def box12112_17_gram76_run0 : Option (Grid 12) := box12112_17_gram76_run0Rows.map Grid.ofRows
private theorem box12112_17_gram76_run0_eq : (box12112_17_gram74_right.bind (run row12112Orientation.signs 3 0x867372636130)) = box12112_17_gram76_run0 := by decide +kernel

private theorem box12112_17_gram76_run : box12112_17_gram74_right.bind (run row12112Orientation.signs 3 0x867372636130) = box12112_17_gram76_run0 :=
  box12112_17_gram76_run0_eq

private def box12112_17_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram76_run0 0 0 2 8 (-181548243089913) false).map Grid.toRows)
private def box12112_17_gram76_left : Option (Grid 12) := box12112_17_gram76_leftRows.map Grid.ofRows
private theorem box12112_17_gram76_left_eq : splitChild? row12112Orientation.signs box12112_17_gram76_run0 0 0 2 8 (-181548243089913) false = box12112_17_gram76_left := by decide +kernel

private def box12112_17_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram76_run0 0 0 2 8 (-181548243089913) true).map Grid.toRows)
private def box12112_17_gram76_right : Option (Grid 12) := box12112_17_gram76_rightRows.map Grid.ofRows
private theorem box12112_17_gram76_right_eq : splitChild? row12112Orientation.signs box12112_17_gram76_run0 0 0 2 8 (-181548243089913) true = box12112_17_gram76_right := by decide +kernel

private def box12112_17_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram76_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram77_run0 : Option (Grid 12) := box12112_17_gram77_run0Rows.map Grid.ofRows
private theorem box12112_17_gram77_run0_eq : (box12112_17_gram76_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram77_run0 := by decide +kernel

private theorem box12112_17_gram77_run : box12112_17_gram76_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram77_run0 :=
  box12112_17_gram77_run0_eq

def box12112_17_gram77 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram77_checked : box12112_17_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram76_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram77_run (by decide +kernel)

private theorem box12112_17_gram78_run : box12112_17_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram76_right

private def box12112_17_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram76_right 0 0 2 3 (35213042503222) false).map Grid.toRows)
private def box12112_17_gram78_left : Option (Grid 12) := box12112_17_gram78_leftRows.map Grid.ofRows
private theorem box12112_17_gram78_left_eq : splitChild? row12112Orientation.signs box12112_17_gram76_right 0 0 2 3 (35213042503222) false = box12112_17_gram78_left := by decide +kernel

private def box12112_17_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram76_right 0 0 2 3 (35213042503222) true).map Grid.toRows)
private def box12112_17_gram78_right : Option (Grid 12) := box12112_17_gram78_rightRows.map Grid.ofRows
private theorem box12112_17_gram78_right_eq : splitChild? row12112Orientation.signs box12112_17_gram76_right 0 0 2 3 (35213042503222) true = box12112_17_gram78_right := by decide +kernel

private def box12112_17_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram78_left.bind (run row12112Orientation.signs 6 0x713291729286728386322130))).map Grid.toRows)
private def box12112_17_gram79_run0 : Option (Grid 12) := box12112_17_gram79_run0Rows.map Grid.ofRows
private theorem box12112_17_gram79_run0_eq : (box12112_17_gram78_left.bind (run row12112Orientation.signs 6 0x713291729286728386322130)) = box12112_17_gram79_run0 := by decide +kernel

private theorem box12112_17_gram79_run : box12112_17_gram78_left.bind (run row12112Orientation.signs 6 0x713291729286728386322130) = box12112_17_gram79_run0 :=
  box12112_17_gram79_run0_eq

private def box12112_17_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram79_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram79_left : Option (Grid 12) := box12112_17_gram79_leftRows.map Grid.ofRows
private theorem box12112_17_gram79_left_eq : splitChild? row12112Orientation.signs box12112_17_gram79_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram79_left := by decide +kernel

private def box12112_17_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram79_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram79_right : Option (Grid 12) := box12112_17_gram79_rightRows.map Grid.ofRows
private theorem box12112_17_gram79_right_eq : splitChild? row12112Orientation.signs box12112_17_gram79_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram79_right := by decide +kernel

private def box12112_17_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram79_left.bind (run row12112Orientation.signs 25 0x3120329692868693867321637691927193616197978391639176936571639582927161979276917676837263863265326132))).map Grid.toRows)
private def box12112_17_gram80_run0 : Option (Grid 12) := box12112_17_gram80_run0Rows.map Grid.ofRows
private theorem box12112_17_gram80_run0_eq : (box12112_17_gram79_left.bind (run row12112Orientation.signs 25 0x3120329692868693867321637691927193616197978391639176936571639582927161979276917676837263863265326132)) = box12112_17_gram80_run0 := by decide +kernel

private theorem box12112_17_gram80_run : box12112_17_gram79_left.bind (run row12112Orientation.signs 25 0x3120329692868693867321637691927193616197978391639176936571639582927161979276917676837263863265326132) = box12112_17_gram80_run0 :=
  box12112_17_gram80_run0_eq

def box12112_17_gram80 : Tree 12 := .close 25 0x3120329692868693867321637691927193616197978391639176936571639582927161979276917676837263863265326132
private theorem box12112_17_gram80_checked : box12112_17_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram80_run (by decide +kernel)

private def box12112_17_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram79_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_17_gram81_run0 : Option (Grid 12) := box12112_17_gram81_run0Rows.map Grid.ofRows
private theorem box12112_17_gram81_run0_eq : (box12112_17_gram79_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_17_gram81_run0 := by decide +kernel

private theorem box12112_17_gram81_run : box12112_17_gram79_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_17_gram81_run0 :=
  box12112_17_gram81_run0_eq

private def box12112_17_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram81_run0 0 0 2 8 (-171288171181259) false).map Grid.toRows)
private def box12112_17_gram81_left : Option (Grid 12) := box12112_17_gram81_leftRows.map Grid.ofRows
private theorem box12112_17_gram81_left_eq : splitChild? row12112Orientation.signs box12112_17_gram81_run0 0 0 2 8 (-171288171181259) false = box12112_17_gram81_left := by decide +kernel

private def box12112_17_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram81_run0 0 0 2 8 (-171288171181259) true).map Grid.toRows)
private def box12112_17_gram81_right : Option (Grid 12) := box12112_17_gram81_rightRows.map Grid.ofRows
private theorem box12112_17_gram81_right_eq : splitChild? row12112Orientation.signs box12112_17_gram81_run0 0 0 2 8 (-171288171181259) true = box12112_17_gram81_right := by decide +kernel

private def box12112_17_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram81_left.bind (run row12112Orientation.signs 21 0x319691767695936595637563958293626532613292719761326163216197719692769176768353828632))).map Grid.toRows)
private def box12112_17_gram82_run0 : Option (Grid 12) := box12112_17_gram82_run0Rows.map Grid.ofRows
private theorem box12112_17_gram82_run0_eq : (box12112_17_gram81_left.bind (run row12112Orientation.signs 21 0x319691767695936595637563958293626532613292719761326163216197719692769176768353828632)) = box12112_17_gram82_run0 := by decide +kernel

private theorem box12112_17_gram82_run : box12112_17_gram81_left.bind (run row12112Orientation.signs 21 0x319691767695936595637563958293626532613292719761326163216197719692769176768353828632) = box12112_17_gram82_run0 :=
  box12112_17_gram82_run0_eq

def box12112_17_gram82 : Tree 12 := .close 21 0x319691767695936595637563958293626532613292719761326163216197719692769176768353828632
private theorem box12112_17_gram82_checked : box12112_17_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram82_run (by decide +kernel)

private def box12112_17_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram81_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_17_gram83_run0 : Option (Grid 12) := box12112_17_gram83_run0Rows.map Grid.ofRows
private theorem box12112_17_gram83_run0_eq : (box12112_17_gram81_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_17_gram83_run0 := by decide +kernel

private theorem box12112_17_gram83_run : box12112_17_gram81_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_17_gram83_run0 :=
  box12112_17_gram83_run0_eq

private def box12112_17_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram83_run0 0 0 2 3 (28993510345456) false).map Grid.toRows)
private def box12112_17_gram83_left : Option (Grid 12) := box12112_17_gram83_leftRows.map Grid.ofRows
private theorem box12112_17_gram83_left_eq : splitChild? row12112Orientation.signs box12112_17_gram83_run0 0 0 2 3 (28993510345456) false = box12112_17_gram83_left := by decide +kernel

private def box12112_17_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram83_run0 0 0 2 3 (28993510345456) true).map Grid.toRows)
private def box12112_17_gram83_right : Option (Grid 12) := box12112_17_gram83_rightRows.map Grid.ofRows
private theorem box12112_17_gram83_right_eq : splitChild? row12112Orientation.signs box12112_17_gram83_run0 0 0 2 3 (28993510345456) true = box12112_17_gram83_right := by decide +kernel

private def box12112_17_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram83_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a1727532713270328491439192716197917672859365a19481632163958290627632713261979286b37691767683728353828652753265328132713261325132603292712130))).map Grid.toRows)
private def box12112_17_gram84_run0 : Option (Grid 12) := box12112_17_gram84_run0Rows.map Grid.ofRows
private theorem box12112_17_gram84_run0_eq : (box12112_17_gram83_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a1727532713270328491439192716197917672859365a19481632163958290627632713261979286b37691767683728353828652753265328132713261325132603292712130)) = box12112_17_gram84_run0 := by decide +kernel

private def box12112_17_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram84_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a17275327132))).map Grid.toRows)
private def box12112_17_gram84_run32 : Option (Grid 12) := box12112_17_gram84_run32Rows.map Grid.ofRows
private theorem box12112_17_gram84_run32_eq : (box12112_17_gram84_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a17275327132)) = box12112_17_gram84_run32 := by decide +kernel

private def box12112_17_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram84_run32.bind (run row12112Orientation.signs 12 0xa253a243a372a742a34274324231a7214321439893657483))).map Grid.toRows)
private def box12112_17_gram84_run64 : Option (Grid 12) := box12112_17_gram84_run64Rows.map Grid.ofRows
private theorem box12112_17_gram84_run64_eq : (box12112_17_gram84_run32.bind (run row12112Orientation.signs 12 0xa253a243a372a742a34274324231a7214321439893657483)) = box12112_17_gram84_run64 := by decide +kernel

private theorem box12112_17_gram84_run : box12112_17_gram83_left.bind (run row12112Orientation.signs 76 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a1727532713270328491439192716197917672859365a19481632163958290627632713261979286b37691767683728353828652753265328132713261325132603292712130) = box12112_17_gram84_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a1727532713270328491439192716197917672859365a19481632163958290627632713261979286b37691767683728353828652753265328132713261325132603292712130 box12112_17_gram84_run0_eq (run_from_eq row12112Orientation.signs 32 12 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a17275327132 box12112_17_gram84_run32_eq (box12112_17_gram84_run64_eq))

def box12112_17_gram84 : Tree 12 := .close 76 0xa253a243a372a742a34274324231a721432143989365748342632163a25395826481a3414321849042636453849140819271907143614251403142104398a3b7619781969176728593659783516321639582a1727532713270328491439192716197917672859365a19481632163958290627632713261979286b37691767683728353828652753265328132713261325132603292712130
private theorem box12112_17_gram84_checked : box12112_17_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram84_run (by decide +kernel)

private def box12112_17_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram83_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130))).map Grid.toRows)
private def box12112_17_gram85_run0 : Option (Grid 12) := box12112_17_gram85_run0Rows.map Grid.ofRows
private theorem box12112_17_gram85_run0_eq : (box12112_17_gram83_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130)) = box12112_17_gram85_run0 := by decide +kernel

private theorem box12112_17_gram85_run : box12112_17_gram83_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130) = box12112_17_gram85_run0 :=
  box12112_17_gram85_run0_eq

def box12112_17_gram85 : Tree 12 := .close 6 0x719676839172863261322130
private theorem box12112_17_gram85_checked : box12112_17_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram85_run (by decide +kernel)

def box12112_17_gram83 : Tree 12 := .split 1 0xa285 2 3 (28993510345456) box12112_17_gram84 box12112_17_gram85
private theorem box12112_17_gram83_checked : box12112_17_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram83_run box12112_17_gram83_left_eq box12112_17_gram83_right_eq box12112_17_gram84_checked box12112_17_gram85_checked

def box12112_17_gram81 : Tree 12 := .split 1 0x6132 2 8 (-171288171181259) box12112_17_gram82 box12112_17_gram83
private theorem box12112_17_gram81_checked : box12112_17_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram81_run box12112_17_gram81_left_eq box12112_17_gram81_right_eq box12112_17_gram82_checked box12112_17_gram83_checked

def box12112_17_gram79 : Tree 12 := .split 6 0x713291729286728386322130 3 6 (-43274273855057) box12112_17_gram80 box12112_17_gram81
private theorem box12112_17_gram79_checked : box12112_17_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram79_run box12112_17_gram79_left_eq box12112_17_gram79_right_eq box12112_17_gram80_checked box12112_17_gram81_checked

private def box12112_17_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram78_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130))).map Grid.toRows)
private def box12112_17_gram86_run0 : Option (Grid 12) := box12112_17_gram86_run0Rows.map Grid.ofRows
private theorem box12112_17_gram86_run0_eq : (box12112_17_gram78_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130)) = box12112_17_gram86_run0 := by decide +kernel

private theorem box12112_17_gram86_run : box12112_17_gram78_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130) = box12112_17_gram86_run0 :=
  box12112_17_gram86_run0_eq

def box12112_17_gram86 : Tree 12 := .close 9 0x719676839183936286328132613292712130
private theorem box12112_17_gram86_checked : box12112_17_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram78_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram86_run (by decide +kernel)

def box12112_17_gram78 : Tree 12 := .split 0 0x0 2 3 (35213042503222) box12112_17_gram79 box12112_17_gram86
private theorem box12112_17_gram78_checked : box12112_17_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram78_run box12112_17_gram78_left_eq box12112_17_gram78_right_eq box12112_17_gram79_checked box12112_17_gram86_checked

def box12112_17_gram76 : Tree 12 := .split 3 0x867372636130 2 8 (-181548243089913) box12112_17_gram77 box12112_17_gram78
private theorem box12112_17_gram76_checked : box12112_17_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram74_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram76_run box12112_17_gram76_left_eq box12112_17_gram76_right_eq box12112_17_gram77_checked box12112_17_gram78_checked

def box12112_17_gram74 : Tree 12 := .split 3 0x728360322130 3 6 (-55197468148198) box12112_17_gram75 box12112_17_gram76
private theorem box12112_17_gram74_checked : box12112_17_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram74_run box12112_17_gram74_left_eq box12112_17_gram74_right_eq box12112_17_gram75_checked box12112_17_gram76_checked

private def box12112_17_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram73_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram87_run0 : Option (Grid 12) := box12112_17_gram87_run0Rows.map Grid.ofRows
private theorem box12112_17_gram87_run0_eq : (box12112_17_gram73_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram87_run0 := by decide +kernel

private theorem box12112_17_gram87_run : box12112_17_gram73_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram87_run0 :=
  box12112_17_gram87_run0_eq

def box12112_17_gram87 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram87_checked : box12112_17_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram73_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram87_run (by decide +kernel)

def box12112_17_gram73 : Tree 12 := .split 0 0x0 2 3 (47652106818755) box12112_17_gram74 box12112_17_gram87
theorem box12112_17_gram73_checked : box12112_17_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram72_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram73_run box12112_17_gram73_left_eq box12112_17_gram73_right_eq box12112_17_gram74_checked box12112_17_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
