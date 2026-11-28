module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram72_left.bind (run row12112Orientation.signs 4 0x6032213032857283))).map Grid.toRows)
private def box12112_19_gram73_run0 : Option (Grid 12) := box12112_19_gram73_run0Rows.map Grid.ofRows
private theorem box12112_19_gram73_run0_eq : (box12112_19_gram72_left.bind (run row12112Orientation.signs 4 0x6032213032857283)) = box12112_19_gram73_run0 := by decide +kernel

private theorem box12112_19_gram73_run : box12112_19_gram72_left.bind (run row12112Orientation.signs 4 0x6032213032857283) = box12112_19_gram73_run0 :=
  box12112_19_gram73_run0_eq

private def box12112_19_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram73_run0 0 0 3 6 (-54195792629854) false).map Grid.toRows)
private def box12112_19_gram73_left : Option (Grid 12) := box12112_19_gram73_leftRows.map Grid.ofRows
private theorem box12112_19_gram73_left_eq : splitChild? row12112Orientation.signs box12112_19_gram73_run0 0 0 3 6 (-54195792629854) false = box12112_19_gram73_left := by decide +kernel

private def box12112_19_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram73_run0 0 0 3 6 (-54195792629854) true).map Grid.toRows)
private def box12112_19_gram73_right : Option (Grid 12) := box12112_19_gram73_rightRows.map Grid.ofRows
private theorem box12112_19_gram73_right_eq : splitChild? row12112Orientation.signs box12112_19_gram73_run0 0 0 3 6 (-54195792629854) true = box12112_19_gram73_right := by decide +kernel

private def box12112_19_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram73_left.bind (run row12112Orientation.signs 32 0x3296926393629271213032102163619776839172617263987298219792767683867372639172639872988673639893659582927692857683867382736173726386326532))).map Grid.toRows)
private def box12112_19_gram74_run0 : Option (Grid 12) := box12112_19_gram74_run0Rows.map Grid.ofRows
private theorem box12112_19_gram74_run0_eq : (box12112_19_gram73_left.bind (run row12112Orientation.signs 32 0x3296926393629271213032102163619776839172617263987298219792767683867372639172639872988673639893659582927692857683867382736173726386326532)) = box12112_19_gram74_run0 := by decide +kernel

private def box12112_19_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram74_run0.bind (run row12112Orientation.signs 2 0x32969263))).map Grid.toRows)
private def box12112_19_gram74_run32 : Option (Grid 12) := box12112_19_gram74_run32Rows.map Grid.ofRows
private theorem box12112_19_gram74_run32_eq : (box12112_19_gram74_run0.bind (run row12112Orientation.signs 2 0x32969263)) = box12112_19_gram74_run32 := by decide +kernel

private theorem box12112_19_gram74_run : box12112_19_gram73_left.bind (run row12112Orientation.signs 34 0x3296926393629271213032102163619776839172617263987298219792767683867372639172639872988673639893659582927692857683867382736173726386326532) = box12112_19_gram74_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x3296926393629271213032102163619776839172617263987298219792767683867372639172639872988673639893659582927692857683867382736173726386326532 box12112_19_gram74_run0_eq (box12112_19_gram74_run32_eq)

def box12112_19_gram74 : Tree 12 := .close 34 0x3296926393629271213032102163619776839172617263987298219792767683867372639172639872988673639893659582927692857683867382736173726386326532
private theorem box12112_19_gram74_checked : box12112_19_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram74_run (by decide +kernel)

private def box12112_19_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram73_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_19_gram75_run0 : Option (Grid 12) := box12112_19_gram75_run0Rows.map Grid.ofRows
private theorem box12112_19_gram75_run0_eq : (box12112_19_gram73_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_19_gram75_run0 := by decide +kernel

private theorem box12112_19_gram75_run : box12112_19_gram73_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_19_gram75_run0 :=
  box12112_19_gram75_run0_eq

private def box12112_19_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram75_run0 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram75_left : Option (Grid 12) := box12112_19_gram75_leftRows.map Grid.ofRows
private theorem box12112_19_gram75_left_eq : splitChild? row12112Orientation.signs box12112_19_gram75_run0 0 0 2 3 (47601019977216) false = box12112_19_gram75_left := by decide +kernel

private def box12112_19_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram75_run0 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram75_right : Option (Grid 12) := box12112_19_gram75_rightRows.map Grid.ofRows
private theorem box12112_19_gram75_right_eq : splitChild? row12112Orientation.signs box12112_19_gram75_run0 0 0 2 3 (47601019977216) true = box12112_19_gram75_right := by decide +kernel

private def box12112_19_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram75_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_19_gram76_run0 : Option (Grid 12) := box12112_19_gram76_run0Rows.map Grid.ofRows
private theorem box12112_19_gram76_run0_eq : (box12112_19_gram75_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_19_gram76_run0 := by decide +kernel

private theorem box12112_19_gram76_run : box12112_19_gram75_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_19_gram76_run0 :=
  box12112_19_gram76_run0_eq

private def box12112_19_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram76_run0 0 0 2 8 (-180786925219229) false).map Grid.toRows)
private def box12112_19_gram76_left : Option (Grid 12) := box12112_19_gram76_leftRows.map Grid.ofRows
private theorem box12112_19_gram76_left_eq : splitChild? row12112Orientation.signs box12112_19_gram76_run0 0 0 2 8 (-180786925219229) false = box12112_19_gram76_left := by decide +kernel

private def box12112_19_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram76_run0 0 0 2 8 (-180786925219229) true).map Grid.toRows)
private def box12112_19_gram76_right : Option (Grid 12) := box12112_19_gram76_rightRows.map Grid.ofRows
private theorem box12112_19_gram76_right_eq : splitChild? row12112Orientation.signs box12112_19_gram76_run0 0 0 2 8 (-180786925219229) true = box12112_19_gram76_right := by decide +kernel

private def box12112_19_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram76_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram77_run0 : Option (Grid 12) := box12112_19_gram77_run0Rows.map Grid.ofRows
private theorem box12112_19_gram77_run0_eq : (box12112_19_gram76_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram77_run0 := by decide +kernel

private theorem box12112_19_gram77_run : box12112_19_gram76_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram77_run0 :=
  box12112_19_gram77_run0_eq

def box12112_19_gram77 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram77_checked : box12112_19_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram76_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram77_run (by decide +kernel)

private theorem box12112_19_gram78_run : box12112_19_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram76_right

private def box12112_19_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram76_right 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram78_left : Option (Grid 12) := box12112_19_gram78_leftRows.map Grid.ofRows
private theorem box12112_19_gram78_left_eq : splitChild? row12112Orientation.signs box12112_19_gram76_right 0 0 3 6 (-42301336500868) false = box12112_19_gram78_left := by decide +kernel

private def box12112_19_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram76_right 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram78_right : Option (Grid 12) := box12112_19_gram78_rightRows.map Grid.ofRows
private theorem box12112_19_gram78_right_eq : splitChild? row12112Orientation.signs box12112_19_gram76_right 0 0 3 6 (-42301336500868) true = box12112_19_gram78_right := by decide +kernel

private def box12112_19_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram78_left.bind (run row12112Orientation.signs 6 0x917292767683867372638632))).map Grid.toRows)
private def box12112_19_gram79_run0 : Option (Grid 12) := box12112_19_gram79_run0Rows.map Grid.ofRows
private theorem box12112_19_gram79_run0_eq : (box12112_19_gram78_left.bind (run row12112Orientation.signs 6 0x917292767683867372638632)) = box12112_19_gram79_run0 := by decide +kernel

private theorem box12112_19_gram79_run : box12112_19_gram78_left.bind (run row12112Orientation.signs 6 0x917292767683867372638632) = box12112_19_gram79_run0 :=
  box12112_19_gram79_run0_eq

private def box12112_19_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram79_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram79_left : Option (Grid 12) := box12112_19_gram79_leftRows.map Grid.ofRows
private theorem box12112_19_gram79_left_eq : splitChild? row12112Orientation.signs box12112_19_gram79_run0 0 0 2 3 (35731170198992) false = box12112_19_gram79_left := by decide +kernel

private def box12112_19_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram79_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram79_right : Option (Grid 12) := box12112_19_gram79_rightRows.map Grid.ofRows
private theorem box12112_19_gram79_right_eq : splitChild? row12112Orientation.signs box12112_19_gram79_run0 0 0 2 3 (35731170198992) true = box12112_19_gram79_right := by decide +kernel

private def box12112_19_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram79_left.bind (run row12112Orientation.signs 24 0x312032969276726321637691927193619783916371639361916391766197917693657283958265327132613292712130))).map Grid.toRows)
private def box12112_19_gram80_run0 : Option (Grid 12) := box12112_19_gram80_run0Rows.map Grid.ofRows
private theorem box12112_19_gram80_run0_eq : (box12112_19_gram79_left.bind (run row12112Orientation.signs 24 0x312032969276726321637691927193619783916371639361916391766197917693657283958265327132613292712130)) = box12112_19_gram80_run0 := by decide +kernel

private theorem box12112_19_gram80_run : box12112_19_gram79_left.bind (run row12112Orientation.signs 24 0x312032969276726321637691927193619783916371639361916391766197917693657283958265327132613292712130) = box12112_19_gram80_run0 :=
  box12112_19_gram80_run0_eq

def box12112_19_gram80 : Tree 12 := .close 24 0x312032969276726321637691927193619783916371639361916391766197917693657283958265327132613292712130
private theorem box12112_19_gram80_checked : box12112_19_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram80_run (by decide +kernel)

private def box12112_19_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram79_right.bind (run row12112Orientation.signs 4 0x9862863292712130))).map Grid.toRows)
private def box12112_19_gram81_run0 : Option (Grid 12) := box12112_19_gram81_run0Rows.map Grid.ofRows
private theorem box12112_19_gram81_run0_eq : (box12112_19_gram79_right.bind (run row12112Orientation.signs 4 0x9862863292712130)) = box12112_19_gram81_run0 := by decide +kernel

private theorem box12112_19_gram81_run : box12112_19_gram79_right.bind (run row12112Orientation.signs 4 0x9862863292712130) = box12112_19_gram81_run0 :=
  box12112_19_gram81_run0_eq

def box12112_19_gram81 : Tree 12 := .close 4 0x9862863292712130
private theorem box12112_19_gram81_checked : box12112_19_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram81_run (by decide +kernel)

def box12112_19_gram79 : Tree 12 := .split 6 0x917292767683867372638632 2 3 (35731170198992) box12112_19_gram80 box12112_19_gram81
private theorem box12112_19_gram79_checked : box12112_19_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram79_run box12112_19_gram79_left_eq box12112_19_gram79_right_eq box12112_19_gram80_checked box12112_19_gram81_checked

private def box12112_19_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram78_right.bind (run row12112Orientation.signs 6 0x728575639286768386736532))).map Grid.toRows)
private def box12112_19_gram82_run0 : Option (Grid 12) := box12112_19_gram82_run0Rows.map Grid.ofRows
private theorem box12112_19_gram82_run0_eq : (box12112_19_gram78_right.bind (run row12112Orientation.signs 6 0x728575639286768386736532)) = box12112_19_gram82_run0 := by decide +kernel

private theorem box12112_19_gram82_run : box12112_19_gram78_right.bind (run row12112Orientation.signs 6 0x728575639286768386736532) = box12112_19_gram82_run0 :=
  box12112_19_gram82_run0_eq

private def box12112_19_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram82_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram82_left : Option (Grid 12) := box12112_19_gram82_leftRows.map Grid.ofRows
private theorem box12112_19_gram82_left_eq : splitChild? row12112Orientation.signs box12112_19_gram82_run0 0 0 2 3 (35731170198992) false = box12112_19_gram82_left := by decide +kernel

private def box12112_19_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram82_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram82_right : Option (Grid 12) := box12112_19_gram82_rightRows.map Grid.ofRows
private theorem box12112_19_gram82_right_eq : splitChild? row12112Orientation.signs box12112_19_gram82_run0 0 0 2 3 (35731170198992) true = box12112_19_gram82_right := by decide +kernel

private def box12112_19_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram82_left.bind (run row12112Orientation.signs 8 0xa1949176728391727132613260322130))).map Grid.toRows)
private def box12112_19_gram83_run0 : Option (Grid 12) := box12112_19_gram83_run0Rows.map Grid.ofRows
private theorem box12112_19_gram83_run0_eq : (box12112_19_gram82_left.bind (run row12112Orientation.signs 8 0xa1949176728391727132613260322130)) = box12112_19_gram83_run0 := by decide +kernel

private theorem box12112_19_gram83_run : box12112_19_gram82_left.bind (run row12112Orientation.signs 8 0xa1949176728391727132613260322130) = box12112_19_gram83_run0 :=
  box12112_19_gram83_run0_eq

private def box12112_19_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram83_run0 0 0 2 8 (-171181968490151) false).map Grid.toRows)
private def box12112_19_gram83_left : Option (Grid 12) := box12112_19_gram83_leftRows.map Grid.ofRows
private theorem box12112_19_gram83_left_eq : splitChild? row12112Orientation.signs box12112_19_gram83_run0 0 0 2 8 (-171181968490151) false = box12112_19_gram83_left := by decide +kernel

private def box12112_19_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram83_run0 0 0 2 8 (-171181968490151) true).map Grid.toRows)
private def box12112_19_gram83_right : Option (Grid 12) := box12112_19_gram83_rightRows.map Grid.ofRows
private theorem box12112_19_gram83_right_eq : splitChild? row12112Orientation.signs box12112_19_gram83_run0 0 0 2 8 (-171181968490151) true = box12112_19_gram83_right := by decide +kernel

private def box12112_19_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram83_left.bind (run row12112Orientation.signs 11 0x20616031619721977196927672857683758353828632))).map Grid.toRows)
private def box12112_19_gram84_run0 : Option (Grid 12) := box12112_19_gram84_run0Rows.map Grid.ofRows
private theorem box12112_19_gram84_run0_eq : (box12112_19_gram83_left.bind (run row12112Orientation.signs 11 0x20616031619721977196927672857683758353828632)) = box12112_19_gram84_run0 := by decide +kernel

private theorem box12112_19_gram84_run : box12112_19_gram83_left.bind (run row12112Orientation.signs 11 0x20616031619721977196927672857683758353828632) = box12112_19_gram84_run0 :=
  box12112_19_gram84_run0_eq

def box12112_19_gram84 : Tree 12 := .close 11 0x20616031619721977196927672857683758353828632
private theorem box12112_19_gram84_checked : box12112_19_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram84_run (by decide +kernel)

private def box12112_19_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram83_right.bind (run row12112Orientation.signs 32 0x6197819691769783619793659783958281327132927191767285936597832163958275327132927161979176936597838163216395827132703292716197917672859365958275326532713292719286a285728553828032))).map Grid.toRows)
private def box12112_19_gram85_run0 : Option (Grid 12) := box12112_19_gram85_run0Rows.map Grid.ofRows
private theorem box12112_19_gram85_run0_eq : (box12112_19_gram83_right.bind (run row12112Orientation.signs 32 0x6197819691769783619793659783958281327132927191767285936597832163958275327132927161979176936597838163216395827132703292716197917672859365958275326532713292719286a285728553828032)) = box12112_19_gram85_run0 := by decide +kernel

private def box12112_19_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram85_run0.bind (run row12112Orientation.signs 12 0x619781969176978361979365978395828132713292719176))).map Grid.toRows)
private def box12112_19_gram85_run32 : Option (Grid 12) := box12112_19_gram85_run32Rows.map Grid.ofRows
private theorem box12112_19_gram85_run32_eq : (box12112_19_gram85_run0.bind (run row12112Orientation.signs 12 0x619781969176978361979365978395828132713292719176)) = box12112_19_gram85_run32 := by decide +kernel

private theorem box12112_19_gram85_run : box12112_19_gram83_right.bind (run row12112Orientation.signs 44 0x6197819691769783619793659783958281327132927191767285936597832163958275327132927161979176936597838163216395827132703292716197917672859365958275326532713292719286a285728553828032) = box12112_19_gram85_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x6197819691769783619793659783958281327132927191767285936597832163958275327132927161979176936597838163216395827132703292716197917672859365958275326532713292719286a285728553828032 box12112_19_gram85_run0_eq (box12112_19_gram85_run32_eq)

private def box12112_19_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram85_run32 0 0 3 6 (-36354108436375) false).map Grid.toRows)
private def box12112_19_gram85_left : Option (Grid 12) := box12112_19_gram85_leftRows.map Grid.ofRows
private theorem box12112_19_gram85_left_eq : splitChild? row12112Orientation.signs box12112_19_gram85_run32 0 0 3 6 (-36354108436375) false = box12112_19_gram85_left := by decide +kernel

private def box12112_19_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram85_run32 0 0 3 6 (-36354108436375) true).map Grid.toRows)
private def box12112_19_gram85_right : Option (Grid 12) := box12112_19_gram85_rightRows.map Grid.ofRows
private theorem box12112_19_gram85_right_eq : splitChild? row12112Orientation.signs box12112_19_gram85_run32 0 0 3 6 (-36354108436375) true = box12112_19_gram85_right := by decide +kernel

private def box12112_19_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram85_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a3416431849064804398a3b7b263716390628491408192719071436160314031a72142104398619781969286b3769176936590657683867386326532613284914391))).map Grid.toRows)
private def box12112_19_gram86_run0 : Option (Grid 12) := box12112_19_gram86_run0Rows.map Grid.ofRows
private theorem box12112_19_gram86_run0_eq : (box12112_19_gram85_left.bind (run row12112Orientation.signs 32 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a3416431849064804398a3b7b263716390628491408192719071436160314031a72142104398619781969286b3769176936590657683867386326532613284914391)) = box12112_19_gram86_run0 := by decide +kernel

private def box12112_19_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram86_run0.bind (run row12112Orientation.signs 19 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a341))).map Grid.toRows)
private def box12112_19_gram86_run32 : Option (Grid 12) := box12112_19_gram86_run32Rows.map Grid.ofRows
private theorem box12112_19_gram86_run32_eq : (box12112_19_gram86_run0.bind (run row12112Orientation.signs 19 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a341)) = box12112_19_gram86_run32 := by decide +kernel

private theorem box12112_19_gram86_run : box12112_19_gram85_left.bind (run row12112Orientation.signs 51 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a3416431849064804398a3b7b263716390628491408192719071436160314031a72142104398619781969286b3769176936590657683867386326532613284914391) = box12112_19_gram86_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a3416431849064804398a3b7b263716390628491408192719071436160314031a72142104398619781969286b3769176936590657683867386326532613284914391 box12112_19_gram86_run0_eq (box12112_19_gram86_run32_eq)

def box12112_19_gram86 : Tree 12 := .close 51 0xa253a24343a2a372a342a253a342a34142314398a3b793654263a2539582b372a1724361a3416431849064804398a3b7b263716390628491408192719071436160314031a72142104398619781969286b3769176936590657683867386326532613284914391
private theorem box12112_19_gram86_checked : box12112_19_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram85_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram86_run (by decide +kernel)

private def box12112_19_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram85_right.bind (run row12112Orientation.signs 32 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b26342637163216364814081436184904210439861978196936597839582906284914391408192719071603140314398619781969286b376917693659065768386738163958265326132849143919271))).map Grid.toRows)
private def box12112_19_gram87_run0 : Option (Grid 12) := box12112_19_gram87_run0Rows.map Grid.ofRows
private theorem box12112_19_gram87_run0_eq : (box12112_19_gram85_right.bind (run row12112Orientation.signs 32 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b26342637163216364814081436184904210439861978196936597839582906284914391408192719071603140314398619781969286b376917693659065768386738163958265326132849143919271)) = box12112_19_gram87_run0 := by decide +kernel

private def box12112_19_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram87_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b2634263716321636481408143618490))).map Grid.toRows)
private def box12112_19_gram87_run32 : Option (Grid 12) := box12112_19_gram87_run32Rows.map Grid.ofRows
private theorem box12112_19_gram87_run32_eq : (box12112_19_gram87_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b2634263716321636481408143618490)) = box12112_19_gram87_run32 := by decide +kernel

private def box12112_19_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram87_run32.bind (run row12112Orientation.signs 8 0xa253a243a372a742a342a253a3424271))).map Grid.toRows)
private def box12112_19_gram87_run64 : Option (Grid 12) := box12112_19_gram87_run64Rows.map Grid.ofRows
private theorem box12112_19_gram87_run64_eq : (box12112_19_gram87_run32.bind (run row12112Orientation.signs 8 0xa253a243a372a742a342a253a3424271)) = box12112_19_gram87_run64 := by decide +kernel

private theorem box12112_19_gram87_run : box12112_19_gram85_right.bind (run row12112Orientation.signs 72 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b26342637163216364814081436184904210439861978196936597839582906284914391408192719071603140314398619781969286b376917693659065768386738163958265326132849143919271) = box12112_19_gram87_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b26342637163216364814081436184904210439861978196936597839582906284914391408192719071603140314398619781969286b376917693659065768386738163958265326132849143919271 box12112_19_gram87_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b2634263716321636481408143618490 box12112_19_gram87_run32_eq (box12112_19_gram87_run64_eq))

def box12112_19_gram87 : Tree 12 := .close 72 0xa253a243a372a742a342a253a3424271a341432174ba4398a3b7936542637163a2539582b372b43264329271a3414231a721432184904398a3b7619797837483b26342637163216364814081436184904210439861978196936597839582906284914391408192719071603140314398619781969286b376917693659065768386738163958265326132849143919271
private theorem box12112_19_gram87_checked : box12112_19_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram85_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram87_run (by decide +kernel)

def box12112_19_gram85 : Tree 12 := .split 44 0x6197819691769783619793659783958281327132927191767285936597832163958275327132927161979176936597838163216395827132703292716197917672859365958275326532713292719286a285728553828032 3 6 (-36354108436375) box12112_19_gram86 box12112_19_gram87
private theorem box12112_19_gram85_checked : box12112_19_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram85_run box12112_19_gram85_left_eq box12112_19_gram85_right_eq box12112_19_gram86_checked box12112_19_gram87_checked

def box12112_19_gram83 : Tree 12 := .split 8 0xa1949176728391727132613260322130 2 8 (-171181968490151) box12112_19_gram84 box12112_19_gram85
private theorem box12112_19_gram83_checked : box12112_19_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram83_run box12112_19_gram83_left_eq box12112_19_gram83_right_eq box12112_19_gram84_checked box12112_19_gram85_checked

private def box12112_19_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram82_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130))).map Grid.toRows)
private def box12112_19_gram88_run0 : Option (Grid 12) := box12112_19_gram88_run0Rows.map Grid.ofRows
private theorem box12112_19_gram88_run0_eq : (box12112_19_gram82_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130)) = box12112_19_gram88_run0 := by decide +kernel

private theorem box12112_19_gram88_run : box12112_19_gram82_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130) = box12112_19_gram88_run0 :=
  box12112_19_gram88_run0_eq

def box12112_19_gram88 : Tree 12 := .close 6 0x719676839172863261322130
private theorem box12112_19_gram88_checked : box12112_19_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram82_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram88_run (by decide +kernel)

def box12112_19_gram82 : Tree 12 := .split 6 0x728575639286768386736532 2 3 (35731170198992) box12112_19_gram83 box12112_19_gram88
private theorem box12112_19_gram82_checked : box12112_19_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram78_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram82_run box12112_19_gram82_left_eq box12112_19_gram82_right_eq box12112_19_gram83_checked box12112_19_gram88_checked

def box12112_19_gram78 : Tree 12 := .split 0 0x0 3 6 (-42301336500868) box12112_19_gram79 box12112_19_gram82
private theorem box12112_19_gram78_checked : box12112_19_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram78_run box12112_19_gram78_left_eq box12112_19_gram78_right_eq box12112_19_gram79_checked box12112_19_gram82_checked

def box12112_19_gram76 : Tree 12 := .split 3 0x728386322130 2 8 (-180786925219229) box12112_19_gram77 box12112_19_gram78
private theorem box12112_19_gram76_checked : box12112_19_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram76_run box12112_19_gram76_left_eq box12112_19_gram76_right_eq box12112_19_gram77_checked box12112_19_gram78_checked

private def box12112_19_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram75_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram89_run0 : Option (Grid 12) := box12112_19_gram89_run0Rows.map Grid.ofRows
private theorem box12112_19_gram89_run0_eq : (box12112_19_gram75_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram89_run0 := by decide +kernel

private theorem box12112_19_gram89_run : box12112_19_gram75_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram89_run0 :=
  box12112_19_gram89_run0_eq

def box12112_19_gram89 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram89_checked : box12112_19_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram75_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram89_run (by decide +kernel)

def box12112_19_gram75 : Tree 12 := .split 1 0x6130 2 3 (47601019977216) box12112_19_gram76 box12112_19_gram89
private theorem box12112_19_gram75_checked : box12112_19_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram75_run box12112_19_gram75_left_eq box12112_19_gram75_right_eq box12112_19_gram76_checked box12112_19_gram89_checked

def box12112_19_gram73 : Tree 12 := .split 4 0x6032213032857283 3 6 (-54195792629854) box12112_19_gram74 box12112_19_gram75
theorem box12112_19_gram73_checked : box12112_19_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram72_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram73_run box12112_19_gram73_left_eq box12112_19_gram73_right_eq box12112_19_gram74_checked box12112_19_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
