module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1973_right.bind (run row27686Orientation.signs 11 0x54a13210a17575a37541213032a7a27354a1a471a351))).map Grid.toRows)
private def box27686_24_gram2145_run0 : Option (Grid 12) := box27686_24_gram2145_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2145_run0_eq : (box27686_24_gram1973_right.bind (run row27686Orientation.signs 11 0x54a13210a17575a37541213032a7a27354a1a471a351)) = box27686_24_gram2145_run0 := by decide +kernel

private theorem box27686_24_gram2145_run : box27686_24_gram1973_right.bind (run row27686Orientation.signs 11 0x54a13210a17575a37541213032a7a27354a1a471a351) = box27686_24_gram2145_run0 :=
  box27686_24_gram2145_run0_eq

private def box27686_24_gram2145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2145_run0 0 0 3 7 (90191445375991) false).map Grid.toRows)
private def box27686_24_gram2145_left : Option (Grid 12) := box27686_24_gram2145_leftRows.map Grid.ofRows
private theorem box27686_24_gram2145_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2145_run0 0 0 3 7 (90191445375991) false = box27686_24_gram2145_left := by decide +kernel

private def box27686_24_gram2145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2145_run0 0 0 3 7 (90191445375991) true).map Grid.toRows)
private def box27686_24_gram2145_right : Option (Grid 12) := box27686_24_gram2145_rightRows.map Grid.ofRows
private theorem box27686_24_gram2145_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2145_run0 0 0 3 7 (90191445375991) true = box27686_24_gram2145_right := by decide +kernel

private def box27686_24_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2145_left.bind (run row27686Orientation.signs 5 0x2130327070a2a0317031))).map Grid.toRows)
private def box27686_24_gram2146_run0 : Option (Grid 12) := box27686_24_gram2146_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2146_run0_eq : (box27686_24_gram2145_left.bind (run row27686Orientation.signs 5 0x2130327070a2a0317031)) = box27686_24_gram2146_run0 := by decide +kernel

private theorem box27686_24_gram2146_run : box27686_24_gram2145_left.bind (run row27686Orientation.signs 5 0x2130327070a2a0317031) = box27686_24_gram2146_run0 :=
  box27686_24_gram2146_run0_eq

private def box27686_24_gram2146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2146_run0 0 0 1 7 (-51008371115902) false).map Grid.toRows)
private def box27686_24_gram2146_left : Option (Grid 12) := box27686_24_gram2146_leftRows.map Grid.ofRows
private theorem box27686_24_gram2146_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2146_run0 0 0 1 7 (-51008371115902) false = box27686_24_gram2146_left := by decide +kernel

private def box27686_24_gram2146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2146_run0 0 0 1 7 (-51008371115902) true).map Grid.toRows)
private def box27686_24_gram2146_right : Option (Grid 12) := box27686_24_gram2146_rightRows.map Grid.ofRows
private theorem box27686_24_gram2146_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2146_run0 0 0 1 7 (-51008371115902) true = box27686_24_gram2146_right := by decide +kernel

private theorem box27686_24_gram2147_run : box27686_24_gram2146_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2146_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2146_left

private def box27686_24_gram2147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2146_left 0 0 1 10 (177570891209838) false).map Grid.toRows)
private def box27686_24_gram2147_left : Option (Grid 12) := box27686_24_gram2147_leftRows.map Grid.ofRows
private theorem box27686_24_gram2147_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2146_left 0 0 1 10 (177570891209838) false = box27686_24_gram2147_left := by decide +kernel

private def box27686_24_gram2147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2146_left 0 0 1 10 (177570891209838) true).map Grid.toRows)
private def box27686_24_gram2147_right : Option (Grid 12) := box27686_24_gram2147_rightRows.map Grid.ofRows
private theorem box27686_24_gram2147_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2146_left 0 0 1 10 (177570891209838) true = box27686_24_gram2147_right := by decide +kernel

private def box27686_24_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2147_left.bind (run row27686Orientation.signs 6 0x70a2a273a0317051507375a1))).map Grid.toRows)
private def box27686_24_gram2148_run0 : Option (Grid 12) := box27686_24_gram2148_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2148_run0_eq : (box27686_24_gram2147_left.bind (run row27686Orientation.signs 6 0x70a2a273a0317051507375a1)) = box27686_24_gram2148_run0 := by decide +kernel

private theorem box27686_24_gram2148_run : box27686_24_gram2147_left.bind (run row27686Orientation.signs 6 0x70a2a273a0317051507375a1) = box27686_24_gram2148_run0 :=
  box27686_24_gram2148_run0_eq

private def box27686_24_gram2148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2148_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram2148_left : Option (Grid 12) := box27686_24_gram2148_leftRows.map Grid.ofRows
private theorem box27686_24_gram2148_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2148_run0 0 0 3 7 (78370006716073) false = box27686_24_gram2148_left := by decide +kernel

private def box27686_24_gram2148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2148_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram2148_right : Option (Grid 12) := box27686_24_gram2148_rightRows.map Grid.ofRows
private theorem box27686_24_gram2148_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2148_run0 0 0 3 7 (78370006716073) true = box27686_24_gram2148_right := by decide +kernel

private def box27686_24_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2148_left.bind (run row27686Orientation.signs 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_24_gram2149_run0 : Option (Grid 12) := box27686_24_gram2149_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2149_run0_eq : (box27686_24_gram2148_left.bind (run row27686Orientation.signs 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_24_gram2149_run0 := by decide +kernel

private theorem box27686_24_gram2149_run : box27686_24_gram2148_left.bind (run row27686Orientation.signs 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_24_gram2149_run0 :=
  box27686_24_gram2149_run0_eq

def box27686_24_gram2149 : Tree 12 := .close 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_24_gram2149_checked : box27686_24_gram2149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2148_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2149_run (by decide +kernel)

private def box27686_24_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2148_right.bind (run row27686Orientation.signs 15 0x312032a721a7a273a3212130321021a7a273a351213032a7a37153713270))).map Grid.toRows)
private def box27686_24_gram2150_run0 : Option (Grid 12) := box27686_24_gram2150_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2150_run0_eq : (box27686_24_gram2148_right.bind (run row27686Orientation.signs 15 0x312032a721a7a273a3212130321021a7a273a351213032a7a37153713270)) = box27686_24_gram2150_run0 := by decide +kernel

private theorem box27686_24_gram2150_run : box27686_24_gram2148_right.bind (run row27686Orientation.signs 15 0x312032a721a7a273a3212130321021a7a273a351213032a7a37153713270) = box27686_24_gram2150_run0 :=
  box27686_24_gram2150_run0_eq

def box27686_24_gram2150 : Tree 12 := .close 15 0x312032a721a7a273a3212130321021a7a273a351213032a7a37153713270
private theorem box27686_24_gram2150_checked : box27686_24_gram2150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2148_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2150_run (by decide +kernel)

def box27686_24_gram2148 : Tree 12 := .split 6 0x70a2a273a0317051507375a1 3 7 (78370006716073) box27686_24_gram2149 box27686_24_gram2150
private theorem box27686_24_gram2148_checked : box27686_24_gram2148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2147_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2148_run box27686_24_gram2148_left_eq box27686_24_gram2148_right_eq box27686_24_gram2149_checked box27686_24_gram2150_checked

private def box27686_24_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2147_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram2151_run0 : Option (Grid 12) := box27686_24_gram2151_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2151_run0_eq : (box27686_24_gram2147_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram2151_run0 := by decide +kernel

private theorem box27686_24_gram2151_run : box27686_24_gram2147_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram2151_run0 :=
  box27686_24_gram2151_run0_eq

def box27686_24_gram2151 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram2151_checked : box27686_24_gram2151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2147_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2151_run (by decide +kernel)

def box27686_24_gram2147 : Tree 12 := .split 0 0x0 1 10 (177570891209838) box27686_24_gram2148 box27686_24_gram2151
private theorem box27686_24_gram2147_checked : box27686_24_gram2147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2146_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2147_run box27686_24_gram2147_left_eq box27686_24_gram2147_right_eq box27686_24_gram2148_checked box27686_24_gram2151_checked

private def box27686_24_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2146_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a37132702130321032a721a771a575a3a273a3717031))).map Grid.toRows)
private def box27686_24_gram2152_run0 : Option (Grid 12) := box27686_24_gram2152_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2152_run0_eq : (box27686_24_gram2146_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a37132702130321032a721a771a575a3a273a3717031)) = box27686_24_gram2152_run0 := by decide +kernel

private theorem box27686_24_gram2152_run : box27686_24_gram2146_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a37132702130321032a721a771a575a3a273a3717031) = box27686_24_gram2152_run0 :=
  box27686_24_gram2152_run0_eq

def box27686_24_gram2152 : Tree 12 := .close 15 0x321032a721a7a273a37132702130321032a721a771a575a3a273a3717031
private theorem box27686_24_gram2152_checked : box27686_24_gram2152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2146_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2152_run (by decide +kernel)

def box27686_24_gram2146 : Tree 12 := .split 5 0x2130327070a2a0317031 1 7 (-51008371115902) box27686_24_gram2147 box27686_24_gram2152
private theorem box27686_24_gram2146_checked : box27686_24_gram2146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2145_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2146_run box27686_24_gram2146_left_eq box27686_24_gram2146_right_eq box27686_24_gram2147_checked box27686_24_gram2152_checked

private def box27686_24_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2145_right.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a273507354a1a3515341213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_24_gram2153_run0 : Option (Grid 12) := box27686_24_gram2153_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2153_run0_eq : (box27686_24_gram2145_right.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a273507354a1a3515341213043a732a7a17575a3a273)) = box27686_24_gram2153_run0 := by decide +kernel

private def box27686_24_gram2153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2153_run0.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3))).map Grid.toRows)
private def box27686_24_gram2153_run32 : Option (Grid 12) := box27686_24_gram2153_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2153_run32_eq : (box27686_24_gram2153_run0.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3)) = box27686_24_gram2153_run32 := by decide +kernel

private def box27686_24_gram2153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2153_run32.bind (run row27686Orientation.signs 27 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a3515321))).map Grid.toRows)
private def box27686_24_gram2153_run64 : Option (Grid 12) := box27686_24_gram2153_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2153_run64_eq : (box27686_24_gram2153_run32.bind (run row27686Orientation.signs 27 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a3515321)) = box27686_24_gram2153_run64 := by decide +kernel

private theorem box27686_24_gram2153_run : box27686_24_gram2145_right.bind (run row27686Orientation.signs 91 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a273507354a1a3515341213043a732a7a17575a3a273) = box27686_24_gram2153_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a273507354a1a3515341213043a732a7a17575a3a273 box27686_24_gram2153_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3 box27686_24_gram2153_run32_eq (box27686_24_gram2153_run64_eq))

def box27686_24_gram2153 : Tree 12 := .close 91 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a273507354a1a3515341213043a732a7a17575a3a273
private theorem box27686_24_gram2153_checked : box27686_24_gram2153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2145_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2153_run (by decide +kernel)

def box27686_24_gram2145 : Tree 12 := .split 11 0x54a13210a17575a37541213032a7a27354a1a471a351 3 7 (90191445375991) box27686_24_gram2146 box27686_24_gram2153
theorem box27686_24_gram2145_checked : box27686_24_gram2145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1973_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2145_run box27686_24_gram2145_left_eq box27686_24_gram2145_right_eq box27686_24_gram2146_checked box27686_24_gram2153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
