module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12076_14_start : Option (Grid 12) := box12076_14_startRows.map Grid.ofRows
private theorem box12076_14_start_eq : (some (angleStart row12076Pattern row12076Cuts (208959985835573, 209329421742506))) = box12076_14_start := by decide +kernel

private def box12076_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_start.bind (run row12076Orientation.signs 9 0xa3b7b3a76130213060323260a17472636032))).map Grid.toRows)
private def box12076_14_gram0_run0 : Option (Grid 12) := box12076_14_gram0_run0Rows.map Grid.ofRows
private theorem box12076_14_gram0_run0_eq : (box12076_14_start.bind (run row12076Orientation.signs 9 0xa3b7b3a76130213060323260a17472636032)) = box12076_14_gram0_run0 := by decide +kernel

private theorem box12076_14_gram0_run : box12076_14_start.bind (run row12076Orientation.signs 9 0xa3b7b3a76130213060323260a17472636032) = box12076_14_gram0_run0 :=
  box12076_14_gram0_run0_eq

private def box12076_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram0_run0 0 0 6 10 (-116095895252468) false).map Grid.toRows)
private def box12076_14_gram0_left : Option (Grid 12) := box12076_14_gram0_leftRows.map Grid.ofRows
private theorem box12076_14_gram0_left_eq : splitChild? row12076Orientation.signs box12076_14_gram0_run0 0 0 6 10 (-116095895252468) false = box12076_14_gram0_left := by decide +kernel

private def box12076_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram0_run0 0 0 6 10 (-116095895252468) true).map Grid.toRows)
private def box12076_14_gram0_right : Option (Grid 12) := box12076_14_gram0_rightRows.map Grid.ofRows
private theorem box12076_14_gram0_right_eq : splitChild? row12076Orientation.signs box12076_14_gram0_run0 0 0 6 10 (-116095895252468) true = box12076_14_gram0_right := by decide +kernel

private def box12076_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram0_left.bind (run row12076Orientation.signs 6 0xa7b676baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_14_gram1_run0 : Option (Grid 12) := box12076_14_gram1_run0Rows.map Grid.ofRows
private theorem box12076_14_gram1_run0_eq : (box12076_14_gram0_left.bind (run row12076Orientation.signs 6 0xa7b676baa6b776baa6b776ba)) = box12076_14_gram1_run0 := by decide +kernel

private theorem box12076_14_gram1_run : box12076_14_gram0_left.bind (run row12076Orientation.signs 6 0xa7b676baa6b776baa6b776ba) = box12076_14_gram1_run0 :=
  box12076_14_gram1_run0_eq

def box12076_14_gram1 : Tree 12 := .close 6 0xa7b676baa6b776baa6b776ba
private theorem box12076_14_gram1_checked : box12076_14_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram1_run (by decide +kernel)

private theorem box12076_14_gram2_run : box12076_14_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram0_right

private def box12076_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram0_right 0 0 8 10 (-101527370756446) false).map Grid.toRows)
private def box12076_14_gram2_left : Option (Grid 12) := box12076_14_gram2_leftRows.map Grid.ofRows
private theorem box12076_14_gram2_left_eq : splitChild? row12076Orientation.signs box12076_14_gram0_right 0 0 8 10 (-101527370756446) false = box12076_14_gram2_left := by decide +kernel

private def box12076_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram0_right 0 0 8 10 (-101527370756446) true).map Grid.toRows)
private def box12076_14_gram2_right : Option (Grid 12) := box12076_14_gram2_rightRows.map Grid.ofRows
private theorem box12076_14_gram2_right_eq : splitChild? row12076Orientation.signs box12076_14_gram0_right 0 0 8 10 (-101527370756446) true = box12076_14_gram2_right := by decide +kernel

private def box12076_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram2_left.bind (run row12076Orientation.signs 2 0xb4a864a8))).map Grid.toRows)
private def box12076_14_gram3_run0 : Option (Grid 12) := box12076_14_gram3_run0Rows.map Grid.ofRows
private theorem box12076_14_gram3_run0_eq : (box12076_14_gram2_left.bind (run row12076Orientation.signs 2 0xb4a864a8)) = box12076_14_gram3_run0 := by decide +kernel

private theorem box12076_14_gram3_run : box12076_14_gram2_left.bind (run row12076Orientation.signs 2 0xb4a864a8) = box12076_14_gram3_run0 :=
  box12076_14_gram3_run0_eq

private def box12076_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram3_run0 0 0 6 10 (-72437128755589) false).map Grid.toRows)
private def box12076_14_gram3_left : Option (Grid 12) := box12076_14_gram3_leftRows.map Grid.ofRows
private theorem box12076_14_gram3_left_eq : splitChild? row12076Orientation.signs box12076_14_gram3_run0 0 0 6 10 (-72437128755589) false = box12076_14_gram3_left := by decide +kernel

private def box12076_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram3_run0 0 0 6 10 (-72437128755589) true).map Grid.toRows)
private def box12076_14_gram3_right : Option (Grid 12) := box12076_14_gram3_rightRows.map Grid.ofRows
private theorem box12076_14_gram3_right_eq : splitChild? row12076Orientation.signs box12076_14_gram3_run0 0 0 6 10 (-72437128755589) true = box12076_14_gram3_right := by decide +kernel

private def box12076_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386))).map Grid.toRows)
private def box12076_14_gram4_run0 : Option (Grid 12) := box12076_14_gram4_run0Rows.map Grid.ofRows
private theorem box12076_14_gram4_run0_eq : (box12076_14_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386)) = box12076_14_gram4_run0 := by decide +kernel

private theorem box12076_14_gram4_run : box12076_14_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386) = box12076_14_gram4_run0 :=
  box12076_14_gram4_run0_eq

def box12076_14_gram4 : Tree 12 := .close 3 0xa67376baa386
private theorem box12076_14_gram4_checked : box12076_14_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram4_run (by decide +kernel)

private def box12076_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram3_right.bind (run row12076Orientation.signs 4 0x649884ba82a6a896))).map Grid.toRows)
private def box12076_14_gram5_run0 : Option (Grid 12) := box12076_14_gram5_run0Rows.map Grid.ofRows
private theorem box12076_14_gram5_run0_eq : (box12076_14_gram3_right.bind (run row12076Orientation.signs 4 0x649884ba82a6a896)) = box12076_14_gram5_run0 := by decide +kernel

private theorem box12076_14_gram5_run : box12076_14_gram3_right.bind (run row12076Orientation.signs 4 0x649884ba82a6a896) = box12076_14_gram5_run0 :=
  box12076_14_gram5_run0_eq

private def box12076_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram5_run0 0 0 8 10 (-130907078988061) false).map Grid.toRows)
private def box12076_14_gram5_left : Option (Grid 12) := box12076_14_gram5_leftRows.map Grid.ofRows
private theorem box12076_14_gram5_left_eq : splitChild? row12076Orientation.signs box12076_14_gram5_run0 0 0 8 10 (-130907078988061) false = box12076_14_gram5_left := by decide +kernel

private def box12076_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram5_run0 0 0 8 10 (-130907078988061) true).map Grid.toRows)
private def box12076_14_gram5_right : Option (Grid 12) := box12076_14_gram5_rightRows.map Grid.ofRows
private theorem box12076_14_gram5_right_eq : splitChild? row12076Orientation.signs box12076_14_gram5_run0 0 0 8 10 (-130907078988061) true = box12076_14_gram5_right := by decide +kernel

private def box12076_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram5_left.bind (run row12076Orientation.signs 32 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3a683b173a16391a2a132213063a832a86498a3b7b3a7a8968496a3869286a285619442a3a68391a2b4a864a863a86498a3b7b3a784a682a6a986a38682a5a285))).map Grid.toRows)
private def box12076_14_gram6_run0 : Option (Grid 12) := box12076_14_gram6_run0Rows.map Grid.ofRows
private theorem box12076_14_gram6_run0_eq : (box12076_14_gram5_left.bind (run row12076Orientation.signs 32 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3a683b173a16391a2a132213063a832a86498a3b7b3a7a8968496a3869286a285619442a3a68391a2b4a864a863a86498a3b7b3a784a682a6a986a38682a5a285)) = box12076_14_gram6_run0 := by decide +kernel

private def box12076_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram6_run0.bind (run row12076Orientation.signs 15 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3))).map Grid.toRows)
private def box12076_14_gram6_run32 : Option (Grid 12) := box12076_14_gram6_run32Rows.map Grid.ofRows
private theorem box12076_14_gram6_run32_eq : (box12076_14_gram6_run0.bind (run row12076Orientation.signs 15 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3)) = box12076_14_gram6_run32 := by decide +kernel

private theorem box12076_14_gram6_run : box12076_14_gram5_left.bind (run row12076Orientation.signs 47 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3a683b173a16391a2a132213063a832a86498a3b7b3a7a8968496a3869286a285619442a3a68391a2b4a864a863a86498a3b7b3a784a682a6a986a38682a5a285) = box12076_14_gram6_run32 :=
  run_from_eq row12076Orientation.signs 32 15 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3a683b173a16391a2a132213063a832a86498a3b7b3a7a8968496a3869286a285619442a3a68391a2b4a864a863a86498a3b7b3a784a682a6a986a38682a5a285 box12076_14_gram6_run0_eq (box12076_14_gram6_run32_eq)

def box12076_14_gram6 : Tree 12 := .close 47 0x43212130321043baa3b7b3a742a632a621a6a3864286a176619476b361b3a683b173a16391a2a132213063a832a86498a3b7b3a7a8968496a3869286a285619442a3a68391a2b4a864a863a86498a3b7b3a784a682a6a986a38682a5a285
private theorem box12076_14_gram6_checked : box12076_14_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram6_run (by decide +kernel)

private theorem box12076_14_gram7_run : box12076_14_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram5_right

private def box12076_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram5_right 0 0 6 10 (-50607745507150) false).map Grid.toRows)
private def box12076_14_gram7_left : Option (Grid 12) := box12076_14_gram7_leftRows.map Grid.ofRows
private theorem box12076_14_gram7_left_eq : splitChild? row12076Orientation.signs box12076_14_gram5_right 0 0 6 10 (-50607745507150) false = box12076_14_gram7_left := by decide +kernel

private def box12076_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram5_right 0 0 6 10 (-50607745507150) true).map Grid.toRows)
private def box12076_14_gram7_right : Option (Grid 12) := box12076_14_gram7_rightRows.map Grid.ofRows
private theorem box12076_14_gram7_right_eq : splitChild? row12076Orientation.signs box12076_14_gram5_right 0 0 6 10 (-50607745507150) true = box12076_14_gram7_right := by decide +kernel

private def box12076_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram7_left.bind (run row12076Orientation.signs 8 0x304143baa3b6b3a763a7a37676baa386))).map Grid.toRows)
private def box12076_14_gram8_run0 : Option (Grid 12) := box12076_14_gram8_run0Rows.map Grid.ofRows
private theorem box12076_14_gram8_run0_eq : (box12076_14_gram7_left.bind (run row12076Orientation.signs 8 0x304143baa3b6b3a763a7a37676baa386)) = box12076_14_gram8_run0 := by decide +kernel

private theorem box12076_14_gram8_run : box12076_14_gram7_left.bind (run row12076Orientation.signs 8 0x304143baa3b6b3a763a7a37676baa386) = box12076_14_gram8_run0 :=
  box12076_14_gram8_run0_eq

def box12076_14_gram8 : Tree 12 := .close 8 0x304143baa3b6b3a763a7a37676baa386
private theorem box12076_14_gram8_checked : box12076_14_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram8_run (by decide +kernel)

private def box12076_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram7_right.bind (run row12076Orientation.signs 3 0xa28576ba82a6))).map Grid.toRows)
private def box12076_14_gram9_run0 : Option (Grid 12) := box12076_14_gram9_run0Rows.map Grid.ofRows
private theorem box12076_14_gram9_run0_eq : (box12076_14_gram7_right.bind (run row12076Orientation.signs 3 0xa28576ba82a6)) = box12076_14_gram9_run0 := by decide +kernel

private theorem box12076_14_gram9_run : box12076_14_gram7_right.bind (run row12076Orientation.signs 3 0xa28576ba82a6) = box12076_14_gram9_run0 :=
  box12076_14_gram9_run0_eq

private def box12076_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram9_run0 0 0 8 10 (-116217224872254) false).map Grid.toRows)
private def box12076_14_gram9_left : Option (Grid 12) := box12076_14_gram9_leftRows.map Grid.ofRows
private theorem box12076_14_gram9_left_eq : splitChild? row12076Orientation.signs box12076_14_gram9_run0 0 0 8 10 (-116217224872254) false = box12076_14_gram9_left := by decide +kernel

private def box12076_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram9_run0 0 0 8 10 (-116217224872254) true).map Grid.toRows)
private def box12076_14_gram9_right : Option (Grid 12) := box12076_14_gram9_rightRows.map Grid.ofRows
private theorem box12076_14_gram9_right_eq : splitChild? row12076Orientation.signs box12076_14_gram9_run0 0 0 8 10 (-116217224872254) true = box12076_14_gram9_right := by decide +kernel

private def box12076_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram9_left.bind (run row12076Orientation.signs 32 0x619491a2a16363a8a3b7b3a7a3b7b3a7619491a260322130a3b7b3a772a832a86498a3b7b3a792a682a6a285a174817387ba84ba74bab4a864a8a3b7b3a782a6a986a386))).map Grid.toRows)
private def box12076_14_gram10_run0 : Option (Grid 12) := box12076_14_gram10_run0Rows.map Grid.ofRows
private theorem box12076_14_gram10_run0_eq : (box12076_14_gram9_left.bind (run row12076Orientation.signs 32 0x619491a2a16363a8a3b7b3a7a3b7b3a7619491a260322130a3b7b3a772a832a86498a3b7b3a792a682a6a285a174817387ba84ba74bab4a864a8a3b7b3a782a6a986a386)) = box12076_14_gram10_run0 := by decide +kernel

private def box12076_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram10_run0.bind (run row12076Orientation.signs 2 0x619491a2))).map Grid.toRows)
private def box12076_14_gram10_run32 : Option (Grid 12) := box12076_14_gram10_run32Rows.map Grid.ofRows
private theorem box12076_14_gram10_run32_eq : (box12076_14_gram10_run0.bind (run row12076Orientation.signs 2 0x619491a2)) = box12076_14_gram10_run32 := by decide +kernel

private theorem box12076_14_gram10_run : box12076_14_gram9_left.bind (run row12076Orientation.signs 34 0x619491a2a16363a8a3b7b3a7a3b7b3a7619491a260322130a3b7b3a772a832a86498a3b7b3a792a682a6a285a174817387ba84ba74bab4a864a8a3b7b3a782a6a986a386) = box12076_14_gram10_run32 :=
  run_from_eq row12076Orientation.signs 32 2 0x619491a2a16363a8a3b7b3a7a3b7b3a7619491a260322130a3b7b3a772a832a86498a3b7b3a792a682a6a285a174817387ba84ba74bab4a864a8a3b7b3a782a6a986a386 box12076_14_gram10_run0_eq (box12076_14_gram10_run32_eq)

private def box12076_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram10_run32 0 0 6 10 (-39693053882930) false).map Grid.toRows)
private def box12076_14_gram10_left : Option (Grid 12) := box12076_14_gram10_leftRows.map Grid.ofRows
private theorem box12076_14_gram10_left_eq : splitChild? row12076Orientation.signs box12076_14_gram10_run32 0 0 6 10 (-39693053882930) false = box12076_14_gram10_left := by decide +kernel

private def box12076_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram10_run32 0 0 6 10 (-39693053882930) true).map Grid.toRows)
private def box12076_14_gram10_right : Option (Grid 12) := box12076_14_gram10_rightRows.map Grid.ofRows
private theorem box12076_14_gram10_right_eq : splitChild? row12076Orientation.signs box12076_14_gram10_run32 0 0 6 10 (-39693053882930) true = box12076_14_gram10_right := by decide +kernel

private def box12076_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram10_left.bind (run row12076Orientation.signs 22 0x312032a621a6a376a176a2856194a16391a26172213076ba64a863a832a861a8649884a692a682a672a6a986))).map Grid.toRows)
private def box12076_14_gram11_run0 : Option (Grid 12) := box12076_14_gram11_run0Rows.map Grid.ofRows
private theorem box12076_14_gram11_run0_eq : (box12076_14_gram10_left.bind (run row12076Orientation.signs 22 0x312032a621a6a376a176a2856194a16391a26172213076ba64a863a832a861a8649884a692a682a672a6a986)) = box12076_14_gram11_run0 := by decide +kernel

private theorem box12076_14_gram11_run : box12076_14_gram10_left.bind (run row12076Orientation.signs 22 0x312032a621a6a376a176a2856194a16391a26172213076ba64a863a832a861a8649884a692a682a672a6a986) = box12076_14_gram11_run0 :=
  box12076_14_gram11_run0_eq

def box12076_14_gram11 : Tree 12 := .close 22 0x312032a621a6a376a176a2856194a16391a26172213076ba64a863a832a861a8649884a692a682a672a6a986
private theorem box12076_14_gram11_checked : box12076_14_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram11_run (by decide +kernel)

private def box12076_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram10_right.bind (run row12076Orientation.signs 32 0x81a6a196819661949174978391a261a2647197412130321061a921a997a687a693a692a632a6a285a1946194978391a261726130213076ba64ba63a832a8a3b7b3a793a692a682a672a6a986a386a163))).map Grid.toRows)
private def box12076_14_gram12_run0 : Option (Grid 12) := box12076_14_gram12_run0Rows.map Grid.ofRows
private theorem box12076_14_gram12_run0_eq : (box12076_14_gram10_right.bind (run row12076Orientation.signs 32 0x81a6a196819661949174978391a261a2647197412130321061a921a997a687a693a692a632a6a285a1946194978391a261726130213076ba64ba63a832a8a3b7b3a793a692a682a672a6a986a386a163)) = box12076_14_gram12_run0 := by decide +kernel

private def box12076_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram12_run0.bind (run row12076Orientation.signs 8 0x81a6a196819661949174978391a261a2))).map Grid.toRows)
private def box12076_14_gram12_run32 : Option (Grid 12) := box12076_14_gram12_run32Rows.map Grid.ofRows
private theorem box12076_14_gram12_run32_eq : (box12076_14_gram12_run0.bind (run row12076Orientation.signs 8 0x81a6a196819661949174978391a261a2)) = box12076_14_gram12_run32 := by decide +kernel

private theorem box12076_14_gram12_run : box12076_14_gram10_right.bind (run row12076Orientation.signs 40 0x81a6a196819661949174978391a261a2647197412130321061a921a997a687a693a692a632a6a285a1946194978391a261726130213076ba64ba63a832a8a3b7b3a793a692a682a672a6a986a386a163) = box12076_14_gram12_run32 :=
  run_from_eq row12076Orientation.signs 32 8 0x81a6a196819661949174978391a261a2647197412130321061a921a997a687a693a692a632a6a285a1946194978391a261726130213076ba64ba63a832a8a3b7b3a793a692a682a672a6a986a386a163 box12076_14_gram12_run0_eq (box12076_14_gram12_run32_eq)

def box12076_14_gram12 : Tree 12 := .close 40 0x81a6a196819661949174978391a261a2647197412130321061a921a997a687a693a692a632a6a285a1946194978391a261726130213076ba64ba63a832a8a3b7b3a793a692a682a672a6a986a386a163
private theorem box12076_14_gram12_checked : box12076_14_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram12_run (by decide +kernel)

def box12076_14_gram10 : Tree 12 := .split 34 0x619491a2a16363a8a3b7b3a7a3b7b3a7619491a260322130a3b7b3a772a832a86498a3b7b3a792a682a6a285a174817387ba84ba74bab4a864a8a3b7b3a782a6a986a386 6 10 (-39693053882930) box12076_14_gram11 box12076_14_gram12
private theorem box12076_14_gram10_checked : box12076_14_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram10_run box12076_14_gram10_left_eq box12076_14_gram10_right_eq box12076_14_gram11_checked box12076_14_gram12_checked

private def box12076_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram9_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_14_gram13_run0 : Option (Grid 12) := box12076_14_gram13_run0Rows.map Grid.ofRows
private theorem box12076_14_gram13_run0_eq : (box12076_14_gram9_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_14_gram13_run0 := by decide +kernel

private theorem box12076_14_gram13_run : box12076_14_gram9_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_14_gram13_run0 :=
  box12076_14_gram13_run0_eq

private def box12076_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram13_run0 0 0 6 10 (-39693053882930) false).map Grid.toRows)
private def box12076_14_gram13_left : Option (Grid 12) := box12076_14_gram13_leftRows.map Grid.ofRows
private theorem box12076_14_gram13_left_eq : splitChild? row12076Orientation.signs box12076_14_gram13_run0 0 0 6 10 (-39693053882930) false = box12076_14_gram13_left := by decide +kernel

private def box12076_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram13_run0 0 0 6 10 (-39693053882930) true).map Grid.toRows)
private def box12076_14_gram13_right : Option (Grid 12) := box12076_14_gram13_rightRows.map Grid.ofRows
private theorem box12076_14_gram13_right_eq : splitChild? row12076Orientation.signs box12076_14_gram13_run0 0 0 6 10 (-39693053882930) true = box12076_14_gram13_right := by decide +kernel

private def box12076_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram13_left.bind (run row12076Orientation.signs 18 0x61949174617497839172617221303210219797a687a693a692a672a697ba76ba64a9a986))).map Grid.toRows)
private def box12076_14_gram14_run0 : Option (Grid 12) := box12076_14_gram14_run0Rows.map Grid.ofRows
private theorem box12076_14_gram14_run0_eq : (box12076_14_gram13_left.bind (run row12076Orientation.signs 18 0x61949174617497839172617221303210219797a687a693a692a672a697ba76ba64a9a986)) = box12076_14_gram14_run0 := by decide +kernel

private theorem box12076_14_gram14_run : box12076_14_gram13_left.bind (run row12076Orientation.signs 18 0x61949174617497839172617221303210219797a687a693a692a672a697ba76ba64a9a986) = box12076_14_gram14_run0 :=
  box12076_14_gram14_run0_eq

def box12076_14_gram14 : Tree 12 := .close 18 0x61949174617497839172617221303210219797a687a693a692a672a697ba76ba64a9a986
private theorem box12076_14_gram14_checked : box12076_14_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram14_run (by decide +kernel)

private def box12076_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram13_right.bind (run row12076Orientation.signs 22 0xa196617491a261a2a285a164617282a672a67295a28561a4a19491a297ba76ba64a975a8b9a692a682a6a986))).map Grid.toRows)
private def box12076_14_gram15_run0 : Option (Grid 12) := box12076_14_gram15_run0Rows.map Grid.ofRows
private theorem box12076_14_gram15_run0_eq : (box12076_14_gram13_right.bind (run row12076Orientation.signs 22 0xa196617491a261a2a285a164617282a672a67295a28561a4a19491a297ba76ba64a975a8b9a692a682a6a986)) = box12076_14_gram15_run0 := by decide +kernel

private theorem box12076_14_gram15_run : box12076_14_gram13_right.bind (run row12076Orientation.signs 22 0xa196617491a261a2a285a164617282a672a67295a28561a4a19491a297ba76ba64a975a8b9a692a682a6a986) = box12076_14_gram15_run0 :=
  box12076_14_gram15_run0_eq

def box12076_14_gram15 : Tree 12 := .close 22 0xa196617491a261a2a285a164617282a672a67295a28561a4a19491a297ba76ba64a975a8b9a692a682a6a986
private theorem box12076_14_gram15_checked : box12076_14_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram15_run (by decide +kernel)

def box12076_14_gram13 : Tree 12 := .split 1 0x87ba 6 10 (-39693053882930) box12076_14_gram14 box12076_14_gram15
private theorem box12076_14_gram13_checked : box12076_14_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram13_run box12076_14_gram13_left_eq box12076_14_gram13_right_eq box12076_14_gram14_checked box12076_14_gram15_checked

def box12076_14_gram9 : Tree 12 := .split 3 0xa28576ba82a6 8 10 (-116217224872254) box12076_14_gram10 box12076_14_gram13
private theorem box12076_14_gram9_checked : box12076_14_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram9_run box12076_14_gram9_left_eq box12076_14_gram9_right_eq box12076_14_gram10_checked box12076_14_gram13_checked

def box12076_14_gram7 : Tree 12 := .split 0 0x0 6 10 (-50607745507150) box12076_14_gram8 box12076_14_gram9
private theorem box12076_14_gram7_checked : box12076_14_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram7_run box12076_14_gram7_left_eq box12076_14_gram7_right_eq box12076_14_gram8_checked box12076_14_gram9_checked

def box12076_14_gram5 : Tree 12 := .split 4 0x649884ba82a6a896 8 10 (-130907078988061) box12076_14_gram6 box12076_14_gram7
private theorem box12076_14_gram5_checked : box12076_14_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram5_run box12076_14_gram5_left_eq box12076_14_gram5_right_eq box12076_14_gram6_checked box12076_14_gram7_checked

def box12076_14_gram3 : Tree 12 := .split 2 0xb4a864a8 6 10 (-72437128755589) box12076_14_gram4 box12076_14_gram5
private theorem box12076_14_gram3_checked : box12076_14_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram3_run box12076_14_gram3_left_eq box12076_14_gram3_right_eq box12076_14_gram4_checked box12076_14_gram5_checked

private theorem box12076_14_gram16_run : box12076_14_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram2_right

private def box12076_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram2_right 0 0 6 10 (-72437128755589) false).map Grid.toRows)
private def box12076_14_gram16_left : Option (Grid 12) := box12076_14_gram16_leftRows.map Grid.ofRows
private theorem box12076_14_gram16_left_eq : splitChild? row12076Orientation.signs box12076_14_gram2_right 0 0 6 10 (-72437128755589) false = box12076_14_gram16_left := by decide +kernel

private def box12076_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram2_right 0 0 6 10 (-72437128755589) true).map Grid.toRows)
private def box12076_14_gram16_right : Option (Grid 12) := box12076_14_gram16_rightRows.map Grid.ofRows
private theorem box12076_14_gram16_right_eq : splitChild? row12076Orientation.signs box12076_14_gram2_right 0 0 6 10 (-72437128755589) true = box12076_14_gram16_right := by decide +kernel

private def box12076_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram16_left.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_14_gram17_run0 : Option (Grid 12) := box12076_14_gram17_run0Rows.map Grid.ofRows
private theorem box12076_14_gram17_run0_eq : (box12076_14_gram16_left.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_14_gram17_run0 := by decide +kernel

private theorem box12076_14_gram17_run : box12076_14_gram16_left.bind (run row12076Orientation.signs 1 0x76ba) = box12076_14_gram17_run0 :=
  box12076_14_gram17_run0_eq

private def box12076_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram17_run0 0 0 8 10 (-65152866507578) false).map Grid.toRows)
private def box12076_14_gram17_left : Option (Grid 12) := box12076_14_gram17_leftRows.map Grid.ofRows
private theorem box12076_14_gram17_left_eq : splitChild? row12076Orientation.signs box12076_14_gram17_run0 0 0 8 10 (-65152866507578) false = box12076_14_gram17_left := by decide +kernel

private def box12076_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram17_run0 0 0 8 10 (-65152866507578) true).map Grid.toRows)
private def box12076_14_gram17_right : Option (Grid 12) := box12076_14_gram17_rightRows.map Grid.ofRows
private theorem box12076_14_gram17_right_eq : splitChild? row12076Orientation.signs box12076_14_gram17_run0 0 0 8 10 (-65152866507578) true = box12076_14_gram17_right := by decide +kernel

private def box12076_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram17_left.bind (run row12076Orientation.signs 2 0xb4a864a8))).map Grid.toRows)
private def box12076_14_gram18_run0 : Option (Grid 12) := box12076_14_gram18_run0Rows.map Grid.ofRows
private theorem box12076_14_gram18_run0_eq : (box12076_14_gram17_left.bind (run row12076Orientation.signs 2 0xb4a864a8)) = box12076_14_gram18_run0 := by decide +kernel

private theorem box12076_14_gram18_run : box12076_14_gram17_left.bind (run row12076Orientation.signs 2 0xb4a864a8) = box12076_14_gram18_run0 :=
  box12076_14_gram18_run0_eq

private def box12076_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram18_run0 0 0 6 10 (-94266512004029) false).map Grid.toRows)
private def box12076_14_gram18_left : Option (Grid 12) := box12076_14_gram18_leftRows.map Grid.ofRows
private theorem box12076_14_gram18_left_eq : splitChild? row12076Orientation.signs box12076_14_gram18_run0 0 0 6 10 (-94266512004029) false = box12076_14_gram18_left := by decide +kernel

private def box12076_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram18_run0 0 0 6 10 (-94266512004029) true).map Grid.toRows)
private def box12076_14_gram18_right : Option (Grid 12) := box12076_14_gram18_rightRows.map Grid.ofRows
private theorem box12076_14_gram18_right_eq : splitChild? row12076Orientation.signs box12076_14_gram18_run0 0 0 6 10 (-94266512004029) true = box12076_14_gram18_right := by decide +kernel

private def box12076_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram18_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376))).map Grid.toRows)
private def box12076_14_gram19_run0 : Option (Grid 12) := box12076_14_gram19_run0Rows.map Grid.ofRows
private theorem box12076_14_gram19_run0_eq : (box12076_14_gram18_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376)) = box12076_14_gram19_run0 := by decide +kernel

private theorem box12076_14_gram19_run : box12076_14_gram18_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376) = box12076_14_gram19_run0 :=
  box12076_14_gram19_run0_eq

def box12076_14_gram19 : Tree 12 := .close 6 0x63baa3b7b3a7b3a6a386a376
private theorem box12076_14_gram19_checked : box12076_14_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram19_run (by decide +kernel)

private def box12076_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram18_right.bind (run row12076Orientation.signs 32 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783876372639172403121304310321063a821979386a376437687a3978387637263403163a893a6a376437687a363a897a672a6a37676ba97b6b9a6b2a682a6a986))).map Grid.toRows)
private def box12076_14_gram20_run0 : Option (Grid 12) := box12076_14_gram20_run0Rows.map Grid.ofRows
private theorem box12076_14_gram20_run0_eq : (box12076_14_gram18_right.bind (run row12076Orientation.signs 32 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783876372639172403121304310321063a821979386a376437687a3978387637263403163a893a6a376437687a363a897a672a6a37676ba97b6b9a6b2a682a6a986)) = box12076_14_gram20_run0 := by decide +kernel

private def box12076_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram20_run0.bind (run row12076Orientation.signs 32 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783))).map Grid.toRows)
private def box12076_14_gram20_run32 : Option (Grid 12) := box12076_14_gram20_run32Rows.map Grid.ofRows
private theorem box12076_14_gram20_run32_eq : (box12076_14_gram20_run0.bind (run row12076Orientation.signs 32 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783)) = box12076_14_gram20_run32 := by decide +kernel

private def box12076_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram20_run32.bind (run row12076Orientation.signs 29 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286))).map Grid.toRows)
private def box12076_14_gram20_run64 : Option (Grid 12) := box12076_14_gram20_run64Rows.map Grid.ofRows
private theorem box12076_14_gram20_run64_eq : (box12076_14_gram20_run32.bind (run row12076Orientation.signs 29 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286)) = box12076_14_gram20_run64 := by decide +kernel

private theorem box12076_14_gram20_run : box12076_14_gram18_right.bind (run row12076Orientation.signs 93 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783876372639172403121304310321063a821979386a376437687a3978387637263403163a893a6a376437687a363a897a672a6a37676ba97b6b9a6b2a682a6a986) = box12076_14_gram20_run64 :=
  run_from_eq row12076Orientation.signs 32 61 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783876372639172403121304310321063a821979386a376437687a3978387637263403163a893a6a376437687a363a897a672a6a37676ba97b6b9a6b2a682a6a986 box12076_14_gram20_run0_eq (run_from_eq row12076Orientation.signs 32 29 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783 box12076_14_gram20_run32_eq (box12076_14_gram20_run64_eq))

def box12076_14_gram20 : Tree 12 := .close 93 0x63a4647143212130421032106497619721979286427661a497838273876391729741403121304310321063a86497219742b6b4a643a693869286a376a17661a487a3978382738763b2637263917261729741403121304310321063a864972197a376437697839172974140312130431032102197938687a39783876372639172403121304310321063a821979386a376437687a3978387637263403163a893a6a376437687a363a897a672a6a37676ba97b6b9a6b2a682a6a986
private theorem box12076_14_gram20_checked : box12076_14_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram20_run (by decide +kernel)

def box12076_14_gram18 : Tree 12 := .split 2 0xb4a864a8 6 10 (-94266512004029) box12076_14_gram19 box12076_14_gram20
private theorem box12076_14_gram18_checked : box12076_14_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram18_run box12076_14_gram18_left_eq box12076_14_gram18_right_eq box12076_14_gram19_checked box12076_14_gram20_checked

private theorem box12076_14_gram21_run : box12076_14_gram17_right.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram17_right :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram17_right

private def box12076_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram17_right 0 0 6 10 (-94266512004029) false).map Grid.toRows)
private def box12076_14_gram21_left : Option (Grid 12) := box12076_14_gram21_leftRows.map Grid.ofRows
private theorem box12076_14_gram21_left_eq : splitChild? row12076Orientation.signs box12076_14_gram17_right 0 0 6 10 (-94266512004029) false = box12076_14_gram21_left := by decide +kernel

private def box12076_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram17_right 0 0 6 10 (-94266512004029) true).map Grid.toRows)
private def box12076_14_gram21_right : Option (Grid 12) := box12076_14_gram21_rightRows.map Grid.ofRows
private theorem box12076_14_gram21_right_eq : splitChild? row12076Orientation.signs box12076_14_gram17_right 0 0 6 10 (-94266512004029) true = box12076_14_gram21_right := by decide +kernel

private def box12076_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram21_left.bind (run row12076Orientation.signs 31 0x619861a791a4a19491726172a132974172a69286a37682a397839172213087ba76ba32a8a3b7b3a797b6b9a6b8a697a6b3a693a672a6a986a37682a5a263))).map Grid.toRows)
private def box12076_14_gram22_run0 : Option (Grid 12) := box12076_14_gram22_run0Rows.map Grid.ofRows
private theorem box12076_14_gram22_run0_eq : (box12076_14_gram21_left.bind (run row12076Orientation.signs 31 0x619861a791a4a19491726172a132974172a69286a37682a397839172213087ba76ba32a8a3b7b3a797b6b9a6b8a697a6b3a693a672a6a986a37682a5a263)) = box12076_14_gram22_run0 := by decide +kernel

private theorem box12076_14_gram22_run : box12076_14_gram21_left.bind (run row12076Orientation.signs 31 0x619861a791a4a19491726172a132974172a69286a37682a397839172213087ba76ba32a8a3b7b3a797b6b9a6b8a697a6b3a693a672a6a986a37682a5a263) = box12076_14_gram22_run0 :=
  box12076_14_gram22_run0_eq

def box12076_14_gram22 : Tree 12 := .close 31 0x619861a791a4a19491726172a132974172a69286a37682a397839172213087ba76ba32a8a3b7b3a797b6b9a6b8a697a6b3a693a672a6a986a37682a5a263
private theorem box12076_14_gram22_checked : box12076_14_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram22_run (by decide +kernel)

private def box12076_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986))).map Grid.toRows)
private def box12076_14_gram23_run0 : Option (Grid 12) := box12076_14_gram23_run0Rows.map Grid.ofRows
private theorem box12076_14_gram23_run0_eq : (box12076_14_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986)) = box12076_14_gram23_run0 := by decide +kernel

private theorem box12076_14_gram23_run : box12076_14_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986) = box12076_14_gram23_run0 :=
  box12076_14_gram23_run0_eq

def box12076_14_gram23 : Tree 12 := .close 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986
private theorem box12076_14_gram23_checked : box12076_14_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram23_run (by decide +kernel)

def box12076_14_gram21 : Tree 12 := .split 0 0x0 6 10 (-94266512004029) box12076_14_gram22 box12076_14_gram23
private theorem box12076_14_gram21_checked : box12076_14_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram21_run box12076_14_gram21_left_eq box12076_14_gram21_right_eq box12076_14_gram22_checked box12076_14_gram23_checked

def box12076_14_gram17 : Tree 12 := .split 1 0x76ba 8 10 (-65152866507578) box12076_14_gram18 box12076_14_gram21
private theorem box12076_14_gram17_checked : box12076_14_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram17_run box12076_14_gram17_left_eq box12076_14_gram17_right_eq box12076_14_gram18_checked box12076_14_gram21_checked

private theorem box12076_14_gram24_run : box12076_14_gram16_right.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram16_right :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram16_right

private def box12076_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram16_right 0 0 8 10 (-65152866507578) false).map Grid.toRows)
private def box12076_14_gram24_left : Option (Grid 12) := box12076_14_gram24_leftRows.map Grid.ofRows
private theorem box12076_14_gram24_left_eq : splitChild? row12076Orientation.signs box12076_14_gram16_right 0 0 8 10 (-65152866507578) false = box12076_14_gram24_left := by decide +kernel

private def box12076_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram16_right 0 0 8 10 (-65152866507578) true).map Grid.toRows)
private def box12076_14_gram24_right : Option (Grid 12) := box12076_14_gram24_rightRows.map Grid.ofRows
private theorem box12076_14_gram24_right_eq : splitChild? row12076Orientation.signs box12076_14_gram16_right 0 0 8 10 (-65152866507578) true = box12076_14_gram24_right := by decide +kernel

private theorem box12076_14_gram25_run : box12076_14_gram24_left.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram24_left :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram24_left

private def box12076_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram24_left 0 0 6 10 (-50607745507150) false).map Grid.toRows)
private def box12076_14_gram25_left : Option (Grid 12) := box12076_14_gram25_leftRows.map Grid.ofRows
private theorem box12076_14_gram25_left_eq : splitChild? row12076Orientation.signs box12076_14_gram24_left 0 0 6 10 (-50607745507150) false = box12076_14_gram25_left := by decide +kernel

private def box12076_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram24_left 0 0 6 10 (-50607745507150) true).map Grid.toRows)
private def box12076_14_gram25_right : Option (Grid 12) := box12076_14_gram25_rightRows.map Grid.ofRows
private theorem box12076_14_gram25_right_eq : splitChild? row12076Orientation.signs box12076_14_gram24_left 0 0 6 10 (-50607745507150) true = box12076_14_gram25_right := by decide +kernel

private def box12076_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram25_left.bind (run row12076Orientation.signs 10 0x617293a672a6a376437697ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_14_gram26_run0 : Option (Grid 12) := box12076_14_gram26_run0Rows.map Grid.ofRows
private theorem box12076_14_gram26_run0_eq : (box12076_14_gram25_left.bind (run row12076Orientation.signs 10 0x617293a672a6a376437697ba76ba64a9b9a6a986)) = box12076_14_gram26_run0 := by decide +kernel

private theorem box12076_14_gram26_run : box12076_14_gram25_left.bind (run row12076Orientation.signs 10 0x617293a672a6a376437697ba76ba64a9b9a6a986) = box12076_14_gram26_run0 :=
  box12076_14_gram26_run0_eq

private def box12076_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram26_run0 0 0 8 10 (-83340118632012) false).map Grid.toRows)
private def box12076_14_gram26_left : Option (Grid 12) := box12076_14_gram26_leftRows.map Grid.ofRows
private theorem box12076_14_gram26_left_eq : splitChild? row12076Orientation.signs box12076_14_gram26_run0 0 0 8 10 (-83340118632012) false = box12076_14_gram26_left := by decide +kernel

private def box12076_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram26_run0 0 0 8 10 (-83340118632012) true).map Grid.toRows)
private def box12076_14_gram26_right : Option (Grid 12) := box12076_14_gram26_rightRows.map Grid.ofRows
private theorem box12076_14_gram26_right_eq : splitChild? row12076Orientation.signs box12076_14_gram26_run0 0 0 8 10 (-83340118632012) true = box12076_14_gram26_right := by decide +kernel

private def box12076_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram26_left.bind (run row12076Orientation.signs 18 0x9732729192719721213032102197917497837263917287ba63a897a687a693a6a98687a3))).map Grid.toRows)
private def box12076_14_gram27_run0 : Option (Grid 12) := box12076_14_gram27_run0Rows.map Grid.ofRows
private theorem box12076_14_gram27_run0_eq : (box12076_14_gram26_left.bind (run row12076Orientation.signs 18 0x9732729192719721213032102197917497837263917287ba63a897a687a693a6a98687a3)) = box12076_14_gram27_run0 := by decide +kernel

private theorem box12076_14_gram27_run : box12076_14_gram26_left.bind (run row12076Orientation.signs 18 0x9732729192719721213032102197917497837263917287ba63a897a687a693a6a98687a3) = box12076_14_gram27_run0 :=
  box12076_14_gram27_run0_eq

def box12076_14_gram27 : Tree 12 := .close 18 0x9732729192719721213032102197917497837263917287ba63a897a687a693a6a98687a3
private theorem box12076_14_gram27_checked : box12076_14_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram27_run (by decide +kernel)

private def box12076_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram26_right.bind (run row12076Orientation.signs 26 0x762172302130321061a7219771a691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031))).map Grid.toRows)
private def box12076_14_gram28_run0 : Option (Grid 12) := box12076_14_gram28_run0Rows.map Grid.ofRows
private theorem box12076_14_gram28_run0_eq : (box12076_14_gram26_right.bind (run row12076Orientation.signs 26 0x762172302130321061a7219771a691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031)) = box12076_14_gram28_run0 := by decide +kernel

private theorem box12076_14_gram28_run : box12076_14_gram26_right.bind (run row12076Orientation.signs 26 0x762172302130321061a7219771a691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031) = box12076_14_gram28_run0 :=
  box12076_14_gram28_run0_eq

def box12076_14_gram28 : Tree 12 := .close 26 0x762172302130321061a7219771a691a461a4a194706491724031431043a6a17661a497834031431087ba64a9b8a697a6a9864031
private theorem box12076_14_gram28_checked : box12076_14_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram28_run (by decide +kernel)

def box12076_14_gram26 : Tree 12 := .split 10 0x617293a672a6a376437697ba76ba64a9b9a6a986 8 10 (-83340118632012) box12076_14_gram27 box12076_14_gram28
private theorem box12076_14_gram26_checked : box12076_14_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram26_run box12076_14_gram26_left_eq box12076_14_gram26_right_eq box12076_14_gram27_checked box12076_14_gram28_checked

private theorem box12076_14_gram29_run : box12076_14_gram25_right.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram25_right :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram25_right

private def box12076_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram25_right 0 0 8 10 (-83340118632012) false).map Grid.toRows)
private def box12076_14_gram29_left : Option (Grid 12) := box12076_14_gram29_leftRows.map Grid.ofRows
private theorem box12076_14_gram29_left_eq : splitChild? row12076Orientation.signs box12076_14_gram25_right 0 0 8 10 (-83340118632012) false = box12076_14_gram29_left := by decide +kernel

private def box12076_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram25_right 0 0 8 10 (-83340118632012) true).map Grid.toRows)
private def box12076_14_gram29_right : Option (Grid 12) := box12076_14_gram29_rightRows.map Grid.ofRows
private theorem box12076_14_gram29_right_eq : splitChild? row12076Orientation.signs box12076_14_gram25_right 0 0 8 10 (-83340118632012) true = box12076_14_gram29_right := by decide +kernel

private theorem box12076_14_gram30_run : box12076_14_gram29_left.bind (run row12076Orientation.signs 0 0x0) = box12076_14_gram29_left :=
  run_from_zero row12076Orientation.signs 0 box12076_14_gram29_left

private def box12076_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram29_left 0 0 6 10 (-39693053882930) false).map Grid.toRows)
private def box12076_14_gram30_left : Option (Grid 12) := box12076_14_gram30_leftRows.map Grid.ofRows
private theorem box12076_14_gram30_left_eq : splitChild? row12076Orientation.signs box12076_14_gram29_left 0 0 6 10 (-39693053882930) false = box12076_14_gram30_left := by decide +kernel

private def box12076_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram29_left 0 0 6 10 (-39693053882930) true).map Grid.toRows)
private def box12076_14_gram30_right : Option (Grid 12) := box12076_14_gram30_rightRows.map Grid.ofRows
private theorem box12076_14_gram30_right_eq : splitChild? row12076Orientation.signs box12076_14_gram29_left 0 0 6 10 (-39693053882930) true = box12076_14_gram30_right := by decide +kernel

private def box12076_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram30_left.bind (run row12076Orientation.signs 12 0x61746172647174a672a6a28561a4726376ba64a982a6a986))).map Grid.toRows)
private def box12076_14_gram31_run0 : Option (Grid 12) := box12076_14_gram31_run0Rows.map Grid.ofRows
private theorem box12076_14_gram31_run0_eq : (box12076_14_gram30_left.bind (run row12076Orientation.signs 12 0x61746172647174a672a6a28561a4726376ba64a982a6a986)) = box12076_14_gram31_run0 := by decide +kernel

private theorem box12076_14_gram31_run : box12076_14_gram30_left.bind (run row12076Orientation.signs 12 0x61746172647174a672a6a28561a4726376ba64a982a6a986) = box12076_14_gram31_run0 :=
  box12076_14_gram31_run0_eq

def box12076_14_gram31 : Tree 12 := .close 12 0x61746172647174a672a6a28561a4726376ba64a982a6a986
private theorem box12076_14_gram31_checked : box12076_14_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram31_run (by decide +kernel)

private def box12076_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram30_right.bind (run row12076Orientation.signs 10 0x647161a961a791a6a16461a4617376ba64a9a986))).map Grid.toRows)
private def box12076_14_gram32_run0 : Option (Grid 12) := box12076_14_gram32_run0Rows.map Grid.ofRows
private theorem box12076_14_gram32_run0_eq : (box12076_14_gram30_right.bind (run row12076Orientation.signs 10 0x647161a961a791a6a16461a4617376ba64a9a986)) = box12076_14_gram32_run0 := by decide +kernel

private theorem box12076_14_gram32_run : box12076_14_gram30_right.bind (run row12076Orientation.signs 10 0x647161a961a791a6a16461a4617376ba64a9a986) = box12076_14_gram32_run0 :=
  box12076_14_gram32_run0_eq

def box12076_14_gram32 : Tree 12 := .close 10 0x647161a961a791a6a16461a4617376ba64a9a986
private theorem box12076_14_gram32_checked : box12076_14_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram32_run (by decide +kernel)

def box12076_14_gram30 : Tree 12 := .split 0 0x0 6 10 (-39693053882930) box12076_14_gram31 box12076_14_gram32
private theorem box12076_14_gram30_checked : box12076_14_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram30_run box12076_14_gram30_left_eq box12076_14_gram30_right_eq box12076_14_gram31_checked box12076_14_gram32_checked

private def box12076_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram29_right.bind (run row12076Orientation.signs 3 0x61a464a9a986))).map Grid.toRows)
private def box12076_14_gram33_run0 : Option (Grid 12) := box12076_14_gram33_run0Rows.map Grid.ofRows
private theorem box12076_14_gram33_run0_eq : (box12076_14_gram29_right.bind (run row12076Orientation.signs 3 0x61a464a9a986)) = box12076_14_gram33_run0 := by decide +kernel

private theorem box12076_14_gram33_run : box12076_14_gram29_right.bind (run row12076Orientation.signs 3 0x61a464a9a986) = box12076_14_gram33_run0 :=
  box12076_14_gram33_run0_eq

private def box12076_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram33_run0 0 0 6 10 (-39693053882930) false).map Grid.toRows)
private def box12076_14_gram33_left : Option (Grid 12) := box12076_14_gram33_leftRows.map Grid.ofRows
private theorem box12076_14_gram33_left_eq : splitChild? row12076Orientation.signs box12076_14_gram33_run0 0 0 6 10 (-39693053882930) false = box12076_14_gram33_left := by decide +kernel

private def box12076_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram33_run0 0 0 6 10 (-39693053882930) true).map Grid.toRows)
private def box12076_14_gram33_right : Option (Grid 12) := box12076_14_gram33_rightRows.map Grid.ofRows
private theorem box12076_14_gram33_right_eq : splitChild? row12076Orientation.signs box12076_14_gram33_run0 0 0 6 10 (-39693053882930) true = box12076_14_gram33_right := by decide +kernel

private def box12076_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram33_left.bind (run row12076Orientation.signs 9 0x61a961a791a6a17661a4a16476ba64a9a986))).map Grid.toRows)
private def box12076_14_gram34_run0 : Option (Grid 12) := box12076_14_gram34_run0Rows.map Grid.ofRows
private theorem box12076_14_gram34_run0_eq : (box12076_14_gram33_left.bind (run row12076Orientation.signs 9 0x61a961a791a6a17661a4a16476ba64a9a986)) = box12076_14_gram34_run0 := by decide +kernel

private theorem box12076_14_gram34_run : box12076_14_gram33_left.bind (run row12076Orientation.signs 9 0x61a961a791a6a17661a4a16476ba64a9a986) = box12076_14_gram34_run0 :=
  box12076_14_gram34_run0_eq

def box12076_14_gram34 : Tree 12 := .close 9 0x61a961a791a6a17661a4a16476ba64a9a986
private theorem box12076_14_gram34_checked : box12076_14_gram34.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram34_run (by decide +kernel)

private def box12076_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram33_right.bind (run row12076Orientation.signs 13 0x61a761949174a164617397ba76ba74bab4a964a9b9a6b4a6a986))).map Grid.toRows)
private def box12076_14_gram35_run0 : Option (Grid 12) := box12076_14_gram35_run0Rows.map Grid.ofRows
private theorem box12076_14_gram35_run0_eq : (box12076_14_gram33_right.bind (run row12076Orientation.signs 13 0x61a761949174a164617397ba76ba74bab4a964a9b9a6b4a6a986)) = box12076_14_gram35_run0 := by decide +kernel

private theorem box12076_14_gram35_run : box12076_14_gram33_right.bind (run row12076Orientation.signs 13 0x61a761949174a164617397ba76ba74bab4a964a9b9a6b4a6a986) = box12076_14_gram35_run0 :=
  box12076_14_gram35_run0_eq

def box12076_14_gram35 : Tree 12 := .close 13 0x61a761949174a164617397ba76ba74bab4a964a9b9a6b4a6a986
private theorem box12076_14_gram35_checked : box12076_14_gram35.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram35_run (by decide +kernel)

def box12076_14_gram33 : Tree 12 := .split 3 0x61a464a9a986 6 10 (-39693053882930) box12076_14_gram34 box12076_14_gram35
private theorem box12076_14_gram33_checked : box12076_14_gram33.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram33_run box12076_14_gram33_left_eq box12076_14_gram33_right_eq box12076_14_gram34_checked box12076_14_gram35_checked

def box12076_14_gram29 : Tree 12 := .split 0 0x0 8 10 (-83340118632012) box12076_14_gram30 box12076_14_gram33
private theorem box12076_14_gram29_checked : box12076_14_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram29_run box12076_14_gram29_left_eq box12076_14_gram29_right_eq box12076_14_gram30_checked box12076_14_gram33_checked

def box12076_14_gram25 : Tree 12 := .split 0 0x0 6 10 (-50607745507150) box12076_14_gram26 box12076_14_gram29
private theorem box12076_14_gram25_checked : box12076_14_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12076_14_gram25_run box12076_14_gram25_left_eq box12076_14_gram25_right_eq box12076_14_gram26_checked box12076_14_gram29_checked

private def box12076_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram24_right.bind (run row12076Orientation.signs 2 0x87baa085))).map Grid.toRows)
private def box12076_14_gram36_run0 : Option (Grid 12) := box12076_14_gram36_run0Rows.map Grid.ofRows
private theorem box12076_14_gram36_run0_eq : (box12076_14_gram24_right.bind (run row12076Orientation.signs 2 0x87baa085)) = box12076_14_gram36_run0 := by decide +kernel

private theorem box12076_14_gram36_run : box12076_14_gram24_right.bind (run row12076Orientation.signs 2 0x87baa085) = box12076_14_gram36_run0 :=
  box12076_14_gram36_run0_eq

private def box12076_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram36_run0 0 0 6 10 (-50607745507150) false).map Grid.toRows)
private def box12076_14_gram36_left : Option (Grid 12) := box12076_14_gram36_leftRows.map Grid.ofRows
private theorem box12076_14_gram36_left_eq : splitChild? row12076Orientation.signs box12076_14_gram36_run0 0 0 6 10 (-50607745507150) false = box12076_14_gram36_left := by decide +kernel

private def box12076_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram36_run0 0 0 6 10 (-50607745507150) true).map Grid.toRows)
private def box12076_14_gram36_right : Option (Grid 12) := box12076_14_gram36_rightRows.map Grid.ofRows
private theorem box12076_14_gram36_right_eq : splitChild? row12076Orientation.signs box12076_14_gram36_run0 0 0 6 10 (-50607745507150) true = box12076_14_gram36_right := by decide +kernel

private def box12076_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram36_left.bind (run row12076Orientation.signs 22 0x612061a7219791a461a460a4a194a07470649172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_14_gram37_run0 : Option (Grid 12) := box12076_14_gram37_run0Rows.map Grid.ofRows
private theorem box12076_14_gram37_run0_eq : (box12076_14_gram36_left.bind (run row12076Orientation.signs 22 0x612061a7219791a461a460a4a194a07470649172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986)) = box12076_14_gram37_run0 := by decide +kernel

private theorem box12076_14_gram37_run : box12076_14_gram36_left.bind (run row12076Orientation.signs 22 0x612061a7219791a461a460a4a194a07470649172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986) = box12076_14_gram37_run0 :=
  box12076_14_gram37_run0_eq

def box12076_14_gram37 : Tree 12 := .close 22 0x612061a7219791a461a460a4a194a07470649172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986
private theorem box12076_14_gram37_checked : box12076_14_gram37.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram37_run (by decide +kernel)

private def box12076_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram36_right.bind (run row12076Orientation.signs 9 0x729597baa96464a975a891a4b9a687a6a986))).map Grid.toRows)
private def box12076_14_gram38_run0 : Option (Grid 12) := box12076_14_gram38_run0Rows.map Grid.ofRows
private theorem box12076_14_gram38_run0_eq : (box12076_14_gram36_right.bind (run row12076Orientation.signs 9 0x729597baa96464a975a891a4b9a687a6a986)) = box12076_14_gram38_run0 := by decide +kernel

private theorem box12076_14_gram38_run : box12076_14_gram36_right.bind (run row12076Orientation.signs 9 0x729597baa96464a975a891a4b9a687a6a986) = box12076_14_gram38_run0 :=
  box12076_14_gram38_run0_eq

private def box12076_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram38_run0 0 0 8 10 (-46965614383144) false).map Grid.toRows)
private def box12076_14_gram38_left : Option (Grid 12) := box12076_14_gram38_leftRows.map Grid.ofRows
private theorem box12076_14_gram38_left_eq : splitChild? row12076Orientation.signs box12076_14_gram38_run0 0 0 8 10 (-46965614383144) false = box12076_14_gram38_left := by decide +kernel

private def box12076_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_14_gram38_run0 0 0 8 10 (-46965614383144) true).map Grid.toRows)
private def box12076_14_gram38_right : Option (Grid 12) := box12076_14_gram38_rightRows.map Grid.ofRows
private theorem box12076_14_gram38_right_eq : splitChild? row12076Orientation.signs box12076_14_gram38_run0 0 0 8 10 (-46965614383144) true = box12076_14_gram38_right := by decide +kernel

private def box12076_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram38_left.bind (run row12076Orientation.signs 10 0x9731972193212130321021979174917297baa986))).map Grid.toRows)
private def box12076_14_gram39_run0 : Option (Grid 12) := box12076_14_gram39_run0Rows.map Grid.ofRows
private theorem box12076_14_gram39_run0_eq : (box12076_14_gram38_left.bind (run row12076Orientation.signs 10 0x9731972193212130321021979174917297baa986)) = box12076_14_gram39_run0 := by decide +kernel

private theorem box12076_14_gram39_run : box12076_14_gram38_left.bind (run row12076Orientation.signs 10 0x9731972193212130321021979174917297baa986) = box12076_14_gram39_run0 :=
  box12076_14_gram39_run0_eq

def box12076_14_gram39 : Tree 12 := .close 10 0x9731972193212130321021979174917297baa986
private theorem box12076_14_gram39_checked : box12076_14_gram39.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box12076_14_gram39_run (by decide +kernel)

private def box12076_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_14_gram38_right.bind (run row12076Orientation.signs 10 0x61a76197a19461949174917297ba76a8b9a6a986))).map Grid.toRows)
private def box12076_14_gram40_run0 : Option (Grid 12) := box12076_14_gram40_run0Rows.map Grid.ofRows
private theorem box12076_14_gram40_run0_eq : (box12076_14_gram38_right.bind (run row12076Orientation.signs 10 0x61a76197a19461949174917297ba76a8b9a6a986)) = box12076_14_gram40_run0 := by decide +kernel

private theorem box12076_14_gram40_run : box12076_14_gram38_right.bind (run row12076Orientation.signs 10 0x61a76197a19461949174917297ba76a8b9a6a986) = box12076_14_gram40_run0 :=
  box12076_14_gram40_run0_eq

def box12076_14_gram40 : Tree 12 := .close 10 0x61a76197a19461949174917297ba76a8b9a6a986
private theorem box12076_14_gram40_checked : box12076_14_gram40.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box12076_14_gram40_run (by decide +kernel)

def box12076_14_gram38 : Tree 12 := .split 9 0x729597baa96464a975a891a4b9a687a6a986 8 10 (-46965614383144) box12076_14_gram39 box12076_14_gram40
private theorem box12076_14_gram38_checked : box12076_14_gram38.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram38_run box12076_14_gram38_left_eq box12076_14_gram38_right_eq box12076_14_gram39_checked box12076_14_gram40_checked

def box12076_14_gram36 : Tree 12 := .split 2 0x87baa085 6 10 (-50607745507150) box12076_14_gram37 box12076_14_gram38
private theorem box12076_14_gram36_checked : box12076_14_gram36.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram36_run box12076_14_gram36_left_eq box12076_14_gram36_right_eq box12076_14_gram37_checked box12076_14_gram38_checked

def box12076_14_gram24 : Tree 12 := .split 0 0x0 8 10 (-65152866507578) box12076_14_gram25 box12076_14_gram36
private theorem box12076_14_gram24_checked : box12076_14_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram24_run box12076_14_gram24_left_eq box12076_14_gram24_right_eq box12076_14_gram25_checked box12076_14_gram36_checked

def box12076_14_gram16 : Tree 12 := .split 0 0x0 6 10 (-72437128755589) box12076_14_gram17 box12076_14_gram24
private theorem box12076_14_gram16_checked : box12076_14_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram16_run box12076_14_gram16_left_eq box12076_14_gram16_right_eq box12076_14_gram17_checked box12076_14_gram24_checked

def box12076_14_gram2 : Tree 12 := .split 0 0x0 8 10 (-101527370756446) box12076_14_gram3 box12076_14_gram16
private theorem box12076_14_gram2_checked : box12076_14_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_14_gram2_run box12076_14_gram2_left_eq box12076_14_gram2_right_eq box12076_14_gram3_checked box12076_14_gram16_checked

def box12076_14_gram0 : Tree 12 := .split 9 0xa3b7b3a76130213060323260a17472636032 6 10 (-116095895252468) box12076_14_gram1 box12076_14_gram2
private theorem box12076_14_gram0_checked : box12076_14_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_14_start = true :=
  Tree.checkToFrom_split_eq box12076_14_gram0_run box12076_14_gram0_left_eq box12076_14_gram0_right_eq box12076_14_gram1_checked box12076_14_gram2_checked

def box12076_14 : CoherenceTree 12 := .box box12076_14_gram0

theorem box12076_14_checked : box12076_14.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12076_14_gram0)
    box12076_14_start_eq box12076_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
