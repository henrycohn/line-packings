module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12076_7_start : Option (Grid 12) := box12076_7_startRows.map Grid.ofRows
private theorem box12076_7_start_eq : (some (angleStart row12076Pattern row12076Cuts (206373934487043, 206743370393976))) = box12076_7_start := by decide +kernel

private def box12076_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_start.bind (run row12076Orientation.signs 12 0xa3b7b3a761302130a3b7b3a760323260a3b7b3a760327263))).map Grid.toRows)
private def box12076_7_gram0_run0 : Option (Grid 12) := box12076_7_gram0_run0Rows.map Grid.ofRows
private theorem box12076_7_gram0_run0_eq : (box12076_7_start.bind (run row12076Orientation.signs 12 0xa3b7b3a761302130a3b7b3a760323260a3b7b3a760327263)) = box12076_7_gram0_run0 := by decide +kernel

private theorem box12076_7_gram0_run : box12076_7_start.bind (run row12076Orientation.signs 12 0xa3b7b3a761302130a3b7b3a760323260a3b7b3a760327263) = box12076_7_gram0_run0 :=
  box12076_7_gram0_run0_eq

private def box12076_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram0_run0 0 0 6 10 (-113944985933378) false).map Grid.toRows)
private def box12076_7_gram0_left : Option (Grid 12) := box12076_7_gram0_leftRows.map Grid.ofRows
private theorem box12076_7_gram0_left_eq : splitChild? row12076Orientation.signs box12076_7_gram0_run0 0 0 6 10 (-113944985933378) false = box12076_7_gram0_left := by decide +kernel

private def box12076_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram0_run0 0 0 6 10 (-113944985933378) true).map Grid.toRows)
private def box12076_7_gram0_right : Option (Grid 12) := box12076_7_gram0_rightRows.map Grid.ofRows
private theorem box12076_7_gram0_right_eq : splitChild? row12076Orientation.signs box12076_7_gram0_run0 0 0 6 10 (-113944985933378) true = box12076_7_gram0_right := by decide +kernel

private def box12076_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba))).map Grid.toRows)
private def box12076_7_gram1_run0 : Option (Grid 12) := box12076_7_gram1_run0Rows.map Grid.ofRows
private theorem box12076_7_gram1_run0_eq : (box12076_7_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba)) = box12076_7_gram1_run0 := by decide +kernel

private theorem box12076_7_gram1_run : box12076_7_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba) = box12076_7_gram1_run0 :=
  box12076_7_gram1_run0_eq

def box12076_7_gram1 : Tree 12 := .close 5 0xa7b6a6b776baa6b776ba
private theorem box12076_7_gram1_checked : box12076_7_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram1_run (by decide +kernel)

private theorem box12076_7_gram2_run : box12076_7_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram0_right

private def box12076_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram0_right 0 0 8 10 (-103216913075589) false).map Grid.toRows)
private def box12076_7_gram2_left : Option (Grid 12) := box12076_7_gram2_leftRows.map Grid.ofRows
private theorem box12076_7_gram2_left_eq : splitChild? row12076Orientation.signs box12076_7_gram0_right 0 0 8 10 (-103216913075589) false = box12076_7_gram2_left := by decide +kernel

private def box12076_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram0_right 0 0 8 10 (-103216913075589) true).map Grid.toRows)
private def box12076_7_gram2_right : Option (Grid 12) := box12076_7_gram2_rightRows.map Grid.ofRows
private theorem box12076_7_gram2_right_eq : splitChild? row12076Orientation.signs box12076_7_gram0_right 0 0 8 10 (-103216913075589) true = box12076_7_gram2_right := by decide +kernel

private theorem box12076_7_gram3_run : box12076_7_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram2_left

private def box12076_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram2_left 0 0 6 10 (-67545793703079) false).map Grid.toRows)
private def box12076_7_gram3_left : Option (Grid 12) := box12076_7_gram3_leftRows.map Grid.ofRows
private theorem box12076_7_gram3_left_eq : splitChild? row12076Orientation.signs box12076_7_gram2_left 0 0 6 10 (-67545793703079) false = box12076_7_gram3_left := by decide +kernel

private def box12076_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram2_left 0 0 6 10 (-67545793703079) true).map Grid.toRows)
private def box12076_7_gram3_right : Option (Grid 12) := box12076_7_gram3_rightRows.map Grid.ofRows
private theorem box12076_7_gram3_right_eq : splitChild? row12076Orientation.signs box12076_7_gram2_left 0 0 6 10 (-67545793703079) true = box12076_7_gram3_right := by decide +kernel

private def box12076_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_7_gram4_run0 : Option (Grid 12) := box12076_7_gram4_run0Rows.map Grid.ofRows
private theorem box12076_7_gram4_run0_eq : (box12076_7_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_7_gram4_run0 := by decide +kernel

private theorem box12076_7_gram4_run : box12076_7_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_7_gram4_run0 :=
  box12076_7_gram4_run0_eq

def box12076_7_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_7_gram4_checked : box12076_7_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram4_run (by decide +kernel)

private def box12076_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram3_right.bind (run row12076Orientation.signs 3 0x76ba82a6a896))).map Grid.toRows)
private def box12076_7_gram5_run0 : Option (Grid 12) := box12076_7_gram5_run0Rows.map Grid.ofRows
private theorem box12076_7_gram5_run0_eq : (box12076_7_gram3_right.bind (run row12076Orientation.signs 3 0x76ba82a6a896)) = box12076_7_gram5_run0 := by decide +kernel

private theorem box12076_7_gram5_run : box12076_7_gram3_right.bind (run row12076Orientation.signs 3 0x76ba82a6a896) = box12076_7_gram5_run0 :=
  box12076_7_gram5_run0_eq

private def box12076_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram5_run0 0 0 8 10 (-136964902158789) false).map Grid.toRows)
private def box12076_7_gram5_left : Option (Grid 12) := box12076_7_gram5_leftRows.map Grid.ofRows
private theorem box12076_7_gram5_left_eq : splitChild? row12076Orientation.signs box12076_7_gram5_run0 0 0 8 10 (-136964902158789) false = box12076_7_gram5_left := by decide +kernel

private def box12076_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram5_run0 0 0 8 10 (-136964902158789) true).map Grid.toRows)
private def box12076_7_gram5_right : Option (Grid 12) := box12076_7_gram5_rightRows.map Grid.ofRows
private theorem box12076_7_gram5_right_eq : splitChild? row12076Orientation.signs box12076_7_gram5_run0 0 0 8 10 (-136964902158789) true = box12076_7_gram5_right := by decide +kernel

private def box12076_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram5_left.bind (run row12076Orientation.signs 32 0x764164316130632076ba43ba63a864986098a3b7b3a732a690a6a896a986a386a086a2856194607476a3a683a07391a29082603290414031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a285))).map Grid.toRows)
private def box12076_7_gram6_run0 : Option (Grid 12) := box12076_7_gram6_run0Rows.map Grid.ofRows
private theorem box12076_7_gram6_run0_eq : (box12076_7_gram5_left.bind (run row12076Orientation.signs 32 0x764164316130632076ba43ba63a864986098a3b7b3a732a690a6a896a986a386a086a2856194607476a3a683a07391a29082603290414031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a285)) = box12076_7_gram6_run0 := by decide +kernel

private def box12076_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram6_run0.bind (run row12076Orientation.signs 12 0x764164316130632076ba43ba63a864986098a3b7b3a732a6))).map Grid.toRows)
private def box12076_7_gram6_run32 : Option (Grid 12) := box12076_7_gram6_run32Rows.map Grid.ofRows
private theorem box12076_7_gram6_run32_eq : (box12076_7_gram6_run0.bind (run row12076Orientation.signs 12 0x764164316130632076ba43ba63a864986098a3b7b3a732a6)) = box12076_7_gram6_run32 := by decide +kernel

private theorem box12076_7_gram6_run : box12076_7_gram5_left.bind (run row12076Orientation.signs 44 0x764164316130632076ba43ba63a864986098a3b7b3a732a690a6a896a986a386a086a2856194607476a3a683a07391a29082603290414031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a285) = box12076_7_gram6_run32 :=
  run_from_eq row12076Orientation.signs 32 12 0x764164316130632076ba43ba63a864986098a3b7b3a732a690a6a896a986a386a086a2856194607476a3a683a07391a29082603290414031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a285 box12076_7_gram6_run0_eq (box12076_7_gram6_run32_eq)

def box12076_7_gram6 : Tree 12 := .close 44 0x764164316130632076ba43ba63a864986098a3b7b3a732a690a6a896a986a386a086a2856194607476a3a683a07391a29082603290414031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a582a5a285
private theorem box12076_7_gram6_checked : box12076_7_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram6_run (by decide +kernel)

private theorem box12076_7_gram7_run : box12076_7_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram5_right

private def box12076_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram5_right 0 0 6 10 (-44346197587930) false).map Grid.toRows)
private def box12076_7_gram7_left : Option (Grid 12) := box12076_7_gram7_leftRows.map Grid.ofRows
private theorem box12076_7_gram7_left_eq : splitChild? row12076Orientation.signs box12076_7_gram5_right 0 0 6 10 (-44346197587930) false = box12076_7_gram7_left := by decide +kernel

private def box12076_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram5_right 0 0 6 10 (-44346197587930) true).map Grid.toRows)
private def box12076_7_gram7_right : Option (Grid 12) := box12076_7_gram7_rightRows.map Grid.ofRows
private theorem box12076_7_gram7_right_eq : splitChild? row12076Orientation.signs box12076_7_gram5_right 0 0 6 10 (-44346197587930) true = box12076_7_gram7_right := by decide +kernel

private def box12076_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram7_left.bind (run row12076Orientation.signs 8 0x63baa3b7b3a7b3a6a376a67376baa386))).map Grid.toRows)
private def box12076_7_gram8_run0 : Option (Grid 12) := box12076_7_gram8_run0Rows.map Grid.ofRows
private theorem box12076_7_gram8_run0_eq : (box12076_7_gram7_left.bind (run row12076Orientation.signs 8 0x63baa3b7b3a7b3a6a376a67376baa386)) = box12076_7_gram8_run0 := by decide +kernel

private theorem box12076_7_gram8_run : box12076_7_gram7_left.bind (run row12076Orientation.signs 8 0x63baa3b7b3a7b3a6a376a67376baa386) = box12076_7_gram8_run0 :=
  box12076_7_gram8_run0_eq

def box12076_7_gram8 : Tree 12 := .close 8 0x63baa3b7b3a7b3a6a376a67376baa386
private theorem box12076_7_gram8_checked : box12076_7_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram8_run (by decide +kernel)

private def box12076_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram7_right.bind (run row12076Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12076_7_gram9_run0 : Option (Grid 12) := box12076_7_gram9_run0Rows.map Grid.ofRows
private theorem box12076_7_gram9_run0_eq : (box12076_7_gram7_right.bind (run row12076Orientation.signs 1 0xa285)) = box12076_7_gram9_run0 := by decide +kernel

private theorem box12076_7_gram9_run : box12076_7_gram7_right.bind (run row12076Orientation.signs 1 0xa285) = box12076_7_gram9_run0 :=
  box12076_7_gram9_run0_eq

private def box12076_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram9_run0 0 0 8 10 (-120090907617189) false).map Grid.toRows)
private def box12076_7_gram9_left : Option (Grid 12) := box12076_7_gram9_leftRows.map Grid.ofRows
private theorem box12076_7_gram9_left_eq : splitChild? row12076Orientation.signs box12076_7_gram9_run0 0 0 8 10 (-120090907617189) false = box12076_7_gram9_left := by decide +kernel

private def box12076_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram9_run0 0 0 8 10 (-120090907617189) true).map Grid.toRows)
private def box12076_7_gram9_right : Option (Grid 12) := box12076_7_gram9_rightRows.map Grid.ofRows
private theorem box12076_7_gram9_right_eq : splitChild? row12076Orientation.signs box12076_7_gram9_run0 0 0 8 10 (-120090907617189) true = box12076_7_gram9_right := by decide +kernel

private def box12076_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram9_left.bind (run row12076Orientation.signs 18 0x312021a932a691a4a19491a2a1922130a3b7b3a792a632a6a285a3b7b3a782a6a986a386))).map Grid.toRows)
private def box12076_7_gram10_run0 : Option (Grid 12) := box12076_7_gram10_run0Rows.map Grid.ofRows
private theorem box12076_7_gram10_run0_eq : (box12076_7_gram9_left.bind (run row12076Orientation.signs 18 0x312021a932a691a4a19491a2a1922130a3b7b3a792a632a6a285a3b7b3a782a6a986a386)) = box12076_7_gram10_run0 := by decide +kernel

private theorem box12076_7_gram10_run : box12076_7_gram9_left.bind (run row12076Orientation.signs 18 0x312021a932a691a4a19491a2a1922130a3b7b3a792a632a6a285a3b7b3a782a6a986a386) = box12076_7_gram10_run0 :=
  box12076_7_gram10_run0_eq

def box12076_7_gram10 : Tree 12 := .close 18 0x312021a932a691a4a19491a2a1922130a3b7b3a792a632a6a285a3b7b3a782a6a986a386
private theorem box12076_7_gram10_checked : box12076_7_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram10_run (by decide +kernel)

private def box12076_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram9_right.bind (run row12076Orientation.signs 2 0x75a887ba))).map Grid.toRows)
private def box12076_7_gram11_run0 : Option (Grid 12) := box12076_7_gram11_run0Rows.map Grid.ofRows
private theorem box12076_7_gram11_run0_eq : (box12076_7_gram9_right.bind (run row12076Orientation.signs 2 0x75a887ba)) = box12076_7_gram11_run0 := by decide +kernel

private theorem box12076_7_gram11_run : box12076_7_gram9_right.bind (run row12076Orientation.signs 2 0x75a887ba) = box12076_7_gram11_run0 :=
  box12076_7_gram11_run0_eq

private def box12076_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram11_run0 0 0 6 10 (-32746399530355) false).map Grid.toRows)
private def box12076_7_gram11_left : Option (Grid 12) := box12076_7_gram11_leftRows.map Grid.ofRows
private theorem box12076_7_gram11_left_eq : splitChild? row12076Orientation.signs box12076_7_gram11_run0 0 0 6 10 (-32746399530355) false = box12076_7_gram11_left := by decide +kernel

private def box12076_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram11_run0 0 0 6 10 (-32746399530355) true).map Grid.toRows)
private def box12076_7_gram11_right : Option (Grid 12) := box12076_7_gram11_rightRows.map Grid.ofRows
private theorem box12076_7_gram11_right_eq : splitChild? row12076Orientation.signs box12076_7_gram11_run0 0 0 6 10 (-32746399530355) true = box12076_7_gram11_right := by decide +kernel

private def box12076_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram11_left.bind (run row12076Orientation.signs 16 0x3210219797a692a672a632a6a376a2859174978397ba76bab9a693a682a6a986))).map Grid.toRows)
private def box12076_7_gram12_run0 : Option (Grid 12) := box12076_7_gram12_run0Rows.map Grid.ofRows
private theorem box12076_7_gram12_run0_eq : (box12076_7_gram11_left.bind (run row12076Orientation.signs 16 0x3210219797a692a672a632a6a376a2859174978397ba76bab9a693a682a6a986)) = box12076_7_gram12_run0 := by decide +kernel

private theorem box12076_7_gram12_run : box12076_7_gram11_left.bind (run row12076Orientation.signs 16 0x3210219797a692a672a632a6a376a2859174978397ba76bab9a693a682a6a986) = box12076_7_gram12_run0 :=
  box12076_7_gram12_run0_eq

def box12076_7_gram12 : Tree 12 := .close 16 0x3210219797a692a672a632a6a376a2859174978397ba76bab9a693a682a6a986
private theorem box12076_7_gram12_checked : box12076_7_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram12_run (by decide +kernel)

private def box12076_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram11_right.bind (run row12076Orientation.signs 23 0x21a992a6a176a28561a4a1949174917221303210219797a692a682a672a67295a28597ba76ba64a9b9a682a6a986))).map Grid.toRows)
private def box12076_7_gram13_run0 : Option (Grid 12) := box12076_7_gram13_run0Rows.map Grid.ofRows
private theorem box12076_7_gram13_run0_eq : (box12076_7_gram11_right.bind (run row12076Orientation.signs 23 0x21a992a6a176a28561a4a1949174917221303210219797a692a682a672a67295a28597ba76ba64a9b9a682a6a986)) = box12076_7_gram13_run0 := by decide +kernel

private theorem box12076_7_gram13_run : box12076_7_gram11_right.bind (run row12076Orientation.signs 23 0x21a992a6a176a28561a4a1949174917221303210219797a692a682a672a67295a28597ba76ba64a9b9a682a6a986) = box12076_7_gram13_run0 :=
  box12076_7_gram13_run0_eq

def box12076_7_gram13 : Tree 12 := .close 23 0x21a992a6a176a28561a4a1949174917221303210219797a692a682a672a67295a28597ba76ba64a9b9a682a6a986
private theorem box12076_7_gram13_checked : box12076_7_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram13_run (by decide +kernel)

def box12076_7_gram11 : Tree 12 := .split 2 0x75a887ba 6 10 (-32746399530355) box12076_7_gram12 box12076_7_gram13
private theorem box12076_7_gram11_checked : box12076_7_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram11_run box12076_7_gram11_left_eq box12076_7_gram11_right_eq box12076_7_gram12_checked box12076_7_gram13_checked

def box12076_7_gram9 : Tree 12 := .split 1 0xa285 8 10 (-120090907617189) box12076_7_gram10 box12076_7_gram11
private theorem box12076_7_gram9_checked : box12076_7_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram9_run box12076_7_gram9_left_eq box12076_7_gram9_right_eq box12076_7_gram10_checked box12076_7_gram11_checked

def box12076_7_gram7 : Tree 12 := .split 0 0x0 6 10 (-44346197587930) box12076_7_gram8 box12076_7_gram9
private theorem box12076_7_gram7_checked : box12076_7_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram7_run box12076_7_gram7_left_eq box12076_7_gram7_right_eq box12076_7_gram8_checked box12076_7_gram9_checked

def box12076_7_gram5 : Tree 12 := .split 3 0x76ba82a6a896 8 10 (-136964902158789) box12076_7_gram6 box12076_7_gram7
private theorem box12076_7_gram5_checked : box12076_7_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram5_run box12076_7_gram5_left_eq box12076_7_gram5_right_eq box12076_7_gram6_checked box12076_7_gram7_checked

def box12076_7_gram3 : Tree 12 := .split 0 0x0 6 10 (-67545793703079) box12076_7_gram4 box12076_7_gram5
private theorem box12076_7_gram3_checked : box12076_7_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_7_gram3_run box12076_7_gram3_left_eq box12076_7_gram3_right_eq box12076_7_gram4_checked box12076_7_gram5_checked

private theorem box12076_7_gram14_run : box12076_7_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram2_right

private def box12076_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram2_right 0 0 6 10 (-67545793703079) false).map Grid.toRows)
private def box12076_7_gram14_left : Option (Grid 12) := box12076_7_gram14_leftRows.map Grid.ofRows
private theorem box12076_7_gram14_left_eq : splitChild? row12076Orientation.signs box12076_7_gram2_right 0 0 6 10 (-67545793703079) false = box12076_7_gram14_left := by decide +kernel

private def box12076_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram2_right 0 0 6 10 (-67545793703079) true).map Grid.toRows)
private def box12076_7_gram14_right : Option (Grid 12) := box12076_7_gram14_rightRows.map Grid.ofRows
private theorem box12076_7_gram14_right_eq : splitChild? row12076Orientation.signs box12076_7_gram2_right 0 0 6 10 (-67545793703079) true = box12076_7_gram14_right := by decide +kernel

private def box12076_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram14_left.bind (run row12076Orientation.signs 3 0xa376437676ba))).map Grid.toRows)
private def box12076_7_gram15_run0 : Option (Grid 12) := box12076_7_gram15_run0Rows.map Grid.ofRows
private theorem box12076_7_gram15_run0_eq : (box12076_7_gram14_left.bind (run row12076Orientation.signs 3 0xa376437676ba)) = box12076_7_gram15_run0 := by decide +kernel

private theorem box12076_7_gram15_run : box12076_7_gram14_left.bind (run row12076Orientation.signs 3 0xa376437676ba) = box12076_7_gram15_run0 :=
  box12076_7_gram15_run0_eq

private def box12076_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram15_run0 0 0 8 10 (-62181757274185) false).map Grid.toRows)
private def box12076_7_gram15_left : Option (Grid 12) := box12076_7_gram15_leftRows.map Grid.ofRows
private theorem box12076_7_gram15_left_eq : splitChild? row12076Orientation.signs box12076_7_gram15_run0 0 0 8 10 (-62181757274185) false = box12076_7_gram15_left := by decide +kernel

private def box12076_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram15_run0 0 0 8 10 (-62181757274185) true).map Grid.toRows)
private def box12076_7_gram15_right : Option (Grid 12) := box12076_7_gram15_rightRows.map Grid.ofRows
private theorem box12076_7_gram15_right_eq : splitChild? row12076Orientation.signs box12076_7_gram15_run0 0 0 8 10 (-62181757274185) true = box12076_7_gram15_right := by decide +kernel

private theorem box12076_7_gram16_run : box12076_7_gram15_left.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram15_left :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram15_left

private def box12076_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram15_left 0 0 6 10 (-90745389818229) false).map Grid.toRows)
private def box12076_7_gram16_left : Option (Grid 12) := box12076_7_gram16_leftRows.map Grid.ofRows
private theorem box12076_7_gram16_left_eq : splitChild? row12076Orientation.signs box12076_7_gram15_left 0 0 6 10 (-90745389818229) false = box12076_7_gram16_left := by decide +kernel

private def box12076_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram15_left 0 0 6 10 (-90745389818229) true).map Grid.toRows)
private def box12076_7_gram16_right : Option (Grid 12) := box12076_7_gram16_rightRows.map Grid.ofRows
private theorem box12076_7_gram16_right_eq : splitChild? row12076Orientation.signs box12076_7_gram15_left 0 0 6 10 (-90745389818229) true = box12076_7_gram16_right := by decide +kernel

private def box12076_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram16_left.bind (run row12076Orientation.signs 5 0x63baa3b7b3a7b3a6a386))).map Grid.toRows)
private def box12076_7_gram17_run0 : Option (Grid 12) := box12076_7_gram17_run0Rows.map Grid.ofRows
private theorem box12076_7_gram17_run0_eq : (box12076_7_gram16_left.bind (run row12076Orientation.signs 5 0x63baa3b7b3a7b3a6a386)) = box12076_7_gram17_run0 := by decide +kernel

private theorem box12076_7_gram17_run : box12076_7_gram16_left.bind (run row12076Orientation.signs 5 0x63baa3b7b3a7b3a6a386) = box12076_7_gram17_run0 :=
  box12076_7_gram17_run0_eq

def box12076_7_gram17 : Tree 12 := .close 5 0x63baa3b7b3a7b3a6a386
private theorem box12076_7_gram17_checked : box12076_7_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram17_run (by decide +kernel)

private def box12076_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram16_right.bind (run row12076Orientation.signs 19 0x972121303210219791749783876363a897a687a693a672a6a37687a376ba97b6b9a6a986a376))).map Grid.toRows)
private def box12076_7_gram18_run0 : Option (Grid 12) := box12076_7_gram18_run0Rows.map Grid.ofRows
private theorem box12076_7_gram18_run0_eq : (box12076_7_gram16_right.bind (run row12076Orientation.signs 19 0x972121303210219791749783876363a897a687a693a672a6a37687a376ba97b6b9a6a986a376)) = box12076_7_gram18_run0 := by decide +kernel

private theorem box12076_7_gram18_run : box12076_7_gram16_right.bind (run row12076Orientation.signs 19 0x972121303210219791749783876363a897a687a693a672a6a37687a376ba97b6b9a6a986a376) = box12076_7_gram18_run0 :=
  box12076_7_gram18_run0_eq

def box12076_7_gram18 : Tree 12 := .close 19 0x972121303210219791749783876363a897a687a693a672a6a37687a376ba97b6b9a6a986a376
private theorem box12076_7_gram18_checked : box12076_7_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram18_run (by decide +kernel)

def box12076_7_gram16 : Tree 12 := .split 0 0x0 6 10 (-90745389818229) box12076_7_gram17 box12076_7_gram18
private theorem box12076_7_gram16_checked : box12076_7_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12076_7_gram16_run box12076_7_gram16_left_eq box12076_7_gram16_right_eq box12076_7_gram17_checked box12076_7_gram18_checked

private def box12076_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram15_right.bind (run row12076Orientation.signs 13 0x40314310403143104031431075a84031431087baa08587a34031))).map Grid.toRows)
private def box12076_7_gram19_run0 : Option (Grid 12) := box12076_7_gram19_run0Rows.map Grid.ofRows
private theorem box12076_7_gram19_run0_eq : (box12076_7_gram15_right.bind (run row12076Orientation.signs 13 0x40314310403143104031431075a84031431087baa08587a34031)) = box12076_7_gram19_run0 := by decide +kernel

private theorem box12076_7_gram19_run : box12076_7_gram15_right.bind (run row12076Orientation.signs 13 0x40314310403143104031431075a84031431087baa08587a34031) = box12076_7_gram19_run0 :=
  box12076_7_gram19_run0_eq

private def box12076_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram19_run0 0 0 6 10 (-90745389818229) false).map Grid.toRows)
private def box12076_7_gram19_left : Option (Grid 12) := box12076_7_gram19_leftRows.map Grid.ofRows
private theorem box12076_7_gram19_left_eq : splitChild? row12076Orientation.signs box12076_7_gram19_run0 0 0 6 10 (-90745389818229) false = box12076_7_gram19_left := by decide +kernel

private def box12076_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram19_run0 0 0 6 10 (-90745389818229) true).map Grid.toRows)
private def box12076_7_gram19_right : Option (Grid 12) := box12076_7_gram19_rightRows.map Grid.ofRows
private theorem box12076_7_gram19_right_eq : splitChild? row12076Orientation.signs box12076_7_gram19_run0 0 0 6 10 (-90745389818229) true = box12076_7_gram19_right := by decide +kernel

private def box12076_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram19_left.bind (run row12076Orientation.signs 25 0xa176a194619491749783917261729741649797a693a672a6a37672959783917276ba64a997b6b9a697a693a672a6a986a376))).map Grid.toRows)
private def box12076_7_gram20_run0 : Option (Grid 12) := box12076_7_gram20_run0Rows.map Grid.ofRows
private theorem box12076_7_gram20_run0_eq : (box12076_7_gram19_left.bind (run row12076Orientation.signs 25 0xa176a194619491749783917261729741649797a693a672a6a37672959783917276ba64a997b6b9a697a693a672a6a986a376)) = box12076_7_gram20_run0 := by decide +kernel

private theorem box12076_7_gram20_run : box12076_7_gram19_left.bind (run row12076Orientation.signs 25 0xa176a194619491749783917261729741649797a693a672a6a37672959783917276ba64a997b6b9a697a693a672a6a986a376) = box12076_7_gram20_run0 :=
  box12076_7_gram20_run0_eq

def box12076_7_gram20 : Tree 12 := .close 25 0xa176a194619491749783917261729741649797a693a672a6a37672959783917276ba64a997b6b9a697a693a672a6a986a376
private theorem box12076_7_gram20_checked : box12076_7_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram20_run (by decide +kernel)

private def box12076_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram19_right.bind (run row12076Orientation.signs 28 0x906590a460a4a694a0645092906260326471a04140313260613065a743a6a37661a490a4a194a0746074917276ba64a997b697a672a6a986))).map Grid.toRows)
private def box12076_7_gram21_run0 : Option (Grid 12) := box12076_7_gram21_run0Rows.map Grid.ofRows
private theorem box12076_7_gram21_run0_eq : (box12076_7_gram19_right.bind (run row12076Orientation.signs 28 0x906590a460a4a694a0645092906260326471a04140313260613065a743a6a37661a490a4a194a0746074917276ba64a997b697a672a6a986)) = box12076_7_gram21_run0 := by decide +kernel

private theorem box12076_7_gram21_run : box12076_7_gram19_right.bind (run row12076Orientation.signs 28 0x906590a460a4a694a0645092906260326471a04140313260613065a743a6a37661a490a4a194a0746074917276ba64a997b697a672a6a986) = box12076_7_gram21_run0 :=
  box12076_7_gram21_run0_eq

def box12076_7_gram21 : Tree 12 := .close 28 0x906590a460a4a694a0645092906260326471a04140313260613065a743a6a37661a490a4a194a0746074917276ba64a997b697a672a6a986
private theorem box12076_7_gram21_checked : box12076_7_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram21_run (by decide +kernel)

def box12076_7_gram19 : Tree 12 := .split 13 0x40314310403143104031431075a84031431087baa08587a34031 6 10 (-90745389818229) box12076_7_gram20 box12076_7_gram21
private theorem box12076_7_gram19_checked : box12076_7_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram19_run box12076_7_gram19_left_eq box12076_7_gram19_right_eq box12076_7_gram20_checked box12076_7_gram21_checked

def box12076_7_gram15 : Tree 12 := .split 3 0xa376437676ba 8 10 (-62181757274185) box12076_7_gram16 box12076_7_gram19
private theorem box12076_7_gram15_checked : box12076_7_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12076_7_gram15_run box12076_7_gram15_left_eq box12076_7_gram15_right_eq box12076_7_gram16_checked box12076_7_gram19_checked

private theorem box12076_7_gram22_run : box12076_7_gram14_right.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram14_right :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram14_right

private def box12076_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram14_right 0 0 8 10 (-62181757274185) false).map Grid.toRows)
private def box12076_7_gram22_left : Option (Grid 12) := box12076_7_gram22_leftRows.map Grid.ofRows
private theorem box12076_7_gram22_left_eq : splitChild? row12076Orientation.signs box12076_7_gram14_right 0 0 8 10 (-62181757274185) false = box12076_7_gram22_left := by decide +kernel

private def box12076_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram14_right 0 0 8 10 (-62181757274185) true).map Grid.toRows)
private def box12076_7_gram22_right : Option (Grid 12) := box12076_7_gram22_rightRows.map Grid.ofRows
private theorem box12076_7_gram22_right_eq : splitChild? row12076Orientation.signs box12076_7_gram14_right 0 0 8 10 (-62181757274185) true = box12076_7_gram22_right := by decide +kernel

private theorem box12076_7_gram23_run : box12076_7_gram22_left.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram22_left :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram22_left

private def box12076_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram22_left 0 0 6 10 (-44346197587930) false).map Grid.toRows)
private def box12076_7_gram23_left : Option (Grid 12) := box12076_7_gram23_leftRows.map Grid.ofRows
private theorem box12076_7_gram23_left_eq : splitChild? row12076Orientation.signs box12076_7_gram22_left 0 0 6 10 (-44346197587930) false = box12076_7_gram23_left := by decide +kernel

private def box12076_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram22_left 0 0 6 10 (-44346197587930) true).map Grid.toRows)
private def box12076_7_gram23_right : Option (Grid 12) := box12076_7_gram23_rightRows.map Grid.ofRows
private theorem box12076_7_gram23_right_eq : splitChild? row12076Orientation.signs box12076_7_gram22_left 0 0 6 10 (-44346197587930) true = box12076_7_gram23_right := by decide +kernel

private def box12076_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram23_left.bind (run row12076Orientation.signs 17 0xa074607470644031431040314310403143104031a376437697ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_7_gram24_run0 : Option (Grid 12) := box12076_7_gram24_run0Rows.map Grid.ofRows
private theorem box12076_7_gram24_run0_eq : (box12076_7_gram23_left.bind (run row12076Orientation.signs 17 0xa074607470644031431040314310403143104031a376437697ba76ba64a9b9a6a986)) = box12076_7_gram24_run0 := by decide +kernel

private theorem box12076_7_gram24_run : box12076_7_gram23_left.bind (run row12076Orientation.signs 17 0xa074607470644031431040314310403143104031a376437697ba76ba64a9b9a6a986) = box12076_7_gram24_run0 :=
  box12076_7_gram24_run0_eq

private def box12076_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram24_run0 0 0 8 10 (-82699335174887) false).map Grid.toRows)
private def box12076_7_gram24_left : Option (Grid 12) := box12076_7_gram24_leftRows.map Grid.ofRows
private theorem box12076_7_gram24_left_eq : splitChild? row12076Orientation.signs box12076_7_gram24_run0 0 0 8 10 (-82699335174887) false = box12076_7_gram24_left := by decide +kernel

private def box12076_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram24_run0 0 0 8 10 (-82699335174887) true).map Grid.toRows)
private def box12076_7_gram24_right : Option (Grid 12) := box12076_7_gram24_rightRows.map Grid.ofRows
private theorem box12076_7_gram24_right_eq : splitChild? row12076Orientation.signs box12076_7_gram24_run0 0 0 8 10 (-82699335174887) true = box12076_7_gram24_right := by decide +kernel

private def box12076_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram24_left.bind (run row12076Orientation.signs 11 0x3120219772a672959174978387bab8a697a693a6a986))).map Grid.toRows)
private def box12076_7_gram25_run0 : Option (Grid 12) := box12076_7_gram25_run0Rows.map Grid.ofRows
private theorem box12076_7_gram25_run0_eq : (box12076_7_gram24_left.bind (run row12076Orientation.signs 11 0x3120219772a672959174978387bab8a697a693a6a986)) = box12076_7_gram25_run0 := by decide +kernel

private theorem box12076_7_gram25_run : box12076_7_gram24_left.bind (run row12076Orientation.signs 11 0x3120219772a672959174978387bab8a697a693a6a986) = box12076_7_gram25_run0 :=
  box12076_7_gram25_run0_eq

def box12076_7_gram25 : Tree 12 := .close 11 0x3120219772a672959174978387bab8a697a693a6a986
private theorem box12076_7_gram25_checked : box12076_7_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram25_run (by decide +kernel)

private def box12076_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram24_right.bind (run row12076Orientation.signs 11 0x64a3a64364a0431064a9a986a076a085706460323260))).map Grid.toRows)
private def box12076_7_gram26_run0 : Option (Grid 12) := box12076_7_gram26_run0Rows.map Grid.ofRows
private theorem box12076_7_gram26_run0_eq : (box12076_7_gram24_right.bind (run row12076Orientation.signs 11 0x64a3a64364a0431064a9a986a076a085706460323260)) = box12076_7_gram26_run0 := by decide +kernel

private theorem box12076_7_gram26_run : box12076_7_gram24_right.bind (run row12076Orientation.signs 11 0x64a3a64364a0431064a9a986a076a085706460323260) = box12076_7_gram26_run0 :=
  box12076_7_gram26_run0_eq

def box12076_7_gram26 : Tree 12 := .close 11 0x64a3a64364a0431064a9a986a076a085706460323260
private theorem box12076_7_gram26_checked : box12076_7_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram26_run (by decide +kernel)

def box12076_7_gram24 : Tree 12 := .split 17 0xa074607470644031431040314310403143104031a376437697ba76ba64a9b9a6a986 8 10 (-82699335174887) box12076_7_gram25 box12076_7_gram26
private theorem box12076_7_gram24_checked : box12076_7_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box12076_7_gram24_run box12076_7_gram24_left_eq box12076_7_gram24_right_eq box12076_7_gram25_checked box12076_7_gram26_checked

private def box12076_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram23_right.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_7_gram27_run0 : Option (Grid 12) := box12076_7_gram27_run0Rows.map Grid.ofRows
private theorem box12076_7_gram27_run0_eq : (box12076_7_gram23_right.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_7_gram27_run0 := by decide +kernel

private theorem box12076_7_gram27_run : box12076_7_gram23_right.bind (run row12076Orientation.signs 1 0x76ba) = box12076_7_gram27_run0 :=
  box12076_7_gram27_run0_eq

private def box12076_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram27_run0 0 0 8 10 (-82699335174887) false).map Grid.toRows)
private def box12076_7_gram27_left : Option (Grid 12) := box12076_7_gram27_leftRows.map Grid.ofRows
private theorem box12076_7_gram27_left_eq : splitChild? row12076Orientation.signs box12076_7_gram27_run0 0 0 8 10 (-82699335174887) false = box12076_7_gram27_left := by decide +kernel

private def box12076_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram27_run0 0 0 8 10 (-82699335174887) true).map Grid.toRows)
private def box12076_7_gram27_right : Option (Grid 12) := box12076_7_gram27_rightRows.map Grid.ofRows
private theorem box12076_7_gram27_right_eq : splitChild? row12076Orientation.signs box12076_7_gram27_run0 0 0 8 10 (-82699335174887) true = box12076_7_gram27_right := by decide +kernel

private theorem box12076_7_gram28_run : box12076_7_gram27_left.bind (run row12076Orientation.signs 0 0x0) = box12076_7_gram27_left :=
  run_from_zero row12076Orientation.signs 0 box12076_7_gram27_left

private def box12076_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram27_left 0 0 6 10 (-32746399530355) false).map Grid.toRows)
private def box12076_7_gram28_left : Option (Grid 12) := box12076_7_gram28_leftRows.map Grid.ofRows
private theorem box12076_7_gram28_left_eq : splitChild? row12076Orientation.signs box12076_7_gram27_left 0 0 6 10 (-32746399530355) false = box12076_7_gram28_left := by decide +kernel

private def box12076_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram27_left 0 0 6 10 (-32746399530355) true).map Grid.toRows)
private def box12076_7_gram28_right : Option (Grid 12) := box12076_7_gram28_rightRows.map Grid.ofRows
private theorem box12076_7_gram28_right_eq : splitChild? row12076Orientation.signs box12076_7_gram27_left 0 0 6 10 (-32746399530355) true = box12076_7_gram28_right := by decide +kernel

private def box12076_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram28_left.bind (run row12076Orientation.signs 10 0x3120219797a672a67295917497ba76bab9a6a986))).map Grid.toRows)
private def box12076_7_gram29_run0 : Option (Grid 12) := box12076_7_gram29_run0Rows.map Grid.ofRows
private theorem box12076_7_gram29_run0_eq : (box12076_7_gram28_left.bind (run row12076Orientation.signs 10 0x3120219797a672a67295917497ba76bab9a6a986)) = box12076_7_gram29_run0 := by decide +kernel

private theorem box12076_7_gram29_run : box12076_7_gram28_left.bind (run row12076Orientation.signs 10 0x3120219797a672a67295917497ba76bab9a6a986) = box12076_7_gram29_run0 :=
  box12076_7_gram29_run0_eq

def box12076_7_gram29 : Tree 12 := .close 10 0x3120219797a672a67295917497ba76bab9a6a986
private theorem box12076_7_gram29_checked : box12076_7_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram29_run (by decide +kernel)

private def box12076_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram28_right.bind (run row12076Orientation.signs 10 0x972121303210219772a6917497ba76bab9a6a986))).map Grid.toRows)
private def box12076_7_gram30_run0 : Option (Grid 12) := box12076_7_gram30_run0Rows.map Grid.ofRows
private theorem box12076_7_gram30_run0_eq : (box12076_7_gram28_right.bind (run row12076Orientation.signs 10 0x972121303210219772a6917497ba76bab9a6a986)) = box12076_7_gram30_run0 := by decide +kernel

private theorem box12076_7_gram30_run : box12076_7_gram28_right.bind (run row12076Orientation.signs 10 0x972121303210219772a6917497ba76bab9a6a986) = box12076_7_gram30_run0 :=
  box12076_7_gram30_run0_eq

def box12076_7_gram30 : Tree 12 := .close 10 0x972121303210219772a6917497ba76bab9a6a986
private theorem box12076_7_gram30_checked : box12076_7_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram30_run (by decide +kernel)

def box12076_7_gram28 : Tree 12 := .split 0 0x0 6 10 (-32746399530355) box12076_7_gram29 box12076_7_gram30
private theorem box12076_7_gram28_checked : box12076_7_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box12076_7_gram28_run box12076_7_gram28_left_eq box12076_7_gram28_right_eq box12076_7_gram29_checked box12076_7_gram30_checked

private def box12076_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram27_right.bind (run row12076Orientation.signs 13 0x97212130321021977295917475a891a497ba87bab9a697a6a986))).map Grid.toRows)
private def box12076_7_gram31_run0 : Option (Grid 12) := box12076_7_gram31_run0Rows.map Grid.ofRows
private theorem box12076_7_gram31_run0_eq : (box12076_7_gram27_right.bind (run row12076Orientation.signs 13 0x97212130321021977295917475a891a497ba87bab9a697a6a986)) = box12076_7_gram31_run0 := by decide +kernel

private theorem box12076_7_gram31_run : box12076_7_gram27_right.bind (run row12076Orientation.signs 13 0x97212130321021977295917475a891a497ba87bab9a697a6a986) = box12076_7_gram31_run0 :=
  box12076_7_gram31_run0_eq

def box12076_7_gram31 : Tree 12 := .close 13 0x97212130321021977295917475a891a497ba87bab9a697a6a986
private theorem box12076_7_gram31_checked : box12076_7_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram31_run (by decide +kernel)

def box12076_7_gram27 : Tree 12 := .split 1 0x76ba 8 10 (-82699335174887) box12076_7_gram28 box12076_7_gram31
private theorem box12076_7_gram27_checked : box12076_7_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram27_run box12076_7_gram27_left_eq box12076_7_gram27_right_eq box12076_7_gram28_checked box12076_7_gram31_checked

def box12076_7_gram23 : Tree 12 := .split 0 0x0 6 10 (-44346197587930) box12076_7_gram24 box12076_7_gram27
private theorem box12076_7_gram23_checked : box12076_7_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box12076_7_gram23_run box12076_7_gram23_left_eq box12076_7_gram23_right_eq box12076_7_gram24_checked box12076_7_gram27_checked

private def box12076_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram22_right.bind (run row12076Orientation.signs 4 0x91a487ba64a9a986))).map Grid.toRows)
private def box12076_7_gram32_run0 : Option (Grid 12) := box12076_7_gram32_run0Rows.map Grid.ofRows
private theorem box12076_7_gram32_run0_eq : (box12076_7_gram22_right.bind (run row12076Orientation.signs 4 0x91a487ba64a9a986)) = box12076_7_gram32_run0 := by decide +kernel

private theorem box12076_7_gram32_run : box12076_7_gram22_right.bind (run row12076Orientation.signs 4 0x91a487ba64a9a986) = box12076_7_gram32_run0 :=
  box12076_7_gram32_run0_eq

private def box12076_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram32_run0 0 0 6 10 (-44346197587930) false).map Grid.toRows)
private def box12076_7_gram32_left : Option (Grid 12) := box12076_7_gram32_leftRows.map Grid.ofRows
private theorem box12076_7_gram32_left_eq : splitChild? row12076Orientation.signs box12076_7_gram32_run0 0 0 6 10 (-44346197587930) false = box12076_7_gram32_left := by decide +kernel

private def box12076_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_7_gram32_run0 0 0 6 10 (-44346197587930) true).map Grid.toRows)
private def box12076_7_gram32_right : Option (Grid 12) := box12076_7_gram32_rightRows.map Grid.ofRows
private theorem box12076_7_gram32_right_eq : splitChild? row12076Orientation.signs box12076_7_gram32_run0 0 0 6 10 (-44346197587930) true = box12076_7_gram32_right := by decide +kernel

private def box12076_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram32_left.bind (run row12076Orientation.signs 6 0xa694647161a476ba64a9a986))).map Grid.toRows)
private def box12076_7_gram33_run0 : Option (Grid 12) := box12076_7_gram33_run0Rows.map Grid.ofRows
private theorem box12076_7_gram33_run0_eq : (box12076_7_gram32_left.bind (run row12076Orientation.signs 6 0xa694647161a476ba64a9a986)) = box12076_7_gram33_run0 := by decide +kernel

private theorem box12076_7_gram33_run : box12076_7_gram32_left.bind (run row12076Orientation.signs 6 0xa694647161a476ba64a9a986) = box12076_7_gram33_run0 :=
  box12076_7_gram33_run0_eq

def box12076_7_gram33 : Tree 12 := .close 6 0xa694647161a476ba64a9a986
private theorem box12076_7_gram33_checked : box12076_7_gram33.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box12076_7_gram33_run (by decide +kernel)

private def box12076_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_7_gram32_right.bind (run row12076Orientation.signs 9 0x312021977295917497ba75a8b9a6a986a964))).map Grid.toRows)
private def box12076_7_gram34_run0 : Option (Grid 12) := box12076_7_gram34_run0Rows.map Grid.ofRows
private theorem box12076_7_gram34_run0_eq : (box12076_7_gram32_right.bind (run row12076Orientation.signs 9 0x312021977295917497ba75a8b9a6a986a964)) = box12076_7_gram34_run0 := by decide +kernel

private theorem box12076_7_gram34_run : box12076_7_gram32_right.bind (run row12076Orientation.signs 9 0x312021977295917497ba75a8b9a6a986a964) = box12076_7_gram34_run0 :=
  box12076_7_gram34_run0_eq

def box12076_7_gram34 : Tree 12 := .close 9 0x312021977295917497ba75a8b9a6a986a964
private theorem box12076_7_gram34_checked : box12076_7_gram34.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box12076_7_gram34_run (by decide +kernel)

def box12076_7_gram32 : Tree 12 := .split 4 0x91a487ba64a9a986 6 10 (-44346197587930) box12076_7_gram33 box12076_7_gram34
private theorem box12076_7_gram32_checked : box12076_7_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram32_run box12076_7_gram32_left_eq box12076_7_gram32_right_eq box12076_7_gram33_checked box12076_7_gram34_checked

def box12076_7_gram22 : Tree 12 := .split 0 0x0 8 10 (-62181757274185) box12076_7_gram23 box12076_7_gram32
private theorem box12076_7_gram22_checked : box12076_7_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram22_run box12076_7_gram22_left_eq box12076_7_gram22_right_eq box12076_7_gram23_checked box12076_7_gram32_checked

def box12076_7_gram14 : Tree 12 := .split 0 0x0 6 10 (-67545793703079) box12076_7_gram15 box12076_7_gram22
private theorem box12076_7_gram14_checked : box12076_7_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram14_run box12076_7_gram14_left_eq box12076_7_gram14_right_eq box12076_7_gram15_checked box12076_7_gram22_checked

def box12076_7_gram2 : Tree 12 := .split 0 0x0 8 10 (-103216913075589) box12076_7_gram3 box12076_7_gram14
private theorem box12076_7_gram2_checked : box12076_7_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_7_gram2_run box12076_7_gram2_left_eq box12076_7_gram2_right_eq box12076_7_gram3_checked box12076_7_gram14_checked

def box12076_7_gram0 : Tree 12 := .split 12 0xa3b7b3a761302130a3b7b3a760323260a3b7b3a760327263 6 10 (-113944985933378) box12076_7_gram1 box12076_7_gram2
private theorem box12076_7_gram0_checked : box12076_7_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_7_start = true :=
  Tree.checkToFrom_split_eq box12076_7_gram0_run box12076_7_gram0_left_eq box12076_7_gram0_right_eq box12076_7_gram1_checked box12076_7_gram2_checked

def box12076_7 : CoherenceTree 12 := .box box12076_7_gram0

theorem box12076_7_checked : box12076_7.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12076_7_gram0)
    box12076_7_start_eq box12076_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
