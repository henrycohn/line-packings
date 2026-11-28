module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30388_7_start : Option (Grid 12) := box30388_7_startRows.map Grid.ofRows
private theorem box30388_7_start_eq : (some (angleStart row30388Pattern row30388Cuts (209329421742506, 209698857649439))) = box30388_7_start := by decide +kernel

private def box30388_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_start.bind (run row30388Orientation.signs 32 0xa043408131a061a9a194918490a374838143a04380434081873131a0b276927671b563a4b394a194b1849184318440a3a0938143a04390438043421076b965b943a943a891a831a8b5975397b5967695b894a793a083927321536372b0724081))).map Grid.toRows)
private def box30388_7_gram0_run0 : Option (Grid 12) := box30388_7_gram0_run0Rows.map Grid.ofRows
private theorem box30388_7_gram0_run0_eq : (box30388_7_start.bind (run row30388Orientation.signs 32 0xa043408131a061a9a194918490a374838143a04380434081873131a0b276927671b563a4b394a194b1849184318440a3a0938143a04390438043421076b965b943a943a891a831a8b5975397b5967695b894a793a083927321536372b0724081)) = box30388_7_gram0_run0 := by decide +kernel

private def box30388_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram0_run0.bind (run row30388Orientation.signs 16 0xa043408131a061a9a194918490a374838143a04380434081873131a0b2769276))).map Grid.toRows)
private def box30388_7_gram0_run32 : Option (Grid 12) := box30388_7_gram0_run32Rows.map Grid.ofRows
private theorem box30388_7_gram0_run32_eq : (box30388_7_gram0_run0.bind (run row30388Orientation.signs 16 0xa043408131a061a9a194918490a374838143a04380434081873131a0b2769276)) = box30388_7_gram0_run32 := by decide +kernel

private theorem box30388_7_gram0_run : box30388_7_start.bind (run row30388Orientation.signs 48 0xa043408131a061a9a194918490a374838143a04380434081873131a0b276927671b563a4b394a194b1849184318440a3a0938143a04390438043421076b965b943a943a891a831a8b5975397b5967695b894a793a083927321536372b0724081) = box30388_7_gram0_run32 :=
  run_from_eq row30388Orientation.signs 32 16 0xa043408131a061a9a194918490a374838143a04380434081873131a0b276927671b563a4b394a194b1849184318440a3a0938143a04390438043421076b965b943a943a891a831a8b5975397b5967695b894a793a083927321536372b0724081 box30388_7_gram0_run0_eq (box30388_7_gram0_run32_eq)

private def box30388_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram0_run32 0 0 1 6 (15319347098762) false).map Grid.toRows)
private def box30388_7_gram0_left : Option (Grid 12) := box30388_7_gram0_leftRows.map Grid.ofRows
private theorem box30388_7_gram0_left_eq : splitChild? row30388Orientation.signs box30388_7_gram0_run32 0 0 1 6 (15319347098762) false = box30388_7_gram0_left := by decide +kernel

private def box30388_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram0_run32 0 0 1 6 (15319347098762) true).map Grid.toRows)
private def box30388_7_gram0_right : Option (Grid 12) := box30388_7_gram0_rightRows.map Grid.ofRows
private theorem box30388_7_gram0_right_eq : splitChild? row30388Orientation.signs box30388_7_gram0_run32 0 0 1 6 (15319347098762) true = box30388_7_gram0_right := by decide +kernel

private def box30388_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram0_left.bind (run row30388Orientation.signs 32 0x80644063605263a16481408150618641634165b964b761a760a7b597817571b4b9a4ba8497a374a371a3a7837483ba7376a170a1a761b341a73171a6b8968796b196618471a3a76386a163a16431))).map Grid.toRows)
private def box30388_7_gram1_run0 : Option (Grid 12) := box30388_7_gram1_run0Rows.map Grid.ofRows
private theorem box30388_7_gram1_run0_eq : (box30388_7_gram0_left.bind (run row30388Orientation.signs 32 0x80644063605263a16481408150618641634165b964b761a760a7b597817571b4b9a4ba8497a374a371a3a7837483ba7376a170a1a761b341a73171a6b8968796b196618471a3a76386a163a16431)) = box30388_7_gram1_run0 := by decide +kernel

private def box30388_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram1_run0.bind (run row30388Orientation.signs 7 0x80644063605263a1648140815061))).map Grid.toRows)
private def box30388_7_gram1_run32 : Option (Grid 12) := box30388_7_gram1_run32Rows.map Grid.ofRows
private theorem box30388_7_gram1_run32_eq : (box30388_7_gram1_run0.bind (run row30388Orientation.signs 7 0x80644063605263a1648140815061)) = box30388_7_gram1_run32 := by decide +kernel

private theorem box30388_7_gram1_run : box30388_7_gram0_left.bind (run row30388Orientation.signs 39 0x80644063605263a16481408150618641634165b964b761a760a7b597817571b4b9a4ba8497a374a371a3a7837483ba7376a170a1a761b341a73171a6b8968796b196618471a3a76386a163a16431) = box30388_7_gram1_run32 :=
  run_from_eq row30388Orientation.signs 32 7 0x80644063605263a16481408150618641634165b964b761a760a7b597817571b4b9a4ba8497a374a371a3a7837483ba7376a170a1a761b341a73171a6b8968796b196618471a3a76386a163a16431 box30388_7_gram1_run0_eq (box30388_7_gram1_run32_eq)

def box30388_7_gram1 : Tree 12 := .close 39 0x80644063605263a16481408150618641634165b964b761a760a7b597817571b4b9a4ba8497a374a371a3a7837483ba7376a170a1a761b341a73171a6b8968796b196618471a3a76386a163a16431
private theorem box30388_7_gram1_checked : box30388_7_gram1.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box30388_7_gram1_run (by decide +kernel)

private def box30388_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram0_right.bind (run row30388Orientation.signs 12 0x4230327070a1a762a2102130327070a1a762a21021303270))).map Grid.toRows)
private def box30388_7_gram2_run0 : Option (Grid 12) := box30388_7_gram2_run0Rows.map Grid.ofRows
private theorem box30388_7_gram2_run0_eq : (box30388_7_gram0_right.bind (run row30388Orientation.signs 12 0x4230327070a1a762a2102130327070a1a762a21021303270)) = box30388_7_gram2_run0 := by decide +kernel

private theorem box30388_7_gram2_run : box30388_7_gram0_right.bind (run row30388Orientation.signs 12 0x4230327070a1a762a2102130327070a1a762a21021303270) = box30388_7_gram2_run0 :=
  box30388_7_gram2_run0_eq

private def box30388_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram2_run0 0 0 0 11 (-52888873624562) false).map Grid.toRows)
private def box30388_7_gram2_left : Option (Grid 12) := box30388_7_gram2_leftRows.map Grid.ofRows
private theorem box30388_7_gram2_left_eq : splitChild? row30388Orientation.signs box30388_7_gram2_run0 0 0 0 11 (-52888873624562) false = box30388_7_gram2_left := by decide +kernel

private def box30388_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram2_run0 0 0 0 11 (-52888873624562) true).map Grid.toRows)
private def box30388_7_gram2_right : Option (Grid 12) := box30388_7_gram2_rightRows.map Grid.ofRows
private theorem box30388_7_gram2_right_eq : splitChild? row30388Orientation.signs box30388_7_gram2_run0 0 0 0 11 (-52888873624562) true = box30388_7_gram2_right := by decide +kernel

private theorem box30388_7_gram3_run : box30388_7_gram2_left.bind (run row30388Orientation.signs 0 0x0) = box30388_7_gram2_left :=
  run_from_zero row30388Orientation.signs 0 box30388_7_gram2_left

private def box30388_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram2_left 0 0 2 4 (-18814322251183) false).map Grid.toRows)
private def box30388_7_gram3_left : Option (Grid 12) := box30388_7_gram3_leftRows.map Grid.ofRows
private theorem box30388_7_gram3_left_eq : splitChild? row30388Orientation.signs box30388_7_gram2_left 0 0 2 4 (-18814322251183) false = box30388_7_gram3_left := by decide +kernel

private def box30388_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram2_left 0 0 2 4 (-18814322251183) true).map Grid.toRows)
private def box30388_7_gram3_right : Option (Grid 12) := box30388_7_gram3_rightRows.map Grid.ofRows
private theorem box30388_7_gram3_right_eq : splitChild? row30388Orientation.signs box30388_7_gram2_left 0 0 2 4 (-18814322251183) true = box30388_7_gram3_right := by decide +kernel

private def box30388_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram3_left.bind (run row30388Orientation.signs 14 0x8374874374b2749242b7b29692847483875042b7b296928482545042))).map Grid.toRows)
private def box30388_7_gram4_run0 : Option (Grid 12) := box30388_7_gram4_run0Rows.map Grid.ofRows
private theorem box30388_7_gram4_run0_eq : (box30388_7_gram3_left.bind (run row30388Orientation.signs 14 0x8374874374b2749242b7b29692847483875042b7b296928482545042)) = box30388_7_gram4_run0 := by decide +kernel

private theorem box30388_7_gram4_run : box30388_7_gram3_left.bind (run row30388Orientation.signs 14 0x8374874374b2749242b7b29692847483875042b7b296928482545042) = box30388_7_gram4_run0 :=
  box30388_7_gram4_run0_eq

def box30388_7_gram4 : Tree 12 := .close 14 0x8374874374b2749242b7b29692847483875042b7b296928482545042
private theorem box30388_7_gram4_checked : box30388_7_gram4.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30388_7_gram4_run (by decide +kernel)

private def box30388_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram3_right.bind (run row30388Orientation.signs 12 0x7483879686a160a161526592a762a2109210a24321433240))).map Grid.toRows)
private def box30388_7_gram5_run0 : Option (Grid 12) := box30388_7_gram5_run0Rows.map Grid.ofRows
private theorem box30388_7_gram5_run0_eq : (box30388_7_gram3_right.bind (run row30388Orientation.signs 12 0x7483879686a160a161526592a762a2109210a24321433240)) = box30388_7_gram5_run0 := by decide +kernel

private theorem box30388_7_gram5_run : box30388_7_gram3_right.bind (run row30388Orientation.signs 12 0x7483879686a160a161526592a762a2109210a24321433240) = box30388_7_gram5_run0 :=
  box30388_7_gram5_run0_eq

private def box30388_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram5_run0 0 0 8 11 (-44260469635682) false).map Grid.toRows)
private def box30388_7_gram5_left : Option (Grid 12) := box30388_7_gram5_leftRows.map Grid.ofRows
private theorem box30388_7_gram5_left_eq : splitChild? row30388Orientation.signs box30388_7_gram5_run0 0 0 8 11 (-44260469635682) false = box30388_7_gram5_left := by decide +kernel

private def box30388_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram5_run0 0 0 8 11 (-44260469635682) true).map Grid.toRows)
private def box30388_7_gram5_right : Option (Grid 12) := box30388_7_gram5_rightRows.map Grid.ofRows
private theorem box30388_7_gram5_right_eq : splitChild? row30388Orientation.signs box30388_7_gram5_run0 0 0 8 11 (-44260469635682) true = box30388_7_gram5_right := by decide +kernel

private def box30388_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram5_left.bind (run row30388Orientation.signs 23 0xb0a6b085ba84b8735062605265b950b860a7b597a7b4b9a4b3a4b0a4ba84b87370a1ba61b341b1a671b4ba84b184))).map Grid.toRows)
private def box30388_7_gram6_run0 : Option (Grid 12) := box30388_7_gram6_run0Rows.map Grid.ofRows
private theorem box30388_7_gram6_run0_eq : (box30388_7_gram5_left.bind (run row30388Orientation.signs 23 0xb0a6b085ba84b8735062605265b950b860a7b597a7b4b9a4b3a4b0a4ba84b87370a1ba61b341b1a671b4ba84b184)) = box30388_7_gram6_run0 := by decide +kernel

private theorem box30388_7_gram6_run : box30388_7_gram5_left.bind (run row30388Orientation.signs 23 0xb0a6b085ba84b8735062605265b950b860a7b597a7b4b9a4b3a4b0a4ba84b87370a1ba61b341b1a671b4ba84b184) = box30388_7_gram6_run0 :=
  box30388_7_gram6_run0_eq

def box30388_7_gram6 : Tree 12 := .close 23 0xb0a6b085ba84b8735062605265b950b860a7b597a7b4b9a4b3a4b0a4ba84b87370a1ba61b341b1a671b4ba84b184
private theorem box30388_7_gram6_checked : box30388_7_gram6.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30388_7_gram6_run (by decide +kernel)

private def box30388_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram5_right.bind (run row30388Orientation.signs 32 0x8075507470a3a743874374b250b2b0724231324042b7b597b2a670a397835483a7438743214374b2a76250624231324076b942b7a2b6b2a6b9a4ba84ba81b180))).map Grid.toRows)
private def box30388_7_gram7_run0 : Option (Grid 12) := box30388_7_gram7_run0Rows.map Grid.ofRows
private theorem box30388_7_gram7_run0_eq : (box30388_7_gram5_right.bind (run row30388Orientation.signs 32 0x8075507470a3a743874374b250b2b0724231324042b7b597b2a670a397835483a7438743214374b2a76250624231324076b942b7a2b6b2a6b9a4ba84ba81b180)) = box30388_7_gram7_run0 := by decide +kernel

private theorem box30388_7_gram7_run : box30388_7_gram5_right.bind (run row30388Orientation.signs 32 0x8075507470a3a743874374b250b2b0724231324042b7b597b2a670a397835483a7438743214374b2a76250624231324076b942b7a2b6b2a6b9a4ba84ba81b180) = box30388_7_gram7_run0 :=
  box30388_7_gram7_run0_eq

def box30388_7_gram7 : Tree 12 := .close 32 0x8075507470a3a743874374b250b2b0724231324042b7b597b2a670a397835483a7438743214374b2a76250624231324076b942b7a2b6b2a6b9a4ba84ba81b180
private theorem box30388_7_gram7_checked : box30388_7_gram7.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30388_7_gram7_run (by decide +kernel)

def box30388_7_gram5 : Tree 12 := .split 12 0x7483879686a160a161526592a762a2109210a24321433240 8 11 (-44260469635682) box30388_7_gram6 box30388_7_gram7
private theorem box30388_7_gram5_checked : box30388_7_gram5.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30388_7_gram5_run box30388_7_gram5_left_eq box30388_7_gram5_right_eq box30388_7_gram6_checked box30388_7_gram7_checked

def box30388_7_gram3 : Tree 12 := .split 0 0x0 2 4 (-18814322251183) box30388_7_gram4 box30388_7_gram5
private theorem box30388_7_gram3_checked : box30388_7_gram3.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30388_7_gram3_run box30388_7_gram3_left_eq box30388_7_gram3_right_eq box30388_7_gram4_checked box30388_7_gram5_checked

private def box30388_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram2_right.bind (run row30388Orientation.signs 11 0x4230327070b2b29692107483873171b5b1a0ba84b840))).map Grid.toRows)
private def box30388_7_gram8_run0 : Option (Grid 12) := box30388_7_gram8_run0Rows.map Grid.ofRows
private theorem box30388_7_gram8_run0_eq : (box30388_7_gram2_right.bind (run row30388Orientation.signs 11 0x4230327070b2b29692107483873171b5b1a0ba84b840)) = box30388_7_gram8_run0 := by decide +kernel

private theorem box30388_7_gram8_run : box30388_7_gram2_right.bind (run row30388Orientation.signs 11 0x4230327070b2b29692107483873171b5b1a0ba84b840) = box30388_7_gram8_run0 :=
  box30388_7_gram8_run0_eq

private def box30388_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram8_run0 0 0 2 4 (-19894039028943) false).map Grid.toRows)
private def box30388_7_gram8_left : Option (Grid 12) := box30388_7_gram8_leftRows.map Grid.ofRows
private theorem box30388_7_gram8_left_eq : splitChild? row30388Orientation.signs box30388_7_gram8_run0 0 0 2 4 (-19894039028943) false = box30388_7_gram8_left := by decide +kernel

private def box30388_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram8_run0 0 0 2 4 (-19894039028943) true).map Grid.toRows)
private def box30388_7_gram8_right : Option (Grid 12) := box30388_7_gram8_rightRows.map Grid.ofRows
private theorem box30388_7_gram8_right_eq : splitChild? row30388Orientation.signs box30388_7_gram8_run0 0 0 2 4 (-19894039028943) true = box30388_7_gram8_right := by decide +kernel

private def box30388_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram8_left.bind (run row30388Orientation.signs 13 0x827572b4b2747483874374b27492821042b7b296219492848254))).map Grid.toRows)
private def box30388_7_gram9_run0 : Option (Grid 12) := box30388_7_gram9_run0Rows.map Grid.ofRows
private theorem box30388_7_gram9_run0_eq : (box30388_7_gram8_left.bind (run row30388Orientation.signs 13 0x827572b4b2747483874374b27492821042b7b296219492848254)) = box30388_7_gram9_run0 := by decide +kernel

private theorem box30388_7_gram9_run : box30388_7_gram8_left.bind (run row30388Orientation.signs 13 0x827572b4b2747483874374b27492821042b7b296219492848254) = box30388_7_gram9_run0 :=
  box30388_7_gram9_run0_eq

def box30388_7_gram9 : Tree 12 := .close 13 0x827572b4b2747483874374b27492821042b7b296219492848254
private theorem box30388_7_gram9_checked : box30388_7_gram9.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box30388_7_gram9_run (by decide +kernel)

private def box30388_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram8_right.bind (run row30388Orientation.signs 26 0x706363a4b05474835483536164318796506286a164a163a160a1615221436592a7624231a2109210b196a243214360b261523240))).map Grid.toRows)
private def box30388_7_gram10_run0 : Option (Grid 12) := box30388_7_gram10_run0Rows.map Grid.ofRows
private theorem box30388_7_gram10_run0_eq : (box30388_7_gram8_right.bind (run row30388Orientation.signs 26 0x706363a4b05474835483536164318796506286a164a163a160a1615221436592a7624231a2109210b196a243214360b261523240)) = box30388_7_gram10_run0 := by decide +kernel

private theorem box30388_7_gram10_run : box30388_7_gram8_right.bind (run row30388Orientation.signs 26 0x706363a4b05474835483536164318796506286a164a163a160a1615221436592a7624231a2109210b196a243214360b261523240) = box30388_7_gram10_run0 :=
  box30388_7_gram10_run0_eq

private def box30388_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram10_run0 0 0 10 11 (131973739090146) false).map Grid.toRows)
private def box30388_7_gram10_left : Option (Grid 12) := box30388_7_gram10_leftRows.map Grid.ofRows
private theorem box30388_7_gram10_left_eq : splitChild? row30388Orientation.signs box30388_7_gram10_run0 0 0 10 11 (131973739090146) false = box30388_7_gram10_left := by decide +kernel

private def box30388_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_7_gram10_run0 0 0 10 11 (131973739090146) true).map Grid.toRows)
private def box30388_7_gram10_right : Option (Grid 12) := box30388_7_gram10_rightRows.map Grid.ofRows
private theorem box30388_7_gram10_right_eq : splitChild? row30388Orientation.signs box30388_7_gram10_run0 0 0 10 11 (131973739090146) true = box30388_7_gram10_right := by decide +kernel

private def box30388_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram10_left.bind (run row30388Orientation.signs 14 0xb097b087b9a4b8a4ba84b08487a370a3ba73b873b341a7b0b8a0b1a0))).map Grid.toRows)
private def box30388_7_gram11_run0 : Option (Grid 12) := box30388_7_gram11_run0Rows.map Grid.ofRows
private theorem box30388_7_gram11_run0_eq : (box30388_7_gram10_left.bind (run row30388Orientation.signs 14 0xb097b087b9a4b8a4ba84b08487a370a3ba73b873b341a7b0b8a0b1a0)) = box30388_7_gram11_run0 := by decide +kernel

private theorem box30388_7_gram11_run : box30388_7_gram10_left.bind (run row30388Orientation.signs 14 0xb097b087b9a4b8a4ba84b08487a370a3ba73b873b341a7b0b8a0b1a0) = box30388_7_gram11_run0 :=
  box30388_7_gram11_run0_eq

def box30388_7_gram11 : Tree 12 := .close 14 0xb097b087b9a4b8a4ba84b08487a370a3ba73b873b341a7b0b8a0b1a0
private theorem box30388_7_gram11_checked : box30388_7_gram11.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30388_7_gram11_run (by decide +kernel)

private def box30388_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram10_right.bind (run row30388Orientation.signs 32 0xb284825454b2b85254b1423182b0b8703240b12070b942b740b7b597b2a6b9a4ba84b184b08470a39783a74387432143a04374b24231b840324040b842b7a2b6b2a6b8a4b084b8a0))).map Grid.toRows)
private def box30388_7_gram12_run0 : Option (Grid 12) := box30388_7_gram12_run0Rows.map Grid.ofRows
private theorem box30388_7_gram12_run0_eq : (box30388_7_gram10_right.bind (run row30388Orientation.signs 32 0xb284825454b2b85254b1423182b0b8703240b12070b942b740b7b597b2a6b9a4ba84b184b08470a39783a74387432143a04374b24231b840324040b842b7a2b6b2a6b8a4b084b8a0)) = box30388_7_gram12_run0 := by decide +kernel

private def box30388_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_7_gram12_run0.bind (run row30388Orientation.signs 4 0xb284825454b2b852))).map Grid.toRows)
private def box30388_7_gram12_run32 : Option (Grid 12) := box30388_7_gram12_run32Rows.map Grid.ofRows
private theorem box30388_7_gram12_run32_eq : (box30388_7_gram12_run0.bind (run row30388Orientation.signs 4 0xb284825454b2b852)) = box30388_7_gram12_run32 := by decide +kernel

private theorem box30388_7_gram12_run : box30388_7_gram10_right.bind (run row30388Orientation.signs 36 0xb284825454b2b85254b1423182b0b8703240b12070b942b740b7b597b2a6b9a4ba84b184b08470a39783a74387432143a04374b24231b840324040b842b7a2b6b2a6b8a4b084b8a0) = box30388_7_gram12_run32 :=
  run_from_eq row30388Orientation.signs 32 4 0xb284825454b2b85254b1423182b0b8703240b12070b942b740b7b597b2a6b9a4ba84b184b08470a39783a74387432143a04374b24231b840324040b842b7a2b6b2a6b8a4b084b8a0 box30388_7_gram12_run0_eq (box30388_7_gram12_run32_eq)

def box30388_7_gram12 : Tree 12 := .close 36 0xb284825454b2b85254b1423182b0b8703240b12070b942b740b7b597b2a6b9a4ba84b184b08470a39783a74387432143a04374b24231b840324040b842b7a2b6b2a6b8a4b084b8a0
private theorem box30388_7_gram12_checked : box30388_7_gram12.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30388_7_gram12_run (by decide +kernel)

def box30388_7_gram10 : Tree 12 := .split 26 0x706363a4b05474835483536164318796506286a164a163a160a1615221436592a7624231a2109210b196a243214360b261523240 10 11 (131973739090146) box30388_7_gram11 box30388_7_gram12
private theorem box30388_7_gram10_checked : box30388_7_gram10.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box30388_7_gram10_run box30388_7_gram10_left_eq box30388_7_gram10_right_eq box30388_7_gram11_checked box30388_7_gram12_checked

def box30388_7_gram8 : Tree 12 := .split 11 0x4230327070b2b29692107483873171b5b1a0ba84b840 2 4 (-19894039028943) box30388_7_gram9 box30388_7_gram10
private theorem box30388_7_gram8_checked : box30388_7_gram8.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30388_7_gram8_run box30388_7_gram8_left_eq box30388_7_gram8_right_eq box30388_7_gram9_checked box30388_7_gram10_checked

def box30388_7_gram2 : Tree 12 := .split 12 0x4230327070a1a762a2102130327070a1a762a21021303270 0 11 (-52888873624562) box30388_7_gram3 box30388_7_gram8
private theorem box30388_7_gram2_checked : box30388_7_gram2.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30388_7_gram2_run box30388_7_gram2_left_eq box30388_7_gram2_right_eq box30388_7_gram3_checked box30388_7_gram8_checked

def box30388_7_gram0 : Tree 12 := .split 48 0xa043408131a061a9a194918490a374838143a04380434081873131a0b276927671b563a4b394a194b1849184318440a3a0938143a04390438043421076b965b943a943a891a831a8b5975397b5967695b894a793a083927321536372b0724081 1 6 (15319347098762) box30388_7_gram1 box30388_7_gram2
private theorem box30388_7_gram0_checked : box30388_7_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_7_start = true :=
  Tree.checkToFrom_split_eq box30388_7_gram0_run box30388_7_gram0_left_eq box30388_7_gram0_right_eq box30388_7_gram1_checked box30388_7_gram2_checked

def box30388_7 : CoherenceTree 12 := .box box30388_7_gram0

theorem box30388_7_checked : box30388_7.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30388_7_gram0)
    box30388_7_start_eq box30388_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
