module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27519_11_start : Option (Grid 12) := box27519_11_startRows.map Grid.ofRows
private theorem box27519_11_start_eq : (some (angleStart row27519Pattern row27519Cuts (207851678114774, 208221114021707))) = box27519_11_start := by decide +kernel

private def box27519_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_start.bind (run row27519Orientation.signs 13 0xa784a1847184917484a1a18484a1a184718484a1a18484a14381))).map Grid.toRows)
private def box27519_11_gram0_run0 : Option (Grid 12) := box27519_11_gram0_run0Rows.map Grid.ofRows
private theorem box27519_11_gram0_run0_eq : (box27519_11_start.bind (run row27519Orientation.signs 13 0xa784a1847184917484a1a18484a1a184718484a1a18484a14381)) = box27519_11_gram0_run0 := by decide +kernel

private theorem box27519_11_gram0_run : box27519_11_start.bind (run row27519Orientation.signs 13 0xa784a1847184917484a1a18484a1a184718484a1a18484a14381) = box27519_11_gram0_run0 :=
  box27519_11_gram0_run0_eq

private def box27519_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram0_run0 0 0 5 9 (-98271404990526) false).map Grid.toRows)
private def box27519_11_gram0_left : Option (Grid 12) := box27519_11_gram0_leftRows.map Grid.ofRows
private theorem box27519_11_gram0_left_eq : splitChild? row27519Orientation.signs box27519_11_gram0_run0 0 0 5 9 (-98271404990526) false = box27519_11_gram0_left := by decide +kernel

private def box27519_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram0_run0 0 0 5 9 (-98271404990526) true).map Grid.toRows)
private def box27519_11_gram0_right : Option (Grid 12) := box27519_11_gram0_rightRows.map Grid.ofRows
private theorem box27519_11_gram0_right_eq : splitChild? row27519Orientation.signs box27519_11_gram0_run0 0 0 5 9 (-98271404990526) true = box27519_11_gram0_right := by decide +kernel

private def box27519_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153))).map Grid.toRows)
private def box27519_11_gram1_run0 : Option (Grid 12) := box27519_11_gram1_run0Rows.map Grid.ofRows
private theorem box27519_11_gram1_run0_eq : (box27519_11_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153)) = box27519_11_gram1_run0 := by decide +kernel

private theorem box27519_11_gram1_run : box27519_11_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153) = box27519_11_gram1_run0 :=
  box27519_11_gram1_run0_eq

private def box27519_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram1_run0 0 0 1 9 (109072350909529) false).map Grid.toRows)
private def box27519_11_gram1_left : Option (Grid 12) := box27519_11_gram1_leftRows.map Grid.ofRows
private theorem box27519_11_gram1_left_eq : splitChild? row27519Orientation.signs box27519_11_gram1_run0 0 0 1 9 (109072350909529) false = box27519_11_gram1_left := by decide +kernel

private def box27519_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram1_run0 0 0 1 9 (109072350909529) true).map Grid.toRows)
private def box27519_11_gram1_right : Option (Grid 12) := box27519_11_gram1_rightRows.map Grid.ofRows
private theorem box27519_11_gram1_right_eq : splitChild? row27519Orientation.signs box27519_11_gram1_run0 0 0 1 9 (109072350909529) true = box27519_11_gram1_right := by decide +kernel

private def box27519_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram1_left.bind (run row27519Orientation.signs 19 0x971071848193706284a176919841762071946094718481936072706276917091967198419031))).map Grid.toRows)
private def box27519_11_gram2_run0 : Option (Grid 12) := box27519_11_gram2_run0Rows.map Grid.ofRows
private theorem box27519_11_gram2_run0_eq : (box27519_11_gram1_left.bind (run row27519Orientation.signs 19 0x971071848193706284a176919841762071946094718481936072706276917091967198419031)) = box27519_11_gram2_run0 := by decide +kernel

private theorem box27519_11_gram2_run : box27519_11_gram1_left.bind (run row27519Orientation.signs 19 0x971071848193706284a176919841762071946094718481936072706276917091967198419031) = box27519_11_gram2_run0 :=
  box27519_11_gram2_run0_eq

def box27519_11_gram2 : Tree 12 := .close 19 0x971071848193706284a176919841762071946094718481936072706276917091967198419031
private theorem box27519_11_gram2_checked : box27519_11_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_11_gram2_run (by decide +kernel)

private def box27519_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram1_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_11_gram3_run0 : Option (Grid 12) := box27519_11_gram3_run0Rows.map Grid.ofRows
private theorem box27519_11_gram3_run0_eq : (box27519_11_gram1_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_11_gram3_run0 := by decide +kernel

private theorem box27519_11_gram3_run : box27519_11_gram1_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_11_gram3_run0 :=
  box27519_11_gram3_run0_eq

def box27519_11_gram3 : Tree 12 := .close 1 0x9051
private theorem box27519_11_gram3_checked : box27519_11_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27519_11_gram3_run (by decide +kernel)

def box27519_11_gram1 : Tree 12 := .split 6 0x609496714031439571949153 1 9 (109072350909529) box27519_11_gram2 box27519_11_gram3
private theorem box27519_11_gram1_checked : box27519_11_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_11_gram1_run box27519_11_gram1_left_eq box27519_11_gram1_right_eq box27519_11_gram2_checked box27519_11_gram3_checked

private theorem box27519_11_gram4_run : box27519_11_gram0_right.bind (run row27519Orientation.signs 0 0x0) = box27519_11_gram0_right :=
  run_from_zero row27519Orientation.signs 0 box27519_11_gram0_right

private def box27519_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram0_right 0 0 1 9 (137583243209660) false).map Grid.toRows)
private def box27519_11_gram4_left : Option (Grid 12) := box27519_11_gram4_leftRows.map Grid.ofRows
private theorem box27519_11_gram4_left_eq : splitChild? row27519Orientation.signs box27519_11_gram0_right 0 0 1 9 (137583243209660) false = box27519_11_gram4_left := by decide +kernel

private def box27519_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram0_right 0 0 1 9 (137583243209660) true).map Grid.toRows)
private def box27519_11_gram4_right : Option (Grid 12) := box27519_11_gram4_rightRows.map Grid.ofRows
private theorem box27519_11_gram4_right_eq : splitChild? row27519Orientation.signs box27519_11_gram0_right 0 0 1 9 (137583243209660) true = box27519_11_gram4_right := by decide +kernel

private def box27519_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram4_left.bind (run row27519Orientation.signs 11 0x60212160706260212160609476919671403171944391))).map Grid.toRows)
private def box27519_11_gram5_run0 : Option (Grid 12) := box27519_11_gram5_run0Rows.map Grid.ofRows
private theorem box27519_11_gram5_run0_eq : (box27519_11_gram4_left.bind (run row27519Orientation.signs 11 0x60212160706260212160609476919671403171944391)) = box27519_11_gram5_run0 := by decide +kernel

private theorem box27519_11_gram5_run : box27519_11_gram4_left.bind (run row27519Orientation.signs 11 0x60212160706260212160609476919671403171944391) = box27519_11_gram5_run0 :=
  box27519_11_gram5_run0_eq

private def box27519_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram5_run0 0 0 5 9 (-61883687697812) false).map Grid.toRows)
private def box27519_11_gram5_left : Option (Grid 12) := box27519_11_gram5_leftRows.map Grid.ofRows
private theorem box27519_11_gram5_left_eq : splitChild? row27519Orientation.signs box27519_11_gram5_run0 0 0 5 9 (-61883687697812) false = box27519_11_gram5_left := by decide +kernel

private def box27519_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram5_run0 0 0 5 9 (-61883687697812) true).map Grid.toRows)
private def box27519_11_gram5_right : Option (Grid 12) := box27519_11_gram5_rightRows.map Grid.ofRows
private theorem box27519_11_gram5_right_eq : splitChild? row27519Orientation.signs box27519_11_gram5_run0 0 0 5 9 (-61883687697812) true = box27519_11_gram5_right := by decide +kernel

private def box27519_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram5_left.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_11_gram6_run0 : Option (Grid 12) := box27519_11_gram6_run0Rows.map Grid.ofRows
private theorem box27519_11_gram6_run0_eq : (box27519_11_gram5_left.bind (run row27519Orientation.signs 1 0xba95)) = box27519_11_gram6_run0 := by decide +kernel

private theorem box27519_11_gram6_run : box27519_11_gram5_left.bind (run row27519Orientation.signs 1 0xba95) = box27519_11_gram6_run0 :=
  box27519_11_gram6_run0_eq

private def box27519_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram6_run0 0 0 1 9 (104070326483395) false).map Grid.toRows)
private def box27519_11_gram6_left : Option (Grid 12) := box27519_11_gram6_leftRows.map Grid.ofRows
private theorem box27519_11_gram6_left_eq : splitChild? row27519Orientation.signs box27519_11_gram6_run0 0 0 1 9 (104070326483395) false = box27519_11_gram6_left := by decide +kernel

private def box27519_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram6_run0 0 0 1 9 (104070326483395) true).map Grid.toRows)
private def box27519_11_gram6_right : Option (Grid 12) := box27519_11_gram6_rightRows.map Grid.ofRows
private theorem box27519_11_gram6_right_eq : splitChild? row27519Orientation.signs box27519_11_gram6_run0 0 0 1 9 (104070326483395) true = box27519_11_gram6_right := by decide +kernel

private def box27519_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram6_left.bind (run row27519Orientation.signs 22 0x7062769170919761974171909670762060947184849381936072706276914391709196719841983190317190))).map Grid.toRows)
private def box27519_11_gram7_run0 : Option (Grid 12) := box27519_11_gram7_run0Rows.map Grid.ofRows
private theorem box27519_11_gram7_run0_eq : (box27519_11_gram6_left.bind (run row27519Orientation.signs 22 0x7062769170919761974171909670762060947184849381936072706276914391709196719841983190317190)) = box27519_11_gram7_run0 := by decide +kernel

private theorem box27519_11_gram7_run : box27519_11_gram6_left.bind (run row27519Orientation.signs 22 0x7062769170919761974171909670762060947184849381936072706276914391709196719841983190317190) = box27519_11_gram7_run0 :=
  box27519_11_gram7_run0_eq

def box27519_11_gram7 : Tree 12 := .close 22 0x7062769170919761974171909670762060947184849381936072706276914391709196719841983190317190
private theorem box27519_11_gram7_checked : box27519_11_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27519_11_gram7_run (by decide +kernel)

private def box27519_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram6_right.bind (run row27519Orientation.signs 32 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190327021303210a6b986726372706276a1a781967182717341719032702160612032106094706276a1403171902160a6b963946194609470627691439196719031))).map Grid.toRows)
private def box27519_11_gram8_run0 : Option (Grid 12) := box27519_11_gram8_run0Rows.map Grid.ofRows
private theorem box27519_11_gram8_run0_eq : (box27519_11_gram6_right.bind (run row27519Orientation.signs 32 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190327021303210a6b986726372706276a1a781967182717341719032702160612032106094706276a1403171902160a6b963946194609470627691439196719031)) = box27519_11_gram8_run0 := by decide +kernel

private def box27519_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram8_run0.bind (run row27519Orientation.signs 20 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190))).map Grid.toRows)
private def box27519_11_gram8_run32 : Option (Grid 12) := box27519_11_gram8_run32Rows.map Grid.ofRows
private theorem box27519_11_gram8_run32_eq : (box27519_11_gram8_run0.bind (run row27519Orientation.signs 20 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190)) = box27519_11_gram8_run32 := by decide +kernel

private theorem box27519_11_gram8_run : box27519_11_gram6_right.bind (run row27519Orientation.signs 52 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190327021303210a6b986726372706276a1a781967182717341719032702160612032106094706276a1403171902160a6b963946194609470627691439196719031) = box27519_11_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 20 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190327021303210a6b986726372706276a1a781967182717341719032702160612032106094706276a1403171902160a6b963946194609470627691439196719031 box27519_11_gram8_run0_eq (box27519_11_gram8_run32_eq)

def box27519_11_gram8 : Tree 12 := .close 52 0xa48686a4a684867286a176a1a671a7618261862176217190974021303210a6b986a1a67196317190327021303210a6b986726372706276a1a781967182717341719032702160612032106094706276a1403171902160a6b963946194609470627691439196719031
private theorem box27519_11_gram8_checked : box27519_11_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27519_11_gram8_run (by decide +kernel)

def box27519_11_gram6 : Tree 12 := .split 1 0xba95 1 9 (104070326483395) box27519_11_gram7 box27519_11_gram8
private theorem box27519_11_gram6_checked : box27519_11_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27519_11_gram6_run box27519_11_gram6_left_eq box27519_11_gram6_right_eq box27519_11_gram7_checked box27519_11_gram8_checked

private def box27519_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram5_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_11_gram9_run0 : Option (Grid 12) := box27519_11_gram9_run0Rows.map Grid.ofRows
private theorem box27519_11_gram9_run0_eq : (box27519_11_gram5_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_11_gram9_run0 := by decide +kernel

private theorem box27519_11_gram9_run : box27519_11_gram5_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_11_gram9_run0 :=
  box27519_11_gram9_run0_eq

def box27519_11_gram9 : Tree 12 := .close 1 0xba95
private theorem box27519_11_gram9_checked : box27519_11_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_11_gram9_run (by decide +kernel)

def box27519_11_gram5 : Tree 12 := .split 11 0x60212160706260212160609476919671403171944391 5 9 (-61883687697812) box27519_11_gram6 box27519_11_gram9
private theorem box27519_11_gram5_checked : box27519_11_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27519_11_gram5_run box27519_11_gram5_left_eq box27519_11_gram5_right_eq box27519_11_gram6_checked box27519_11_gram9_checked

private def box27519_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram4_right.bind (run row27519Orientation.signs 25 0x213032102130321032707062b8a176a171a46194a7648193915376a1a6718641216095baa6b9b8a9b1a9609496b198a1ba91))).map Grid.toRows)
private def box27519_11_gram10_run0 : Option (Grid 12) := box27519_11_gram10_run0Rows.map Grid.ofRows
private theorem box27519_11_gram10_run0_eq : (box27519_11_gram4_right.bind (run row27519Orientation.signs 25 0x213032102130321032707062b8a176a171a46194a7648193915376a1a6718641216095baa6b9b8a9b1a9609496b198a1ba91)) = box27519_11_gram10_run0 := by decide +kernel

private theorem box27519_11_gram10_run : box27519_11_gram4_right.bind (run row27519Orientation.signs 25 0x213032102130321032707062b8a176a171a46194a7648193915376a1a6718641216095baa6b9b8a9b1a9609496b198a1ba91) = box27519_11_gram10_run0 :=
  box27519_11_gram10_run0_eq

private def box27519_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram10_run0 0 0 5 9 (-62712390031749) false).map Grid.toRows)
private def box27519_11_gram10_left : Option (Grid 12) := box27519_11_gram10_leftRows.map Grid.ofRows
private theorem box27519_11_gram10_left_eq : splitChild? row27519Orientation.signs box27519_11_gram10_run0 0 0 5 9 (-62712390031749) false = box27519_11_gram10_left := by decide +kernel

private def box27519_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_11_gram10_run0 0 0 5 9 (-62712390031749) true).map Grid.toRows)
private def box27519_11_gram10_right : Option (Grid 12) := box27519_11_gram10_rightRows.map Grid.ofRows
private theorem box27519_11_gram10_right_eq : splitChild? row27519Orientation.signs box27519_11_gram10_run0 0 0 5 9 (-62712390031749) true = box27519_11_gram10_right := by decide +kernel

private def box27519_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram10_left.bind (run row27519Orientation.signs 32 0x307273627062763263b132b1b2616021213073206120321076a8218663946094a684a76481938672a6b186b182b132b1b8a14381b281b261984190314395b195a19561948193915321303210))).map Grid.toRows)
private def box27519_11_gram11_run0 : Option (Grid 12) := box27519_11_gram11_run0Rows.map Grid.ofRows
private theorem box27519_11_gram11_run0_eq : (box27519_11_gram10_left.bind (run row27519Orientation.signs 32 0x307273627062763263b132b1b2616021213073206120321076a8218663946094a684a76481938672a6b186b182b132b1b8a14381b281b261984190314395b195a19561948193915321303210)) = box27519_11_gram11_run0 := by decide +kernel

private def box27519_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram11_run0.bind (run row27519Orientation.signs 6 0x307273627062763263b132b1))).map Grid.toRows)
private def box27519_11_gram11_run32 : Option (Grid 12) := box27519_11_gram11_run32Rows.map Grid.ofRows
private theorem box27519_11_gram11_run32_eq : (box27519_11_gram11_run0.bind (run row27519Orientation.signs 6 0x307273627062763263b132b1)) = box27519_11_gram11_run32 := by decide +kernel

private theorem box27519_11_gram11_run : box27519_11_gram10_left.bind (run row27519Orientation.signs 38 0x307273627062763263b132b1b2616021213073206120321076a8218663946094a684a76481938672a6b186b182b132b1b8a14381b281b261984190314395b195a19561948193915321303210) = box27519_11_gram11_run32 :=
  run_from_eq row27519Orientation.signs 32 6 0x307273627062763263b132b1b2616021213073206120321076a8218663946094a684a76481938672a6b186b182b132b1b8a14381b281b261984190314395b195a19561948193915321303210 box27519_11_gram11_run0_eq (box27519_11_gram11_run32_eq)

def box27519_11_gram11 : Tree 12 := .close 38 0x307273627062763263b132b1b2616021213073206120321076a8218663946094a684a76481938672a6b186b182b132b1b8a14381b281b261984190314395b195a19561948193915321303210
private theorem box27519_11_gram11_checked : box27519_11_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27519_11_gram11_run (by decide +kernel)

private def box27519_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_11_gram10_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_11_gram12_run0 : Option (Grid 12) := box27519_11_gram12_run0Rows.map Grid.ofRows
private theorem box27519_11_gram12_run0_eq : (box27519_11_gram10_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_11_gram12_run0 := by decide +kernel

private theorem box27519_11_gram12_run : box27519_11_gram10_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_11_gram12_run0 :=
  box27519_11_gram12_run0_eq

def box27519_11_gram12 : Tree 12 := .close 1 0xba95
private theorem box27519_11_gram12_checked : box27519_11_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_11_gram12_run (by decide +kernel)

def box27519_11_gram10 : Tree 12 := .split 25 0x213032102130321032707062b8a176a171a46194a7648193915376a1a6718641216095baa6b9b8a9b1a9609496b198a1ba91 5 9 (-62712390031749) box27519_11_gram11 box27519_11_gram12
private theorem box27519_11_gram10_checked : box27519_11_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27519_11_gram10_run box27519_11_gram10_left_eq box27519_11_gram10_right_eq box27519_11_gram11_checked box27519_11_gram12_checked

def box27519_11_gram4 : Tree 12 := .split 0 0x0 1 9 (137583243209660) box27519_11_gram5 box27519_11_gram10
private theorem box27519_11_gram4_checked : box27519_11_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_11_gram4_run box27519_11_gram4_left_eq box27519_11_gram4_right_eq box27519_11_gram5_checked box27519_11_gram10_checked

def box27519_11_gram0 : Tree 12 := .split 13 0xa784a1847184917484a1a18484a1a184718484a1a18484a14381 5 9 (-98271404990526) box27519_11_gram1 box27519_11_gram4
private theorem box27519_11_gram0_checked : box27519_11_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_11_start = true :=
  Tree.checkToFrom_split_eq box27519_11_gram0_run box27519_11_gram0_left_eq box27519_11_gram0_right_eq box27519_11_gram1_checked box27519_11_gram4_checked

def box27519_11 : CoherenceTree 12 := .box box27519_11_gram0

theorem box27519_11_checked : box27519_11.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27519_11_gram0)
    box27519_11_start_eq box27519_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
