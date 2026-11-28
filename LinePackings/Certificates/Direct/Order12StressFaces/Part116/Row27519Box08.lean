module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27519_8_start : Option (Grid 12) := box27519_8_startRows.map Grid.ofRows
private theorem box27519_8_start_eq : (some (angleStart row27519Pattern row27519Cuts (206743370393976, 207112806300908))) = box27519_8_start := by decide +kernel

private def box27519_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_start.bind (run row27519Orientation.signs 9 0x9174a184718484a185a4a18484a1a18484a1))).map Grid.toRows)
private def box27519_8_gram0_run0 : Option (Grid 12) := box27519_8_gram0_run0Rows.map Grid.ofRows
private theorem box27519_8_gram0_run0_eq : (box27519_8_start.bind (run row27519Orientation.signs 9 0x9174a184718484a185a4a18484a1a18484a1)) = box27519_8_gram0_run0 := by decide +kernel

private theorem box27519_8_gram0_run : box27519_8_start.bind (run row27519Orientation.signs 9 0x9174a184718484a185a4a18484a1a18484a1) = box27519_8_gram0_run0 :=
  box27519_8_gram0_run0_eq

private def box27519_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram0_run0 0 0 5 9 (-99219380287201) false).map Grid.toRows)
private def box27519_8_gram0_left : Option (Grid 12) := box27519_8_gram0_leftRows.map Grid.ofRows
private theorem box27519_8_gram0_left_eq : splitChild? row27519Orientation.signs box27519_8_gram0_run0 0 0 5 9 (-99219380287201) false = box27519_8_gram0_left := by decide +kernel

private def box27519_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram0_run0 0 0 5 9 (-99219380287201) true).map Grid.toRows)
private def box27519_8_gram0_right : Option (Grid 12) := box27519_8_gram0_rightRows.map Grid.ofRows
private theorem box27519_8_gram0_right_eq : splitChild? row27519Orientation.signs box27519_8_gram0_run0 0 0 5 9 (-99219380287201) true = box27519_8_gram0_right := by decide +kernel

private def box27519_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram0_left.bind (run row27519Orientation.signs 5 0x60949671719498539153))).map Grid.toRows)
private def box27519_8_gram1_run0 : Option (Grid 12) := box27519_8_gram1_run0Rows.map Grid.ofRows
private theorem box27519_8_gram1_run0_eq : (box27519_8_gram0_left.bind (run row27519Orientation.signs 5 0x60949671719498539153)) = box27519_8_gram1_run0 := by decide +kernel

private theorem box27519_8_gram1_run : box27519_8_gram0_left.bind (run row27519Orientation.signs 5 0x60949671719498539153) = box27519_8_gram1_run0 :=
  box27519_8_gram1_run0_eq

private def box27519_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram1_run0 0 0 1 9 (105974483546217) false).map Grid.toRows)
private def box27519_8_gram1_left : Option (Grid 12) := box27519_8_gram1_leftRows.map Grid.ofRows
private theorem box27519_8_gram1_left_eq : splitChild? row27519Orientation.signs box27519_8_gram1_run0 0 0 1 9 (105974483546217) false = box27519_8_gram1_left := by decide +kernel

private def box27519_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram1_run0 0 0 1 9 (105974483546217) true).map Grid.toRows)
private def box27519_8_gram1_right : Option (Grid 12) := box27519_8_gram1_rightRows.map Grid.ofRows
private theorem box27519_8_gram1_right_eq : splitChild? row27519Orientation.signs box27519_8_gram1_run0 0 0 1 9 (105974483546217) true = box27519_8_gram1_right := by decide +kernel

private def box27519_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram1_left.bind (run row27519Orientation.signs 26 0x97417190917097107194718497648193706276917091762071946094718484936072706276914391709196719841903160212160))).map Grid.toRows)
private def box27519_8_gram2_run0 : Option (Grid 12) := box27519_8_gram2_run0Rows.map Grid.ofRows
private theorem box27519_8_gram2_run0_eq : (box27519_8_gram1_left.bind (run row27519Orientation.signs 26 0x97417190917097107194718497648193706276917091762071946094718484936072706276914391709196719841903160212160)) = box27519_8_gram2_run0 := by decide +kernel

private theorem box27519_8_gram2_run : box27519_8_gram1_left.bind (run row27519Orientation.signs 26 0x97417190917097107194718497648193706276917091762071946094718484936072706276914391709196719841903160212160) = box27519_8_gram2_run0 :=
  box27519_8_gram2_run0_eq

def box27519_8_gram2 : Tree 12 := .close 26 0x97417190917097107194718497648193706276917091762071946094718484936072706276914391709196719841903160212160
private theorem box27519_8_gram2_checked : box27519_8_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_8_gram2_run (by decide +kernel)

private def box27519_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram1_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_8_gram3_run0 : Option (Grid 12) := box27519_8_gram3_run0Rows.map Grid.ofRows
private theorem box27519_8_gram3_run0_eq : (box27519_8_gram1_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_8_gram3_run0 := by decide +kernel

private theorem box27519_8_gram3_run : box27519_8_gram1_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_8_gram3_run0 :=
  box27519_8_gram3_run0_eq

def box27519_8_gram3 : Tree 12 := .close 1 0x9051
private theorem box27519_8_gram3_checked : box27519_8_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27519_8_gram3_run (by decide +kernel)

def box27519_8_gram1 : Tree 12 := .split 5 0x60949671719498539153 1 9 (105974483546217) box27519_8_gram2 box27519_8_gram3
private theorem box27519_8_gram1_checked : box27519_8_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_8_gram1_run box27519_8_gram1_left_eq box27519_8_gram1_right_eq box27519_8_gram2_checked box27519_8_gram3_checked

private theorem box27519_8_gram4_run : box27519_8_gram0_right.bind (run row27519Orientation.signs 0 0x0) = box27519_8_gram0_right :=
  run_from_zero row27519Orientation.signs 0 box27519_8_gram0_right

private def box27519_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram0_right 0 0 1 9 (135690975741972) false).map Grid.toRows)
private def box27519_8_gram4_left : Option (Grid 12) := box27519_8_gram4_leftRows.map Grid.ofRows
private theorem box27519_8_gram4_left_eq : splitChild? row27519Orientation.signs box27519_8_gram0_right 0 0 1 9 (135690975741972) false = box27519_8_gram4_left := by decide +kernel

private def box27519_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram0_right 0 0 1 9 (135690975741972) true).map Grid.toRows)
private def box27519_8_gram4_right : Option (Grid 12) := box27519_8_gram4_rightRows.map Grid.ofRows
private theorem box27519_8_gram4_right_eq : splitChild? row27519Orientation.signs box27519_8_gram0_right 0 0 1 9 (135690975741972) true = box27519_8_gram4_right := by decide +kernel

private def box27519_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram4_left.bind (run row27519Orientation.signs 4 0x6094967171949841))).map Grid.toRows)
private def box27519_8_gram5_run0 : Option (Grid 12) := box27519_8_gram5_run0Rows.map Grid.ofRows
private theorem box27519_8_gram5_run0_eq : (box27519_8_gram4_left.bind (run row27519Orientation.signs 4 0x6094967171949841)) = box27519_8_gram5_run0 := by decide +kernel

private theorem box27519_8_gram5_run : box27519_8_gram4_left.bind (run row27519Orientation.signs 4 0x6094967171949841) = box27519_8_gram5_run0 :=
  box27519_8_gram5_run0_eq

private def box27519_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram5_run0 0 0 5 9 (-60725207342647) false).map Grid.toRows)
private def box27519_8_gram5_left : Option (Grid 12) := box27519_8_gram5_leftRows.map Grid.ofRows
private theorem box27519_8_gram5_left_eq : splitChild? row27519Orientation.signs box27519_8_gram5_run0 0 0 5 9 (-60725207342647) false = box27519_8_gram5_left := by decide +kernel

private def box27519_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram5_run0 0 0 5 9 (-60725207342647) true).map Grid.toRows)
private def box27519_8_gram5_right : Option (Grid 12) := box27519_8_gram5_rightRows.map Grid.ofRows
private theorem box27519_8_gram5_right_eq : splitChild? row27519Orientation.signs box27519_8_gram5_run0 0 0 5 9 (-60725207342647) true = box27519_8_gram5_right := by decide +kernel

private def box27519_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram5_left.bind (run row27519Orientation.signs 2 0x65b9ba95))).map Grid.toRows)
private def box27519_8_gram6_run0 : Option (Grid 12) := box27519_8_gram6_run0Rows.map Grid.ofRows
private theorem box27519_8_gram6_run0_eq : (box27519_8_gram5_left.bind (run row27519Orientation.signs 2 0x65b9ba95)) = box27519_8_gram6_run0 := by decide +kernel

private theorem box27519_8_gram6_run : box27519_8_gram5_left.bind (run row27519Orientation.signs 2 0x65b9ba95) = box27519_8_gram6_run0 :=
  box27519_8_gram6_run0_eq

private def box27519_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram6_run0 0 0 1 9 (99980060462504) false).map Grid.toRows)
private def box27519_8_gram6_left : Option (Grid 12) := box27519_8_gram6_leftRows.map Grid.ofRows
private theorem box27519_8_gram6_left_eq : splitChild? row27519Orientation.signs box27519_8_gram6_run0 0 0 1 9 (99980060462504) false = box27519_8_gram6_left := by decide +kernel

private def box27519_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram6_run0 0 0 1 9 (99980060462504) true).map Grid.toRows)
private def box27519_8_gram6_right : Option (Grid 12) := box27519_8_gram6_rightRows.map Grid.ofRows
private theorem box27519_8_gram6_right_eq : splitChild? row27519Orientation.signs box27519_8_gram6_run0 0 0 1 9 (99980060462504) true = box27519_8_gram6_right := by decide +kernel

private def box27519_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram6_left.bind (run row27519Orientation.signs 18 0x706276917091762071946094718484938193607270627691439170919671984198319031))).map Grid.toRows)
private def box27519_8_gram7_run0 : Option (Grid 12) := box27519_8_gram7_run0Rows.map Grid.ofRows
private theorem box27519_8_gram7_run0_eq : (box27519_8_gram6_left.bind (run row27519Orientation.signs 18 0x706276917091762071946094718484938193607270627691439170919671984198319031)) = box27519_8_gram7_run0 := by decide +kernel

private theorem box27519_8_gram7_run : box27519_8_gram6_left.bind (run row27519Orientation.signs 18 0x706276917091762071946094718484938193607270627691439170919671984198319031) = box27519_8_gram7_run0 :=
  box27519_8_gram7_run0_eq

def box27519_8_gram7 : Tree 12 := .close 18 0x706276917091762071946094718484938193607270627691439170919671984198319031
private theorem box27519_8_gram7_checked : box27519_8_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27519_8_gram7_run (by decide +kernel)

private def box27519_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram6_right.bind (run row27519Orientation.signs 32 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210a6b98672637270627691967182717341719032702130612032106394609470628691769196718641403171903270216061206094706298a17691439196719031))).map Grid.toRows)
private def box27519_8_gram8_run0 : Option (Grid 12) := box27519_8_gram8_run0Rows.map Grid.ofRows
private theorem box27519_8_gram8_run0_eq : (box27519_8_gram6_right.bind (run row27519Orientation.signs 32 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210a6b98672637270627691967182717341719032702130612032106394609470628691769196718641403171903270216061206094706298a17691439196719031)) = box27519_8_gram8_run0 := by decide +kernel

private def box27519_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram8_run0.bind (run row27519Orientation.signs 28 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210))).map Grid.toRows)
private def box27519_8_gram8_run32 : Option (Grid 12) := box27519_8_gram8_run32Rows.map Grid.ofRows
private theorem box27519_8_gram8_run32_eq : (box27519_8_gram8_run0.bind (run row27519Orientation.signs 28 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210)) = box27519_8_gram8_run32 := by decide +kernel

private theorem box27519_8_gram8_run : box27519_8_gram6_right.bind (run row27519Orientation.signs 60 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210a6b98672637270627691967182717341719032702130612032106394609470628691769196718641403171903270216061206094706298a17691439196719031) = box27519_8_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 28 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210a6b98672637270627691967182717341719032702130612032106394609470628691769196718641403171903270216061206094706298a17691439196719031 box27519_8_gram8_run0_eq (box27519_8_gram8_run32_eq)

def box27519_8_gram8 : Tree 12 := .close 60 0x428784a686a4a68486a184a1a68182614231862121303210a6b9a165817465b3637286a17691a68196318621632171903270974021303210a6b98672637270627691967182717341719032702130612032106394609470628691769196718641403171903270216061206094706298a17691439196719031
private theorem box27519_8_gram8_checked : box27519_8_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27519_8_gram8_run (by decide +kernel)

def box27519_8_gram6 : Tree 12 := .split 2 0x65b9ba95 1 9 (99980060462504) box27519_8_gram7 box27519_8_gram8
private theorem box27519_8_gram6_checked : box27519_8_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27519_8_gram6_run box27519_8_gram6_left_eq box27519_8_gram6_right_eq box27519_8_gram7_checked box27519_8_gram8_checked

private def box27519_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram5_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_8_gram9_run0 : Option (Grid 12) := box27519_8_gram9_run0Rows.map Grid.ofRows
private theorem box27519_8_gram9_run0_eq : (box27519_8_gram5_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_8_gram9_run0 := by decide +kernel

private theorem box27519_8_gram9_run : box27519_8_gram5_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_8_gram9_run0 :=
  box27519_8_gram9_run0_eq

def box27519_8_gram9 : Tree 12 := .close 1 0xba95
private theorem box27519_8_gram9_checked : box27519_8_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_8_gram9_run (by decide +kernel)

def box27519_8_gram5 : Tree 12 := .split 4 0x6094967171949841 5 9 (-60725207342647) box27519_8_gram6 box27519_8_gram9
private theorem box27519_8_gram5_checked : box27519_8_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27519_8_gram5_run box27519_8_gram5_left_eq box27519_8_gram5_right_eq box27519_8_gram6_checked box27519_8_gram9_checked

private def box27519_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram4_right.bind (run row27519Orientation.signs 6 0xa6b9b8a9609496b198a1ba91))).map Grid.toRows)
private def box27519_8_gram10_run0 : Option (Grid 12) := box27519_8_gram10_run0Rows.map Grid.ofRows
private theorem box27519_8_gram10_run0_eq : (box27519_8_gram4_right.bind (run row27519Orientation.signs 6 0xa6b9b8a9609496b198a1ba91)) = box27519_8_gram10_run0 := by decide +kernel

private theorem box27519_8_gram10_run : box27519_8_gram4_right.bind (run row27519Orientation.signs 6 0xa6b9b8a9609496b198a1ba91) = box27519_8_gram10_run0 :=
  box27519_8_gram10_run0_eq

private def box27519_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram10_run0 0 0 5 9 (-60725207342647) false).map Grid.toRows)
private def box27519_8_gram10_left : Option (Grid 12) := box27519_8_gram10_leftRows.map Grid.ofRows
private theorem box27519_8_gram10_left_eq : splitChild? row27519Orientation.signs box27519_8_gram10_run0 0 0 5 9 (-60725207342647) false = box27519_8_gram10_left := by decide +kernel

private def box27519_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_8_gram10_run0 0 0 5 9 (-60725207342647) true).map Grid.toRows)
private def box27519_8_gram10_right : Option (Grid 12) := box27519_8_gram10_rightRows.map Grid.ofRows
private theorem box27519_8_gram10_right_eq : splitChild? row27519Orientation.signs box27519_8_gram10_run0 0 0 5 9 (-60725207342647) true = box27519_8_gram10_right := by decide +kernel

private def box27519_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram10_left.bind (run row27519Orientation.signs 32 0xa48784a6a764a6818621213032108261327021608672706286b176a1602121606094a78471848193a6b182b1b8a184a1b2619841864190316021b195a1956194819391532160))).map Grid.toRows)
private def box27519_8_gram11_run0 : Option (Grid 12) := box27519_8_gram11_run0Rows.map Grid.ofRows
private theorem box27519_8_gram11_run0_eq : (box27519_8_gram10_left.bind (run row27519Orientation.signs 32 0xa48784a6a764a6818621213032108261327021608672706286b176a1602121606094a78471848193a6b182b1b8a184a1b2619841864190316021b195a1956194819391532160)) = box27519_8_gram11_run0 := by decide +kernel

private def box27519_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram11_run0.bind (run row27519Orientation.signs 3 0xa48784a6a764))).map Grid.toRows)
private def box27519_8_gram11_run32 : Option (Grid 12) := box27519_8_gram11_run32Rows.map Grid.ofRows
private theorem box27519_8_gram11_run32_eq : (box27519_8_gram11_run0.bind (run row27519Orientation.signs 3 0xa48784a6a764)) = box27519_8_gram11_run32 := by decide +kernel

private theorem box27519_8_gram11_run : box27519_8_gram10_left.bind (run row27519Orientation.signs 35 0xa48784a6a764a6818621213032108261327021608672706286b176a1602121606094a78471848193a6b182b1b8a184a1b2619841864190316021b195a1956194819391532160) = box27519_8_gram11_run32 :=
  run_from_eq row27519Orientation.signs 32 3 0xa48784a6a764a6818621213032108261327021608672706286b176a1602121606094a78471848193a6b182b1b8a184a1b2619841864190316021b195a1956194819391532160 box27519_8_gram11_run0_eq (box27519_8_gram11_run32_eq)

def box27519_8_gram11 : Tree 12 := .close 35 0xa48784a6a764a6818621213032108261327021608672706286b176a1602121606094a78471848193a6b182b1b8a184a1b2619841864190316021b195a1956194819391532160
private theorem box27519_8_gram11_checked : box27519_8_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27519_8_gram11_run (by decide +kernel)

private def box27519_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_8_gram10_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_8_gram12_run0 : Option (Grid 12) := box27519_8_gram12_run0Rows.map Grid.ofRows
private theorem box27519_8_gram12_run0_eq : (box27519_8_gram10_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_8_gram12_run0 := by decide +kernel

private theorem box27519_8_gram12_run : box27519_8_gram10_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_8_gram12_run0 :=
  box27519_8_gram12_run0_eq

def box27519_8_gram12 : Tree 12 := .close 1 0xba95
private theorem box27519_8_gram12_checked : box27519_8_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_8_gram12_run (by decide +kernel)

def box27519_8_gram10 : Tree 12 := .split 6 0xa6b9b8a9609496b198a1ba91 5 9 (-60725207342647) box27519_8_gram11 box27519_8_gram12
private theorem box27519_8_gram10_checked : box27519_8_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27519_8_gram10_run box27519_8_gram10_left_eq box27519_8_gram10_right_eq box27519_8_gram11_checked box27519_8_gram12_checked

def box27519_8_gram4 : Tree 12 := .split 0 0x0 1 9 (135690975741972) box27519_8_gram5 box27519_8_gram10
private theorem box27519_8_gram4_checked : box27519_8_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_8_gram4_run box27519_8_gram4_left_eq box27519_8_gram4_right_eq box27519_8_gram5_checked box27519_8_gram10_checked

def box27519_8_gram0 : Tree 12 := .split 9 0x9174a184718484a185a4a18484a1a18484a1 5 9 (-99219380287201) box27519_8_gram1 box27519_8_gram4
private theorem box27519_8_gram0_checked : box27519_8_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_8_start = true :=
  Tree.checkToFrom_split_eq box27519_8_gram0_run box27519_8_gram0_left_eq box27519_8_gram0_right_eq box27519_8_gram1_checked box27519_8_gram4_checked

def box27519_8 : CoherenceTree 12 := .box box27519_8_gram0

theorem box27519_8_checked : box27519_8.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27519_8_gram0)
    box27519_8_start_eq box27519_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
