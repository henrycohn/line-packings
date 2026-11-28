module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds

/-! # Gram checks for row 12077 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram1_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_9_gram2_run0 : Option (Grid 12) := box12077_9_gram2_run0Rows.map Grid.ofRows
private theorem box12077_9_gram2_run0_eq : (box12077_9_gram1_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_9_gram2_run0 := by decide +kernel

private theorem box12077_9_gram2_run : box12077_9_gram1_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_9_gram2_run0 :=
  box12077_9_gram2_run0_eq

private def box12077_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram2_run0 0 0 10 11 (-161441033371360) false).map Grid.toRows)
private def box12077_9_gram2_left : Option (Grid 12) := box12077_9_gram2_leftRows.map Grid.ofRows
private theorem box12077_9_gram2_left_eq : splitChild? row12077Orientation.signs box12077_9_gram2_run0 0 0 10 11 (-161441033371360) false = box12077_9_gram2_left := by decide +kernel

private def box12077_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram2_run0 0 0 10 11 (-161441033371360) true).map Grid.toRows)
private def box12077_9_gram2_right : Option (Grid 12) := box12077_9_gram2_rightRows.map Grid.ofRows
private theorem box12077_9_gram2_right_eq : splitChild? row12077Orientation.signs box12077_9_gram2_run0 0 0 10 11 (-161441033371360) true = box12077_9_gram2_right := by decide +kernel

private theorem box12077_9_gram3_run : box12077_9_gram2_left.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram2_left :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram2_left

private def box12077_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram2_left 0 0 8 10 (-160649832626974) false).map Grid.toRows)
private def box12077_9_gram3_left : Option (Grid 12) := box12077_9_gram3_leftRows.map Grid.ofRows
private theorem box12077_9_gram3_left_eq : splitChild? row12077Orientation.signs box12077_9_gram2_left 0 0 8 10 (-160649832626974) false = box12077_9_gram3_left := by decide +kernel

private def box12077_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram2_left 0 0 8 10 (-160649832626974) true).map Grid.toRows)
private def box12077_9_gram3_right : Option (Grid 12) := box12077_9_gram3_rightRows.map Grid.ofRows
private theorem box12077_9_gram3_right_eq : splitChild? row12077Orientation.signs box12077_9_gram2_left 0 0 8 10 (-160649832626974) true = box12077_9_gram3_right := by decide +kernel

private def box12077_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12077_9_gram4_run0 : Option (Grid 12) := box12077_9_gram4_run0Rows.map Grid.ofRows
private theorem box12077_9_gram4_run0_eq : (box12077_9_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8)) = box12077_9_gram4_run0 := by decide +kernel

private theorem box12077_9_gram4_run : box12077_9_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8) = box12077_9_gram4_run0 :=
  box12077_9_gram4_run0_eq

def box12077_9_gram4 : Tree 12 := .close 1 0xb4a8
private theorem box12077_9_gram4_checked : box12077_9_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram4_run (by decide +kernel)

private def box12077_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram3_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_9_gram5_run0 : Option (Grid 12) := box12077_9_gram5_run0Rows.map Grid.ofRows
private theorem box12077_9_gram5_run0_eq : (box12077_9_gram3_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_9_gram5_run0 := by decide +kernel

private theorem box12077_9_gram5_run : box12077_9_gram3_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_9_gram5_run0 :=
  box12077_9_gram5_run0_eq

private def box12077_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram5_run0 0 0 10 11 (-184461637789601) false).map Grid.toRows)
private def box12077_9_gram5_left : Option (Grid 12) := box12077_9_gram5_leftRows.map Grid.ofRows
private theorem box12077_9_gram5_left_eq : splitChild? row12077Orientation.signs box12077_9_gram5_run0 0 0 10 11 (-184461637789601) false = box12077_9_gram5_left := by decide +kernel

private def box12077_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram5_run0 0 0 10 11 (-184461637789601) true).map Grid.toRows)
private def box12077_9_gram5_right : Option (Grid 12) := box12077_9_gram5_rightRows.map Grid.ofRows
private theorem box12077_9_gram5_right_eq : splitChild? row12077Orientation.signs box12077_9_gram5_run0 0 0 10 11 (-184461637789601) true = box12077_9_gram5_right := by decide +kernel

private def box12077_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram5_left.bind (run row12077Orientation.signs 32 0xa641a6212130321061b921a991b8a9b7a1b7b1a7b1a4a1646183816361306398a1b7b194a194608497b38193b173917393b8a9b7b3a793b6a3b7b3a7a68484b964b9a9b8a6b8a3b8b4a8a3b7b3a7))).map Grid.toRows)
private def box12077_9_gram6_run0 : Option (Grid 12) := box12077_9_gram6_run0Rows.map Grid.ofRows
private theorem box12077_9_gram6_run0_eq : (box12077_9_gram5_left.bind (run row12077Orientation.signs 32 0xa641a6212130321061b921a991b8a9b7a1b7b1a7b1a4a1646183816361306398a1b7b194a194608497b38193b173917393b8a9b7b3a793b6a3b7b3a7a68484b964b9a9b8a6b8a3b8b4a8a3b7b3a7)) = box12077_9_gram6_run0 := by decide +kernel

private def box12077_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram6_run0.bind (run row12077Orientation.signs 7 0xa641a6212130321061b921a991b8))).map Grid.toRows)
private def box12077_9_gram6_run32 : Option (Grid 12) := box12077_9_gram6_run32Rows.map Grid.ofRows
private theorem box12077_9_gram6_run32_eq : (box12077_9_gram6_run0.bind (run row12077Orientation.signs 7 0xa641a6212130321061b921a991b8)) = box12077_9_gram6_run32 := by decide +kernel

private theorem box12077_9_gram6_run : box12077_9_gram5_left.bind (run row12077Orientation.signs 39 0xa641a6212130321061b921a991b8a9b7a1b7b1a7b1a4a1646183816361306398a1b7b194a194608497b38193b173917393b8a9b7b3a793b6a3b7b3a7a68484b964b9a9b8a6b8a3b8b4a8a3b7b3a7) = box12077_9_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0xa641a6212130321061b921a991b8a9b7a1b7b1a7b1a4a1646183816361306398a1b7b194a194608497b38193b173917393b8a9b7b3a793b6a3b7b3a7a68484b964b9a9b8a6b8a3b8b4a8a3b7b3a7 box12077_9_gram6_run0_eq (box12077_9_gram6_run32_eq)

def box12077_9_gram6 : Tree 12 := .close 39 0xa641a6212130321061b921a991b8a9b7a1b7b1a7b1a4a1646183816361306398a1b7b194a194608497b38193b173917393b8a9b7b3a793b6a3b7b3a7a68484b964b9a9b8a6b8a3b8b4a8a3b7b3a7
private theorem box12077_9_gram6_checked : box12077_9_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram6_run (by decide +kernel)

private def box12077_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram5_right.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7))).map Grid.toRows)
private def box12077_9_gram7_run0 : Option (Grid 12) := box12077_9_gram7_run0Rows.map Grid.ofRows
private theorem box12077_9_gram7_run0_eq : (box12077_9_gram5_right.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7)) = box12077_9_gram7_run0 := by decide +kernel

private theorem box12077_9_gram7_run : box12077_9_gram5_right.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7) = box12077_9_gram7_run0 :=
  box12077_9_gram7_run0_eq

private def box12077_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram7_run0 0 0 8 10 (-137761094999464) false).map Grid.toRows)
private def box12077_9_gram7_left : Option (Grid 12) := box12077_9_gram7_leftRows.map Grid.ofRows
private theorem box12077_9_gram7_left_eq : splitChild? row12077Orientation.signs box12077_9_gram7_run0 0 0 8 10 (-137761094999464) false = box12077_9_gram7_left := by decide +kernel

private def box12077_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram7_run0 0 0 8 10 (-137761094999464) true).map Grid.toRows)
private def box12077_9_gram7_right : Option (Grid 12) := box12077_9_gram7_rightRows.map Grid.ofRows
private theorem box12077_9_gram7_right_eq : splitChild? row12077Orientation.signs box12077_9_gram7_run0 0 0 8 10 (-137761094999464) true = box12077_9_gram7_right := by decide +kernel

private def box12077_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram7_left.bind (run row12077Orientation.signs 27 0x65323241213042b965b843b86398b3a793b632a6b2864286a685a684b5a3b5836583b26384b963b8b4a853a8a3b7b3a782a5a385a285))).map Grid.toRows)
private def box12077_9_gram8_run0 : Option (Grid 12) := box12077_9_gram8_run0Rows.map Grid.ofRows
private theorem box12077_9_gram8_run0_eq : (box12077_9_gram7_left.bind (run row12077Orientation.signs 27 0x65323241213042b965b843b86398b3a793b632a6b2864286a685a684b5a3b5836583b26384b963b8b4a853a8a3b7b3a782a5a385a285)) = box12077_9_gram8_run0 := by decide +kernel

private theorem box12077_9_gram8_run : box12077_9_gram7_left.bind (run row12077Orientation.signs 27 0x65323241213042b965b843b86398b3a793b632a6b2864286a685a684b5a3b5836583b26384b963b8b4a853a8a3b7b3a782a5a385a285) = box12077_9_gram8_run0 :=
  box12077_9_gram8_run0_eq

def box12077_9_gram8 : Tree 12 := .close 27 0x65323241213042b965b843b86398b3a793b632a6b2864286a685a684b5a3b5836583b26384b963b8b4a853a8a3b7b3a782a5a385a285
private theorem box12077_9_gram8_checked : box12077_9_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram8_run (by decide +kernel)

private def box12077_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram7_right.bind (run row12077Orientation.signs 3 0x97baa6b9a9b8))).map Grid.toRows)
private def box12077_9_gram9_run0 : Option (Grid 12) := box12077_9_gram9_run0Rows.map Grid.ofRows
private theorem box12077_9_gram9_run0_eq : (box12077_9_gram7_right.bind (run row12077Orientation.signs 3 0x97baa6b9a9b8)) = box12077_9_gram9_run0 := by decide +kernel

private theorem box12077_9_gram9_run : box12077_9_gram7_right.bind (run row12077Orientation.signs 3 0x97baa6b9a9b8) = box12077_9_gram9_run0 :=
  box12077_9_gram9_run0_eq

private def box12077_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram9_run0 0 0 10 11 (-172951335580481) false).map Grid.toRows)
private def box12077_9_gram9_left : Option (Grid 12) := box12077_9_gram9_leftRows.map Grid.ofRows
private theorem box12077_9_gram9_left_eq : splitChild? row12077Orientation.signs box12077_9_gram9_run0 0 0 10 11 (-172951335580481) false = box12077_9_gram9_left := by decide +kernel

private def box12077_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram9_run0 0 0 10 11 (-172951335580481) true).map Grid.toRows)
private def box12077_9_gram9_right : Option (Grid 12) := box12077_9_gram9_rightRows.map Grid.ofRows
private theorem box12077_9_gram9_right_eq : splitChild? row12077Orientation.signs box12077_9_gram9_run0 0 0 10 11 (-172951335580481) true = box12077_9_gram9_right := by decide +kernel

private def box12077_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram9_left.bind (run row12077Orientation.signs 32 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b893b8b5a8b3a7219793b682a6b586a685a194b17391a22130321072a965a8a3b7b3a72197a295a194918465a3817397ba87ba84b9b4a972a9a9b8a6b8a3b853a8))).map Grid.toRows)
private def box12077_9_gram10_run0 : Option (Grid 12) := box12077_9_gram10_run0Rows.map Grid.ofRows
private theorem box12077_9_gram10_run0_eq : (box12077_9_gram9_left.bind (run row12077Orientation.signs 32 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b893b8b5a8b3a7219793b682a6b586a685a194b17391a22130321072a965a8a3b7b3a72197a295a194918465a3817397ba87ba84b9b4a972a9a9b8a6b8a3b853a8)) = box12077_9_gram10_run0 := by decide +kernel

private def box12077_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram10_run0.bind (run row12077Orientation.signs 28 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b8))).map Grid.toRows)
private def box12077_9_gram10_run32 : Option (Grid 12) := box12077_9_gram10_run32Rows.map Grid.ofRows
private theorem box12077_9_gram10_run32_eq : (box12077_9_gram10_run0.bind (run row12077Orientation.signs 28 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b8)) = box12077_9_gram10_run32 := by decide +kernel

private theorem box12077_9_gram10_run : box12077_9_gram9_left.bind (run row12077Orientation.signs 60 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b893b8b5a8b3a7219793b682a6b586a685a194b17391a22130321072a965a8a3b7b3a72197a295a194918465a3817397ba87ba84b9b4a972a9a9b8a6b8a3b853a8) = box12077_9_gram10_run32 :=
  run_from_eq row12077Orientation.signs 32 28 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b893b8b5a8b3a7219793b682a6b586a685a194b17391a22130321072a965a8a3b7b3a72197a295a194918465a3817397ba87ba84b9b4a972a9a9b8a6b8a3b853a8 box12077_9_gram10_run0_eq (box12077_9_gram10_run32_eq)

def box12077_9_gram10 : Tree 12 := .close 60 0x312021a9a1b7b1a792b632a6b194a1646183b26391a26130213032106398219792b6b286b295a29582957295a194819391a22130321095b893b8b5a8b3a7219793b682a6b586a685a194b17391a22130321072a965a8a3b7b3a72197a295a194918465a3817397ba87ba84b9b4a972a9a9b8a6b8a3b853a8
private theorem box12077_9_gram10_checked : box12077_9_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram10_run (by decide +kernel)

private def box12077_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram9_right.bind (run row12077Orientation.signs 29 0x312032a8a3b7b3a7219792b682b6b286b295a29582957295a38595b853b8b5a892b6b586b28672a965a882a6a295a68565a397baa9b8a6b853a8))).map Grid.toRows)
private def box12077_9_gram11_run0 : Option (Grid 12) := box12077_9_gram11_run0Rows.map Grid.ofRows
private theorem box12077_9_gram11_run0_eq : (box12077_9_gram9_right.bind (run row12077Orientation.signs 29 0x312032a8a3b7b3a7219792b682b6b286b295a29582957295a38595b853b8b5a892b6b586b28672a965a882a6a295a68565a397baa9b8a6b853a8)) = box12077_9_gram11_run0 := by decide +kernel

private theorem box12077_9_gram11_run : box12077_9_gram9_right.bind (run row12077Orientation.signs 29 0x312032a8a3b7b3a7219792b682b6b286b295a29582957295a38595b853b8b5a892b6b586b28672a965a882a6a295a68565a397baa9b8a6b853a8) = box12077_9_gram11_run0 :=
  box12077_9_gram11_run0_eq

def box12077_9_gram11 : Tree 12 := .close 29 0x312032a8a3b7b3a7219792b682b6b286b295a29582957295a38595b853b8b5a892b6b586b28672a965a882a6a295a68565a397baa9b8a6b853a8
private theorem box12077_9_gram11_checked : box12077_9_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram11_run (by decide +kernel)

def box12077_9_gram9 : Tree 12 := .split 3 0x97baa6b9a9b8 10 11 (-172951335580481) box12077_9_gram10 box12077_9_gram11
private theorem box12077_9_gram9_checked : box12077_9_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram9_run box12077_9_gram9_left_eq box12077_9_gram9_right_eq box12077_9_gram10_checked box12077_9_gram11_checked

def box12077_9_gram7 : Tree 12 := .split 3 0xa3b7b3a7a3b7 8 10 (-137761094999464) box12077_9_gram8 box12077_9_gram9
private theorem box12077_9_gram7_checked : box12077_9_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram7_run box12077_9_gram7_left_eq box12077_9_gram7_right_eq box12077_9_gram8_checked box12077_9_gram9_checked

def box12077_9_gram5 : Tree 12 := .split 1 0xa285 10 11 (-184461637789601) box12077_9_gram6 box12077_9_gram7
private theorem box12077_9_gram5_checked : box12077_9_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram5_run box12077_9_gram5_left_eq box12077_9_gram5_right_eq box12077_9_gram6_checked box12077_9_gram7_checked

def box12077_9_gram3 : Tree 12 := .split 0 0x0 8 10 (-160649832626974) box12077_9_gram4 box12077_9_gram5
private theorem box12077_9_gram3_checked : box12077_9_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram3_run box12077_9_gram3_left_eq box12077_9_gram3_right_eq box12077_9_gram4_checked box12077_9_gram5_checked

private theorem box12077_9_gram12_run : box12077_9_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram2_right

private def box12077_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram2_right 0 0 8 10 (-160649832626974) false).map Grid.toRows)
private def box12077_9_gram12_left : Option (Grid 12) := box12077_9_gram12_leftRows.map Grid.ofRows
private theorem box12077_9_gram12_left_eq : splitChild? row12077Orientation.signs box12077_9_gram2_right 0 0 8 10 (-160649832626974) false = box12077_9_gram12_left := by decide +kernel

private def box12077_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram2_right 0 0 8 10 (-160649832626974) true).map Grid.toRows)
private def box12077_9_gram12_right : Option (Grid 12) := box12077_9_gram12_rightRows.map Grid.ofRows
private theorem box12077_9_gram12_right_eq : splitChild? row12077Orientation.signs box12077_9_gram2_right 0 0 8 10 (-160649832626974) true = box12077_9_gram12_right := by decide +kernel

private def box12077_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram12_left.bind (run row12077Orientation.signs 32 0xa16361a2a192a362913232412130321042a921a943b8b3a793b692b632a64286a295a385a684a16391a26130a6b984b9b2a9a9b863b8b4a853a8b3a7b28682a5a295a985a385))).map Grid.toRows)
private def box12077_9_gram13_run0 : Option (Grid 12) := box12077_9_gram13_run0Rows.map Grid.ofRows
private theorem box12077_9_gram13_run0_eq : (box12077_9_gram12_left.bind (run row12077Orientation.signs 32 0xa16361a2a192a362913232412130321042a921a943b8b3a793b692b632a64286a295a385a684a16391a26130a6b984b9b2a9a9b863b8b4a853a8b3a7b28682a5a295a985a385)) = box12077_9_gram13_run0 := by decide +kernel

private def box12077_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram13_run0.bind (run row12077Orientation.signs 3 0xa16361a2a192))).map Grid.toRows)
private def box12077_9_gram13_run32 : Option (Grid 12) := box12077_9_gram13_run32Rows.map Grid.ofRows
private theorem box12077_9_gram13_run32_eq : (box12077_9_gram13_run0.bind (run row12077Orientation.signs 3 0xa16361a2a192)) = box12077_9_gram13_run32 := by decide +kernel

private theorem box12077_9_gram13_run : box12077_9_gram12_left.bind (run row12077Orientation.signs 35 0xa16361a2a192a362913232412130321042a921a943b8b3a793b692b632a64286a295a385a684a16391a26130a6b984b9b2a9a9b863b8b4a853a8b3a7b28682a5a295a985a385) = box12077_9_gram13_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0xa16361a2a192a362913232412130321042a921a943b8b3a793b692b632a64286a295a385a684a16391a26130a6b984b9b2a9a9b863b8b4a853a8b3a7b28682a5a295a985a385 box12077_9_gram13_run0_eq (box12077_9_gram13_run32_eq)

def box12077_9_gram13 : Tree 12 := .close 35 0xa16361a2a192a362913232412130321042a921a943b8b3a793b692b632a64286a295a385a684a16391a26130a6b984b9b2a9a9b863b8b4a853a8b3a7b28682a5a295a985a385
private theorem box12077_9_gram13_checked : box12077_9_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram13_run (by decide +kernel)

private def box12077_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram12_right.bind (run row12077Orientation.signs 3 0xa685a385a285))).map Grid.toRows)
private def box12077_9_gram14_run0 : Option (Grid 12) := box12077_9_gram14_run0Rows.map Grid.ofRows
private theorem box12077_9_gram14_run0_eq : (box12077_9_gram12_right.bind (run row12077Orientation.signs 3 0xa685a385a285)) = box12077_9_gram14_run0 := by decide +kernel

private theorem box12077_9_gram14_run : box12077_9_gram12_right.bind (run row12077Orientation.signs 3 0xa685a385a285) = box12077_9_gram14_run0 :=
  box12077_9_gram14_run0_eq

private def box12077_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram14_run0 0 0 10 11 (-138420428953119) false).map Grid.toRows)
private def box12077_9_gram14_left : Option (Grid 12) := box12077_9_gram14_leftRows.map Grid.ofRows
private theorem box12077_9_gram14_left_eq : splitChild? row12077Orientation.signs box12077_9_gram14_run0 0 0 10 11 (-138420428953119) false = box12077_9_gram14_left := by decide +kernel

private def box12077_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram14_run0 0 0 10 11 (-138420428953119) true).map Grid.toRows)
private def box12077_9_gram14_right : Option (Grid 12) := box12077_9_gram14_rightRows.map Grid.ofRows
private theorem box12077_9_gram14_right_eq : splitChild? row12077Orientation.signs box12077_9_gram14_run0 0 0 10 11 (-138420428953119) true = box12077_9_gram14_right := by decide +kernel

private def box12077_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7))).map Grid.toRows)
private def box12077_9_gram15_run0 : Option (Grid 12) := box12077_9_gram15_run0Rows.map Grid.ofRows
private theorem box12077_9_gram15_run0_eq : (box12077_9_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7)) = box12077_9_gram15_run0 := by decide +kernel

private theorem box12077_9_gram15_run : box12077_9_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7) = box12077_9_gram15_run0 :=
  box12077_9_gram15_run0_eq

private def box12077_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram15_run0 0 0 8 10 (-137761094999464) false).map Grid.toRows)
private def box12077_9_gram15_left : Option (Grid 12) := box12077_9_gram15_leftRows.map Grid.ofRows
private theorem box12077_9_gram15_left_eq : splitChild? row12077Orientation.signs box12077_9_gram15_run0 0 0 8 10 (-137761094999464) false = box12077_9_gram15_left := by decide +kernel

private def box12077_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram15_run0 0 0 8 10 (-137761094999464) true).map Grid.toRows)
private def box12077_9_gram15_right : Option (Grid 12) := box12077_9_gram15_rightRows.map Grid.ofRows
private theorem box12077_9_gram15_right_eq : splitChild? row12077Orientation.signs box12077_9_gram15_run0 0 0 8 10 (-137761094999464) true = box12077_9_gram15_right := by decide +kernel

private def box12077_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram15_left.bind (run row12077Orientation.signs 32 0x309890b580b5b063905350626052903195b865b893b853b850b8b5a8639893b6b084608465b3b5a3b583b063403184b9b4a9a9b8a3b863b853a8b3a743a6a685a385))).map Grid.toRows)
private def box12077_9_gram16_run0 : Option (Grid 12) := box12077_9_gram16_run0Rows.map Grid.ofRows
private theorem box12077_9_gram16_run0_eq : (box12077_9_gram15_left.bind (run row12077Orientation.signs 32 0x309890b580b5b063905350626052903195b865b893b853b850b8b5a8639893b6b084608465b3b5a3b583b063403184b9b4a9a9b8a3b863b853a8b3a743a6a685a385)) = box12077_9_gram16_run0 := by decide +kernel

private def box12077_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram16_run0.bind (run row12077Orientation.signs 1 0x3098))).map Grid.toRows)
private def box12077_9_gram16_run32 : Option (Grid 12) := box12077_9_gram16_run32Rows.map Grid.ofRows
private theorem box12077_9_gram16_run32_eq : (box12077_9_gram16_run0.bind (run row12077Orientation.signs 1 0x3098)) = box12077_9_gram16_run32 := by decide +kernel

private theorem box12077_9_gram16_run : box12077_9_gram15_left.bind (run row12077Orientation.signs 33 0x309890b580b5b063905350626052903195b865b893b853b850b8b5a8639893b6b084608465b3b5a3b583b063403184b9b4a9a9b8a3b863b853a8b3a743a6a685a385) = box12077_9_gram16_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x309890b580b5b063905350626052903195b865b893b853b850b8b5a8639893b6b084608465b3b5a3b583b063403184b9b4a9a9b8a3b863b853a8b3a743a6a685a385 box12077_9_gram16_run0_eq (box12077_9_gram16_run32_eq)

def box12077_9_gram16 : Tree 12 := .close 33 0x309890b580b5b063905350626052903195b865b893b853b850b8b5a8639893b6b084608465b3b5a3b583b063403184b9b4a9a9b8a3b863b853a8b3a743a6a685a385
private theorem box12077_9_gram16_checked : box12077_9_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram16_run (by decide +kernel)

private def box12077_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram15_right.bind (run row12077Orientation.signs 8 0xa8b5b5a8b58665a8a68565a3a6b853a8))).map Grid.toRows)
private def box12077_9_gram17_run0 : Option (Grid 12) := box12077_9_gram17_run0Rows.map Grid.ofRows
private theorem box12077_9_gram17_run0_eq : (box12077_9_gram15_right.bind (run row12077Orientation.signs 8 0xa8b5b5a8b58665a8a68565a3a6b853a8)) = box12077_9_gram17_run0 := by decide +kernel

private theorem box12077_9_gram17_run : box12077_9_gram15_right.bind (run row12077Orientation.signs 8 0xa8b5b5a8b58665a8a68565a3a6b853a8) = box12077_9_gram17_run0 :=
  box12077_9_gram17_run0_eq

def box12077_9_gram17 : Tree 12 := .close 8 0xa8b5b5a8b58665a8a68565a3a6b853a8
private theorem box12077_9_gram17_checked : box12077_9_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram17_run (by decide +kernel)

def box12077_9_gram15 : Tree 12 := .split 3 0xa6b9a9b8a3b7 8 10 (-137761094999464) box12077_9_gram16 box12077_9_gram17
private theorem box12077_9_gram15_checked : box12077_9_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram15_run box12077_9_gram15_left_eq box12077_9_gram15_right_eq box12077_9_gram16_checked box12077_9_gram17_checked

private def box12077_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a6a6b8a6b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_9_gram18_run0 : Option (Grid 12) := box12077_9_gram18_run0Rows.map Grid.ofRows
private theorem box12077_9_gram18_run0_eq : (box12077_9_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a6a6b8a6b982b9b2a9a9b8)) = box12077_9_gram18_run0 := by decide +kernel

private theorem box12077_9_gram18_run : box12077_9_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a6a6b8a6b982b9b2a9a9b8) = box12077_9_gram18_run0 :=
  box12077_9_gram18_run0_eq

def box12077_9_gram18 : Tree 12 := .close 11 0xa098a9b6a8b6a685658282a6a6b8a6b982b9b2a9a9b8
private theorem box12077_9_gram18_checked : box12077_9_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram18_run (by decide +kernel)

def box12077_9_gram14 : Tree 12 := .split 3 0xa685a385a285 10 11 (-138420428953119) box12077_9_gram15 box12077_9_gram18
private theorem box12077_9_gram14_checked : box12077_9_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram14_run box12077_9_gram14_left_eq box12077_9_gram14_right_eq box12077_9_gram15_checked box12077_9_gram18_checked

def box12077_9_gram12 : Tree 12 := .split 0 0x0 8 10 (-160649832626974) box12077_9_gram13 box12077_9_gram14
private theorem box12077_9_gram12_checked : box12077_9_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram12_run box12077_9_gram12_left_eq box12077_9_gram12_right_eq box12077_9_gram13_checked box12077_9_gram14_checked

def box12077_9_gram2 : Tree 12 := .split 1 0x84a5 10 11 (-161441033371360) box12077_9_gram3 box12077_9_gram12
theorem box12077_9_gram2_checked : box12077_9_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram2_run box12077_9_gram2_left_eq box12077_9_gram2_right_eq box12077_9_gram3_checked box12077_9_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
