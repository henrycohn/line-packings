module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box5375_14_start : Option (Grid 12) := box5375_14_startRows.map Grid.ofRows
private theorem box5375_14_start_eq : (some (angleStart row5375Pattern row5375Cuts (208959985835573, 209329421742506))) = box5375_14_start := by decide +kernel

private def box5375_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_start.bind (run row5375Orientation.signs 8 0xb37632612130b4a874a8ba87b0735163326140315120))).map Grid.toRows)
private def box5375_14_gram0_run0 : Option (Grid 12) := box5375_14_gram0_run0Rows.map Grid.ofRows
private theorem box5375_14_gram0_run0_eq : (box5375_14_start.bind (run row5375Orientation.signs 8 0xb37632612130b4a874a8ba87b0735163326140315120)) = box5375_14_gram0_run0 := by decide +kernel

private def box5375_14_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram0_run0.bind (run row5375Orientation.signs 3 0xb37632612130))).map Grid.toRows)
private def box5375_14_gram0_run8 : Option (Grid 12) := box5375_14_gram0_run8Rows.map Grid.ofRows
private theorem box5375_14_gram0_run8_eq : (box5375_14_gram0_run0.bind (run row5375Orientation.signs 3 0xb37632612130)) = box5375_14_gram0_run8 := by decide +kernel

private theorem box5375_14_gram0_run : box5375_14_start.bind (run row5375Orientation.signs 11 0xb37632612130b4a874a8ba87b0735163326140315120) = box5375_14_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0xb37632612130b4a874a8ba87b0735163326140315120 box5375_14_gram0_run0_eq (box5375_14_gram0_run8_eq)

private def box5375_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram0_run8 0 0 6 8 (-119053892000608) false).map Grid.toRows)
private def box5375_14_gram0_left : Option (Grid 12) := box5375_14_gram0_leftRows.map Grid.ofRows
private theorem box5375_14_gram0_left_eq : splitChild? row5375Orientation.signs box5375_14_gram0_run8 0 0 6 8 (-119053892000608) false = box5375_14_gram0_left := by decide +kernel

private def box5375_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram0_run8 0 0 6 8 (-119053892000608) true).map Grid.toRows)
private def box5375_14_gram0_right : Option (Grid 12) := box5375_14_gram0_rightRows.map Grid.ofRows
private theorem box5375_14_gram0_right_eq : splitChild? row5375Orientation.signs box5375_14_gram0_run8 0 0 6 8 (-119053892000608) true = box5375_14_gram0_right := by decide +kernel

private def box5375_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram0_left.bind (run row5375Orientation.signs 8 0x2130326121303210213032106032326121303210326121303210326121303210326121303210a687326121303210))).map Grid.toRows)
private def box5375_14_gram1_run0 : Option (Grid 12) := box5375_14_gram1_run0Rows.map Grid.ofRows
private theorem box5375_14_gram1_run0_eq : (box5375_14_gram0_left.bind (run row5375Orientation.signs 8 0x2130326121303210213032106032326121303210326121303210326121303210326121303210a687326121303210)) = box5375_14_gram1_run0 := by decide +kernel

private def box5375_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram1_run0.bind (run row5375Orientation.signs 8 0x213032612130321021303210603232612130321032612130321032612130))).map Grid.toRows)
private def box5375_14_gram1_run8 : Option (Grid 12) := box5375_14_gram1_run8Rows.map Grid.ofRows
private theorem box5375_14_gram1_run8_eq : (box5375_14_gram1_run0.bind (run row5375Orientation.signs 8 0x213032612130321021303210603232612130321032612130321032612130)) = box5375_14_gram1_run8 := by decide +kernel

private def box5375_14_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram1_run8.bind (run row5375Orientation.signs 7 0x2130326121303210213032106032))).map Grid.toRows)
private def box5375_14_gram1_run16 : Option (Grid 12) := box5375_14_gram1_run16Rows.map Grid.ofRows
private theorem box5375_14_gram1_run16_eq : (box5375_14_gram1_run8.bind (run row5375Orientation.signs 7 0x2130326121303210213032106032)) = box5375_14_gram1_run16 := by decide +kernel

private theorem box5375_14_gram1_run : box5375_14_gram0_left.bind (run row5375Orientation.signs 23 0x2130326121303210213032106032326121303210326121303210326121303210326121303210a687326121303210) = box5375_14_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x2130326121303210213032106032326121303210326121303210326121303210326121303210a687326121303210 box5375_14_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x213032612130321021303210603232612130321032612130321032612130 box5375_14_gram1_run8_eq (box5375_14_gram1_run16_eq))

private def box5375_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram1_run16 0 0 10 11 (-102578464832005) false).map Grid.toRows)
private def box5375_14_gram1_left : Option (Grid 12) := box5375_14_gram1_leftRows.map Grid.ofRows
private theorem box5375_14_gram1_left_eq : splitChild? row5375Orientation.signs box5375_14_gram1_run16 0 0 10 11 (-102578464832005) false = box5375_14_gram1_left := by decide +kernel

private def box5375_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram1_run16 0 0 10 11 (-102578464832005) true).map Grid.toRows)
private def box5375_14_gram1_right : Option (Grid 12) := box5375_14_gram1_rightRows.map Grid.ofRows
private theorem box5375_14_gram1_right_eq : splitChild? row5375Orientation.signs box5375_14_gram1_run16 0 0 10 11 (-102578464832005) true = box5375_14_gram1_right := by decide +kernel

private def box5375_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram1_left.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774a5a4b9b7a9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_14_gram2_run0 : Option (Grid 12) := box5375_14_gram2_run0Rows.map Grid.ofRows
private theorem box5375_14_gram2_run0_eq : (box5375_14_gram1_left.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774a5a4b9b7a9b4a9b5a8b4a8)) = box5375_14_gram2_run0 := by decide +kernel

private def box5375_14_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram2_run0.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b8))).map Grid.toRows)
private def box5375_14_gram2_run8 : Option (Grid 12) := box5375_14_gram2_run8Rows.map Grid.ofRows
private theorem box5375_14_gram2_run8_eq : (box5375_14_gram2_run0.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b8)) = box5375_14_gram2_run8 := by decide +kernel

private def box5375_14_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram2_run8.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a8))).map Grid.toRows)
private def box5375_14_gram2_run16 : Option (Grid 12) := box5375_14_gram2_run16Rows.map Grid.ofRows
private theorem box5375_14_gram2_run16_eq : (box5375_14_gram2_run8.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a8)) = box5375_14_gram2_run16 := by decide +kernel

private def box5375_14_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram2_run16.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a8))).map Grid.toRows)
private def box5375_14_gram2_run24 : Option (Grid 12) := box5375_14_gram2_run24Rows.map Grid.ofRows
private theorem box5375_14_gram2_run24_eq : (box5375_14_gram2_run16.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a8)) = box5375_14_gram2_run24 := by decide +kernel

private def box5375_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram2_run24.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b7))).map Grid.toRows)
private def box5375_14_gram2_run32 : Option (Grid 12) := box5375_14_gram2_run32Rows.map Grid.ofRows
private theorem box5375_14_gram2_run32_eq : (box5375_14_gram2_run24.bind (run row5375Orientation.signs 8 0x51b6b18451748154715451626542714265b14251654142a851b7)) = box5375_14_gram2_run32 := by decide +kernel

private def box5375_14_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram2_run32.bind (run row5375Orientation.signs 5 0x51b6b184517481547154))).map Grid.toRows)
private def box5375_14_gram2_run40 : Option (Grid 12) := box5375_14_gram2_run40Rows.map Grid.ofRows
private theorem box5375_14_gram2_run40_eq : (box5375_14_gram2_run32.bind (run row5375Orientation.signs 5 0x51b6b184517481547154)) = box5375_14_gram2_run40 := by decide +kernel

private theorem box5375_14_gram2_run : box5375_14_gram1_left.bind (run row5375Orientation.signs 45 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774a5a4b9b7a9b4a9b5a8b4a8) = box5375_14_gram2_run40 :=
  run_from_eq row5375Orientation.signs 8 37 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774a5a4b9b7a9b4a9b5a8b4a8 box5375_14_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 29 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b8 box5375_14_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 21 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a8 box5375_14_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 13 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a8 box5375_14_gram2_run24_eq (run_from_eq row5375Orientation.signs 8 5 0x51b6b18451748154715451626542714265b14251654142a851b7 box5375_14_gram2_run32_eq (box5375_14_gram2_run40_eq)))))

def box5375_14_gram2 : Tree 12 := .close 45 0x51b6b18451748154715451626542714265b14251654142a851b782a542755184a254b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774a5a4b9b7a9b4a9b5a8b4a8
private theorem box5375_14_gram2_checked : box5375_14_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram2_run (by decide +kernel)

private def box5375_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram1_right.bind (run row5375Orientation.signs 2 0x65a776b8))).map Grid.toRows)
private def box5375_14_gram3_run0 : Option (Grid 12) := box5375_14_gram3_run0Rows.map Grid.ofRows
private theorem box5375_14_gram3_run0_eq : (box5375_14_gram1_right.bind (run row5375Orientation.signs 2 0x65a776b8)) = box5375_14_gram3_run0 := by decide +kernel

private theorem box5375_14_gram3_run : box5375_14_gram1_right.bind (run row5375Orientation.signs 2 0x65a776b8) = box5375_14_gram3_run0 :=
  box5375_14_gram3_run0_eq

private def box5375_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram3_run0 0 0 6 8 (-164191656871557) false).map Grid.toRows)
private def box5375_14_gram3_left : Option (Grid 12) := box5375_14_gram3_leftRows.map Grid.ofRows
private theorem box5375_14_gram3_left_eq : splitChild? row5375Orientation.signs box5375_14_gram3_run0 0 0 6 8 (-164191656871557) false = box5375_14_gram3_left := by decide +kernel

private def box5375_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram3_run0 0 0 6 8 (-164191656871557) true).map Grid.toRows)
private def box5375_14_gram3_right : Option (Grid 12) := box5375_14_gram3_rightRows.map Grid.ofRows
private theorem box5375_14_gram3_right_eq : splitChild? row5375Orientation.signs box5375_14_gram3_run0 0 0 6 8 (-164191656871557) true = box5375_14_gram3_right := by decide +kernel

private def box5375_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram3_left.bind (run row5375Orientation.signs 1 0x8063))).map Grid.toRows)
private def box5375_14_gram4_run0 : Option (Grid 12) := box5375_14_gram4_run0Rows.map Grid.ofRows
private theorem box5375_14_gram4_run0_eq : (box5375_14_gram3_left.bind (run row5375Orientation.signs 1 0x8063)) = box5375_14_gram4_run0 := by decide +kernel

private theorem box5375_14_gram4_run : box5375_14_gram3_left.bind (run row5375Orientation.signs 1 0x8063) = box5375_14_gram4_run0 :=
  box5375_14_gram4_run0_eq

def box5375_14_gram4 : Tree 12 := .close 1 0x8063
private theorem box5375_14_gram4_checked : box5375_14_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram4_run (by decide +kernel)

private theorem box5375_14_gram5_run : box5375_14_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_14_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_14_gram3_right

private def box5375_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram3_right 0 0 10 11 (-65678413545358) false).map Grid.toRows)
private def box5375_14_gram5_left : Option (Grid 12) := box5375_14_gram5_leftRows.map Grid.ofRows
private theorem box5375_14_gram5_left_eq : splitChild? row5375Orientation.signs box5375_14_gram3_right 0 0 10 11 (-65678413545358) false = box5375_14_gram5_left := by decide +kernel

private def box5375_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram3_right 0 0 10 11 (-65678413545358) true).map Grid.toRows)
private def box5375_14_gram5_right : Option (Grid 12) := box5375_14_gram5_rightRows.map Grid.ofRows
private theorem box5375_14_gram5_right_eq : splitChild? row5375Orientation.signs box5375_14_gram3_right 0 0 10 11 (-65678413545358) true = box5375_14_gram5_right := by decide +kernel

private def box5375_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8))).map Grid.toRows)
private def box5375_14_gram6_run0 : Option (Grid 12) := box5375_14_gram6_run0Rows.map Grid.ofRows
private theorem box5375_14_gram6_run0_eq : (box5375_14_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8)) = box5375_14_gram6_run0 := by decide +kernel

private theorem box5375_14_gram6_run : box5375_14_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8) = box5375_14_gram6_run0 :=
  box5375_14_gram6_run0_eq

def box5375_14_gram6 : Tree 12 := .close 8 0xb075b0625062605265b8b5a8b5a7b7a8
private theorem box5375_14_gram6_checked : box5375_14_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram6_run (by decide +kernel)

private def box5375_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7))).map Grid.toRows)
private def box5375_14_gram7_run0 : Option (Grid 12) := box5375_14_gram7_run0Rows.map Grid.ofRows
private theorem box5375_14_gram7_run0_eq : (box5375_14_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7)) = box5375_14_gram7_run0 := by decide +kernel

private theorem box5375_14_gram7_run : box5375_14_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7) = box5375_14_gram7_run0 :=
  box5375_14_gram7_run0_eq

def box5375_14_gram7 : Tree 12 := .close 3 0x65b8b5a8b5a7
private theorem box5375_14_gram7_checked : box5375_14_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_14_gram7_run (by decide +kernel)

def box5375_14_gram5 : Tree 12 := .split 0 0x0 10 11 (-65678413545358) box5375_14_gram6 box5375_14_gram7
private theorem box5375_14_gram5_checked : box5375_14_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram5_run box5375_14_gram5_left_eq box5375_14_gram5_right_eq box5375_14_gram6_checked box5375_14_gram7_checked

def box5375_14_gram3 : Tree 12 := .split 2 0x65a776b8 6 8 (-164191656871557) box5375_14_gram4 box5375_14_gram5
private theorem box5375_14_gram3_checked : box5375_14_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram3_run box5375_14_gram3_left_eq box5375_14_gram3_right_eq box5375_14_gram4_checked box5375_14_gram5_checked

def box5375_14_gram1 : Tree 12 := .split 23 0x2130326121303210213032106032326121303210326121303210326121303210326121303210a687326121303210 10 11 (-102578464832005) box5375_14_gram2 box5375_14_gram3
private theorem box5375_14_gram1_checked : box5375_14_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_14_gram1_run box5375_14_gram1_left_eq box5375_14_gram1_right_eq box5375_14_gram2_checked box5375_14_gram3_checked

private def box5375_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram0_right.bind (run row5375Orientation.signs 8 0x6032213032612130321021303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_14_gram8_run0 : Option (Grid 12) := box5375_14_gram8_run0Rows.map Grid.ofRows
private theorem box5375_14_gram8_run0_eq : (box5375_14_gram0_right.bind (run row5375Orientation.signs 8 0x6032213032612130321021303210326121303210326121303210326121303210326121303210326121303210)) = box5375_14_gram8_run0 := by decide +kernel

private def box5375_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram8_run0.bind (run row5375Orientation.signs 8 0x60322130326121303210213032103261213032103261213032103261))).map Grid.toRows)
private def box5375_14_gram8_run8 : Option (Grid 12) := box5375_14_gram8_run8Rows.map Grid.ofRows
private theorem box5375_14_gram8_run8_eq : (box5375_14_gram8_run0.bind (run row5375Orientation.signs 8 0x60322130326121303210213032103261213032103261213032103261)) = box5375_14_gram8_run8 := by decide +kernel

private def box5375_14_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram8_run8.bind (run row5375Orientation.signs 6 0x603221303261213032102130))).map Grid.toRows)
private def box5375_14_gram8_run16 : Option (Grid 12) := box5375_14_gram8_run16Rows.map Grid.ofRows
private theorem box5375_14_gram8_run16_eq : (box5375_14_gram8_run8.bind (run row5375Orientation.signs 6 0x603221303261213032102130)) = box5375_14_gram8_run16 := by decide +kernel

private theorem box5375_14_gram8_run : box5375_14_gram0_right.bind (run row5375Orientation.signs 22 0x6032213032612130321021303210326121303210326121303210326121303210326121303210326121303210) = box5375_14_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x6032213032612130321021303210326121303210326121303210326121303210326121303210326121303210 box5375_14_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x60322130326121303210213032103261213032103261213032103261 box5375_14_gram8_run8_eq (box5375_14_gram8_run16_eq))

private def box5375_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram8_run16 0 0 10 11 (-102578464832005) false).map Grid.toRows)
private def box5375_14_gram8_left : Option (Grid 12) := box5375_14_gram8_leftRows.map Grid.ofRows
private theorem box5375_14_gram8_left_eq : splitChild? row5375Orientation.signs box5375_14_gram8_run16 0 0 10 11 (-102578464832005) false = box5375_14_gram8_left := by decide +kernel

private def box5375_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram8_run16 0 0 10 11 (-102578464832005) true).map Grid.toRows)
private def box5375_14_gram8_right : Option (Grid 12) := box5375_14_gram8_rightRows.map Grid.ofRows
private theorem box5375_14_gram8_right_eq : splitChild? row5375Orientation.signs box5375_14_gram8_run16 0 0 10 11 (-102578464832005) true = box5375_14_gram8_right := by decide +kernel

private def box5375_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram8_left.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_14_gram9_run0 : Option (Grid 12) := box5375_14_gram9_run0Rows.map Grid.ofRows
private theorem box5375_14_gram9_run0_eq : (box5375_14_gram8_left.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8)) = box5375_14_gram9_run0 := by decide +kernel

private def box5375_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram9_run0.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8))).map Grid.toRows)
private def box5375_14_gram9_run8 : Option (Grid 12) := box5375_14_gram9_run8Rows.map Grid.ofRows
private theorem box5375_14_gram9_run8_eq : (box5375_14_gram9_run0.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8)) = box5375_14_gram9_run8 := by decide +kernel

private def box5375_14_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram9_run8.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b1845184))).map Grid.toRows)
private def box5375_14_gram9_run16 : Option (Grid 12) := box5375_14_gram9_run16Rows.map Grid.ofRows
private theorem box5375_14_gram9_run16_eq : (box5375_14_gram9_run8.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b1845184)) = box5375_14_gram9_run16 := by decide +kernel

private def box5375_14_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram9_run16.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254))).map Grid.toRows)
private def box5375_14_gram9_run24 : Option (Grid 12) := box5375_14_gram9_run24Rows.map Grid.ofRows
private theorem box5375_14_gram9_run24_eq : (box5375_14_gram9_run16.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254)) = box5375_14_gram9_run24 := by decide +kernel

private def box5375_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram9_run24.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154))).map Grid.toRows)
private def box5375_14_gram9_run32 : Option (Grid 12) := box5375_14_gram9_run32Rows.map Grid.ofRows
private theorem box5375_14_gram9_run32_eq : (box5375_14_gram9_run24.bind (run row5375Orientation.signs 8 0x605265b1b5615031652151b751b671b5b165b154)) = box5375_14_gram9_run32 := by decide +kernel

private def box5375_14_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram9_run32.bind (run row5375Orientation.signs 2 0x605265b1))).map Grid.toRows)
private def box5375_14_gram9_run40 : Option (Grid 12) := box5375_14_gram9_run40Rows.map Grid.ofRows
private theorem box5375_14_gram9_run40_eq : (box5375_14_gram9_run32.bind (run row5375Orientation.signs 2 0x605265b1)) = box5375_14_gram9_run40 := by decide +kernel

private theorem box5375_14_gram9_run : box5375_14_gram8_left.bind (run row5375Orientation.signs 42 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8) = box5375_14_gram9_run40 :=
  run_from_eq row5375Orientation.signs 8 34 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8 box5375_14_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 26 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8 box5375_14_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 18 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b1845184 box5375_14_gram9_run16_eq (run_from_eq row5375Orientation.signs 8 10 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254 box5375_14_gram9_run24_eq (run_from_eq row5375Orientation.signs 8 2 0x605265b1b5615031652151b751b671b5b165b154 box5375_14_gram9_run32_eq (box5375_14_gram9_run40_eq)))))

def box5375_14_gram9 : Tree 12 := .close 42 0x605265b1b5615031652151b751b671b5b165b154b153514242a882a5427551848174a254b1545142425174a854a84275b18451848174a4b974a854a8ba9797a4a4b974a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8
private theorem box5375_14_gram9_checked : box5375_14_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram9_run (by decide +kernel)

private theorem box5375_14_gram10_run : box5375_14_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_14_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_14_gram8_right

private def box5375_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram8_right 0 0 6 8 (-73916127129659) false).map Grid.toRows)
private def box5375_14_gram10_left : Option (Grid 12) := box5375_14_gram10_leftRows.map Grid.ofRows
private theorem box5375_14_gram10_left_eq : splitChild? row5375Orientation.signs box5375_14_gram8_right 0 0 6 8 (-73916127129659) false = box5375_14_gram10_left := by decide +kernel

private def box5375_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram8_right 0 0 6 8 (-73916127129659) true).map Grid.toRows)
private def box5375_14_gram10_right : Option (Grid 12) := box5375_14_gram10_rightRows.map Grid.ofRows
private theorem box5375_14_gram10_right_eq : splitChild? row5375Orientation.signs box5375_14_gram8_right 0 0 6 8 (-73916127129659) true = box5375_14_gram10_right := by decide +kernel

private def box5375_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram10_left.bind (run row5375Orientation.signs 2 0x65a8a687))).map Grid.toRows)
private def box5375_14_gram11_run0 : Option (Grid 12) := box5375_14_gram11_run0Rows.map Grid.ofRows
private theorem box5375_14_gram11_run0_eq : (box5375_14_gram10_left.bind (run row5375Orientation.signs 2 0x65a8a687)) = box5375_14_gram11_run0 := by decide +kernel

private theorem box5375_14_gram11_run : box5375_14_gram10_left.bind (run row5375Orientation.signs 2 0x65a8a687) = box5375_14_gram11_run0 :=
  box5375_14_gram11_run0_eq

private def box5375_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram11_run0 0 0 10 11 (-65678413545358) false).map Grid.toRows)
private def box5375_14_gram11_left : Option (Grid 12) := box5375_14_gram11_leftRows.map Grid.ofRows
private theorem box5375_14_gram11_left_eq : splitChild? row5375Orientation.signs box5375_14_gram11_run0 0 0 10 11 (-65678413545358) false = box5375_14_gram11_left := by decide +kernel

private def box5375_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram11_run0 0 0 10 11 (-65678413545358) true).map Grid.toRows)
private def box5375_14_gram11_right : Option (Grid 12) := box5375_14_gram11_rightRows.map Grid.ofRows
private theorem box5375_14_gram11_right_eq : splitChild? row5375Orientation.signs box5375_14_gram11_run0 0 0 10 11 (-65678413545358) true = box5375_14_gram11_right := by decide +kernel

private def box5375_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram11_left.bind (run row5375Orientation.signs 8 0x74b5a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_14_gram12_run0 : Option (Grid 12) := box5375_14_gram12_run0Rows.map Grid.ofRows
private theorem box5375_14_gram12_run0_eq : (box5375_14_gram11_left.bind (run row5375Orientation.signs 8 0x74b5a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8)) = box5375_14_gram12_run0 := by decide +kernel

private def box5375_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram12_run0.bind (run row5375Orientation.signs 3 0x74b5a685a154))).map Grid.toRows)
private def box5375_14_gram12_run8 : Option (Grid 12) := box5375_14_gram12_run8Rows.map Grid.ofRows
private theorem box5375_14_gram12_run8_eq : (box5375_14_gram12_run0.bind (run row5375Orientation.signs 3 0x74b5a685a154)) = box5375_14_gram12_run8 := by decide +kernel

private theorem box5375_14_gram12_run : box5375_14_gram11_left.bind (run row5375Orientation.signs 11 0x74b5a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8) = box5375_14_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x74b5a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8 box5375_14_gram12_run0_eq (box5375_14_gram12_run8_eq)

private def box5375_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram12_run8 0 0 6 8 (-96485009565134) false).map Grid.toRows)
private def box5375_14_gram12_left : Option (Grid 12) := box5375_14_gram12_leftRows.map Grid.ofRows
private theorem box5375_14_gram12_left_eq : splitChild? row5375Orientation.signs box5375_14_gram12_run8 0 0 6 8 (-96485009565134) false = box5375_14_gram12_left := by decide +kernel

private def box5375_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram12_run8 0 0 6 8 (-96485009565134) true).map Grid.toRows)
private def box5375_14_gram12_right : Option (Grid 12) := box5375_14_gram12_rightRows.map Grid.ofRows
private theorem box5375_14_gram12_right_eq : splitChild? row5375Orientation.signs box5375_14_gram12_run8 0 0 6 8 (-96485009565134) true = box5375_14_gram12_right := by decide +kernel

private def box5375_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram12_left.bind (run row5375Orientation.signs 8 0x604360724031431076a840755062a6b865b864b8))).map Grid.toRows)
private def box5375_14_gram13_run0 : Option (Grid 12) := box5375_14_gram13_run0Rows.map Grid.ofRows
private theorem box5375_14_gram13_run0_eq : (box5375_14_gram12_left.bind (run row5375Orientation.signs 8 0x604360724031431076a840755062a6b865b864b8)) = box5375_14_gram13_run0 := by decide +kernel

private def box5375_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram13_run0.bind (run row5375Orientation.signs 2 0x60436072))).map Grid.toRows)
private def box5375_14_gram13_run8 : Option (Grid 12) := box5375_14_gram13_run8Rows.map Grid.ofRows
private theorem box5375_14_gram13_run8_eq : (box5375_14_gram13_run0.bind (run row5375Orientation.signs 2 0x60436072)) = box5375_14_gram13_run8 := by decide +kernel

private theorem box5375_14_gram13_run : box5375_14_gram12_left.bind (run row5375Orientation.signs 10 0x604360724031431076a840755062a6b865b864b8) = box5375_14_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x604360724031431076a840755062a6b865b864b8 box5375_14_gram13_run0_eq (box5375_14_gram13_run8_eq)

def box5375_14_gram13 : Tree 12 := .close 10 0x604360724031431076a840755062a6b865b864b8
private theorem box5375_14_gram13_checked : box5375_14_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram13_run (by decide +kernel)

private def box5375_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram12_right.bind (run row5375Orientation.signs 5 0x81a6a173716376a8a6b8))).map Grid.toRows)
private def box5375_14_gram14_run0 : Option (Grid 12) := box5375_14_gram14_run0Rows.map Grid.ofRows
private theorem box5375_14_gram14_run0_eq : (box5375_14_gram12_right.bind (run row5375Orientation.signs 5 0x81a6a173716376a8a6b8)) = box5375_14_gram14_run0 := by decide +kernel

private theorem box5375_14_gram14_run : box5375_14_gram12_right.bind (run row5375Orientation.signs 5 0x81a6a173716376a8a6b8) = box5375_14_gram14_run0 :=
  box5375_14_gram14_run0_eq

private def box5375_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram14_run0 0 0 10 11 (-84128439188682) false).map Grid.toRows)
private def box5375_14_gram14_left : Option (Grid 12) := box5375_14_gram14_leftRows.map Grid.ofRows
private theorem box5375_14_gram14_left_eq : splitChild? row5375Orientation.signs box5375_14_gram14_run0 0 0 10 11 (-84128439188682) false = box5375_14_gram14_left := by decide +kernel

private def box5375_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram14_run0 0 0 10 11 (-84128439188682) true).map Grid.toRows)
private def box5375_14_gram14_right : Option (Grid 12) := box5375_14_gram14_rightRows.map Grid.ofRows
private theorem box5375_14_gram14_right_eq : splitChild? row5375Orientation.signs box5375_14_gram14_run0 0 0 10 11 (-84128439188682) true = box5375_14_gram14_right := by decide +kernel

private def box5375_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram14_left.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173a4b9a6b865b864b8b7a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_14_gram15_run0 : Option (Grid 12) := box5375_14_gram15_run0Rows.map Grid.ofRows
private theorem box5375_14_gram15_run0_eq : (box5375_14_gram14_left.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173a4b9a6b865b864b8b7a8b5a8b4a8a3b7)) = box5375_14_gram15_run0 := by decide +kernel

private def box5375_14_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram15_run0.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173))).map Grid.toRows)
private def box5375_14_gram15_run8 : Option (Grid 12) := box5375_14_gram15_run8Rows.map Grid.ofRows
private theorem box5375_14_gram15_run8_eq : (box5375_14_gram15_run0.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173)) = box5375_14_gram15_run8 := by decide +kernel

private def box5375_14_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram15_run8.bind (run row5375Orientation.signs 4 0x654164b8b4a851b7))).map Grid.toRows)
private def box5375_14_gram15_run16 : Option (Grid 12) := box5375_14_gram15_run16Rows.map Grid.ofRows
private theorem box5375_14_gram15_run16_eq : (box5375_14_gram15_run8.bind (run row5375Orientation.signs 4 0x654164b8b4a851b7)) = box5375_14_gram15_run16 := by decide +kernel

private theorem box5375_14_gram15_run : box5375_14_gram14_left.bind (run row5375Orientation.signs 20 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173a4b9a6b865b864b8b7a8b5a8b4a8a3b7) = box5375_14_gram15_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173a4b9a6b865b864b8b7a8b5a8b4a8a3b7 box5375_14_gram15_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173 box5375_14_gram15_run8_eq (box5375_14_gram15_run16_eq))

def box5375_14_gram15 : Tree 12 := .close 20 0x654164b8b4a851b75187b1a681a671a6b184a164a154a173a4b9a6b865b864b8b7a8b5a8b4a8a3b7
private theorem box5375_14_gram15_checked : box5375_14_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram15_run (by decide +kernel)

private def box5375_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram14_right.bind (run row5375Orientation.signs 8 0x3150531051b75187b1a681a67196b184a154915481545162506297ba96ba95baa6b865b854b8b5a8))).map Grid.toRows)
private def box5375_14_gram16_run0 : Option (Grid 12) := box5375_14_gram16_run0Rows.map Grid.ofRows
private theorem box5375_14_gram16_run0_eq : (box5375_14_gram14_right.bind (run row5375Orientation.signs 8 0x3150531051b75187b1a681a67196b184a154915481545162506297ba96ba95baa6b865b854b8b5a8)) = box5375_14_gram16_run0 := by decide +kernel

private def box5375_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram16_run0.bind (run row5375Orientation.signs 8 0x3150531051b75187b1a681a67196b184a154915481545162))).map Grid.toRows)
private def box5375_14_gram16_run8 : Option (Grid 12) := box5375_14_gram16_run8Rows.map Grid.ofRows
private theorem box5375_14_gram16_run8_eq : (box5375_14_gram16_run0.bind (run row5375Orientation.signs 8 0x3150531051b75187b1a681a67196b184a154915481545162)) = box5375_14_gram16_run8 := by decide +kernel

private def box5375_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram16_run8.bind (run row5375Orientation.signs 4 0x3150531051b75187))).map Grid.toRows)
private def box5375_14_gram16_run16 : Option (Grid 12) := box5375_14_gram16_run16Rows.map Grid.ofRows
private theorem box5375_14_gram16_run16_eq : (box5375_14_gram16_run8.bind (run row5375Orientation.signs 4 0x3150531051b75187)) = box5375_14_gram16_run16 := by decide +kernel

private theorem box5375_14_gram16_run : box5375_14_gram14_right.bind (run row5375Orientation.signs 20 0x3150531051b75187b1a681a67196b184a154915481545162506297ba96ba95baa6b865b854b8b5a8) = box5375_14_gram16_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x3150531051b75187b1a681a67196b184a154915481545162506297ba96ba95baa6b865b854b8b5a8 box5375_14_gram16_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x3150531051b75187b1a681a67196b184a154915481545162 box5375_14_gram16_run8_eq (box5375_14_gram16_run16_eq))

def box5375_14_gram16 : Tree 12 := .close 20 0x3150531051b75187b1a681a67196b184a154915481545162506297ba96ba95baa6b865b854b8b5a8
private theorem box5375_14_gram16_checked : box5375_14_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_14_gram16_run (by decide +kernel)

def box5375_14_gram14 : Tree 12 := .split 5 0x81a6a173716376a8a6b8 10 11 (-84128439188682) box5375_14_gram15 box5375_14_gram16
private theorem box5375_14_gram14_checked : box5375_14_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram14_run box5375_14_gram14_left_eq box5375_14_gram14_right_eq box5375_14_gram15_checked box5375_14_gram16_checked

def box5375_14_gram12 : Tree 12 := .split 11 0x74b5a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8 6 8 (-96485009565134) box5375_14_gram13 box5375_14_gram14
private theorem box5375_14_gram12_checked : box5375_14_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_14_gram12_run box5375_14_gram12_left_eq box5375_14_gram12_right_eq box5375_14_gram13_checked box5375_14_gram14_checked

private def box5375_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram11_right.bind (run row5375Orientation.signs 8 0x30414370745054b8b49540755062605265b854b8b5a8b5a7))).map Grid.toRows)
private def box5375_14_gram17_run0 : Option (Grid 12) := box5375_14_gram17_run0Rows.map Grid.ofRows
private theorem box5375_14_gram17_run0_eq : (box5375_14_gram11_right.bind (run row5375Orientation.signs 8 0x30414370745054b8b49540755062605265b854b8b5a8b5a7)) = box5375_14_gram17_run0 := by decide +kernel

private def box5375_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram17_run0.bind (run row5375Orientation.signs 4 0x30414370745054b8))).map Grid.toRows)
private def box5375_14_gram17_run8 : Option (Grid 12) := box5375_14_gram17_run8Rows.map Grid.ofRows
private theorem box5375_14_gram17_run8_eq : (box5375_14_gram17_run0.bind (run row5375Orientation.signs 4 0x30414370745054b8)) = box5375_14_gram17_run8 := by decide +kernel

private theorem box5375_14_gram17_run : box5375_14_gram11_right.bind (run row5375Orientation.signs 12 0x30414370745054b8b49540755062605265b854b8b5a8b5a7) = box5375_14_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x30414370745054b8b49540755062605265b854b8b5a8b5a7 box5375_14_gram17_run0_eq (box5375_14_gram17_run8_eq)

def box5375_14_gram17 : Tree 12 := .close 12 0x30414370745054b8b49540755062605265b854b8b5a8b5a7
private theorem box5375_14_gram17_checked : box5375_14_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_14_gram17_run (by decide +kernel)

def box5375_14_gram11 : Tree 12 := .split 2 0x65a8a687 10 11 (-65678413545358) box5375_14_gram12 box5375_14_gram17
private theorem box5375_14_gram11_checked : box5375_14_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_14_gram11_run box5375_14_gram11_left_eq box5375_14_gram11_right_eq box5375_14_gram12_checked box5375_14_gram17_checked

private theorem box5375_14_gram18_run : box5375_14_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_14_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_14_gram10_right

private def box5375_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram10_right 0 0 10 11 (-65678413545358) false).map Grid.toRows)
private def box5375_14_gram18_left : Option (Grid 12) := box5375_14_gram18_leftRows.map Grid.ofRows
private theorem box5375_14_gram18_left_eq : splitChild? row5375Orientation.signs box5375_14_gram10_right 0 0 10 11 (-65678413545358) false = box5375_14_gram18_left := by decide +kernel

private def box5375_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram10_right 0 0 10 11 (-65678413545358) true).map Grid.toRows)
private def box5375_14_gram18_right : Option (Grid 12) := box5375_14_gram18_rightRows.map Grid.ofRows
private theorem box5375_14_gram18_right_eq : splitChild? row5375Orientation.signs box5375_14_gram10_right 0 0 10 11 (-65678413545358) true = box5375_14_gram18_right := by decide +kernel

private def box5375_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram18_left.bind (run row5375Orientation.signs 8 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_14_gram19_run0 : Option (Grid 12) := box5375_14_gram19_run0Rows.map Grid.ofRows
private theorem box5375_14_gram19_run0_eq : (box5375_14_gram18_left.bind (run row5375Orientation.signs 8 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8)) = box5375_14_gram19_run0 := by decide +kernel

private def box5375_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram19_run0.bind (run row5375Orientation.signs 2 0x716376b3))).map Grid.toRows)
private def box5375_14_gram19_run8 : Option (Grid 12) := box5375_14_gram19_run8Rows.map Grid.ofRows
private theorem box5375_14_gram19_run8_eq : (box5375_14_gram19_run0.bind (run row5375Orientation.signs 2 0x716376b3)) = box5375_14_gram19_run8 := by decide +kernel

private theorem box5375_14_gram19_run : box5375_14_gram18_left.bind (run row5375Orientation.signs 10 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8) = box5375_14_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8 box5375_14_gram19_run0_eq (box5375_14_gram19_run8_eq)

private def box5375_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram19_run8 0 0 6 8 (-51347244694185) false).map Grid.toRows)
private def box5375_14_gram19_left : Option (Grid 12) := box5375_14_gram19_leftRows.map Grid.ofRows
private theorem box5375_14_gram19_left_eq : splitChild? row5375Orientation.signs box5375_14_gram19_run8 0 0 6 8 (-51347244694185) false = box5375_14_gram19_left := by decide +kernel

private def box5375_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram19_run8 0 0 6 8 (-51347244694185) true).map Grid.toRows)
private def box5375_14_gram19_right : Option (Grid 12) := box5375_14_gram19_rightRows.map Grid.ofRows
private theorem box5375_14_gram19_right_eq : splitChild? row5375Orientation.signs box5375_14_gram19_run8 0 0 6 8 (-51347244694185) true = box5375_14_gram19_right := by decide +kernel

private def box5375_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram19_left.bind (run row5375Orientation.signs 6 0xb376b06296b7b286a6858261))).map Grid.toRows)
private def box5375_14_gram20_run0 : Option (Grid 12) := box5375_14_gram20_run0Rows.map Grid.ofRows
private theorem box5375_14_gram20_run0_eq : (box5375_14_gram19_left.bind (run row5375Orientation.signs 6 0xb376b06296b7b286a6858261)) = box5375_14_gram20_run0 := by decide +kernel

private theorem box5375_14_gram20_run : box5375_14_gram19_left.bind (run row5375Orientation.signs 6 0xb376b06296b7b286a6858261) = box5375_14_gram20_run0 :=
  box5375_14_gram20_run0_eq

private def box5375_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram20_run0 0 0 10 11 (-84128439188682) false).map Grid.toRows)
private def box5375_14_gram20_left : Option (Grid 12) := box5375_14_gram20_leftRows.map Grid.ofRows
private theorem box5375_14_gram20_left_eq : splitChild? row5375Orientation.signs box5375_14_gram20_run0 0 0 10 11 (-84128439188682) false = box5375_14_gram20_left := by decide +kernel

private def box5375_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram20_run0 0 0 10 11 (-84128439188682) true).map Grid.toRows)
private def box5375_14_gram20_right : Option (Grid 12) := box5375_14_gram20_rightRows.map Grid.ofRows
private theorem box5375_14_gram20_right_eq : splitChild? row5375Orientation.signs box5375_14_gram20_run0 0 0 10 11 (-84128439188682) true = box5375_14_gram20_right := by decide +kernel

private def box5375_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram20_left.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a576858265a4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_14_gram21_run0 : Option (Grid 12) := box5375_14_gram21_run0Rows.map Grid.ofRows
private theorem box5375_14_gram21_run0_eq : (box5375_14_gram20_left.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a576858265a4b9a6b865b8b7a8b5a8b4a8)) = box5375_14_gram21_run0 := by decide +kernel

private def box5375_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram21_run0.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a5))).map Grid.toRows)
private def box5375_14_gram21_run8 : Option (Grid 12) := box5375_14_gram21_run8Rows.map Grid.ofRows
private theorem box5375_14_gram21_run8_eq : (box5375_14_gram21_run0.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a5)) = box5375_14_gram21_run8 := by decide +kernel

private def box5375_14_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram21_run8.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8))).map Grid.toRows)
private def box5375_14_gram21_run16 : Option (Grid 12) := box5375_14_gram21_run16Rows.map Grid.ofRows
private theorem box5375_14_gram21_run16_eq : (box5375_14_gram21_run8.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8)) = box5375_14_gram21_run16 := by decide +kernel

private def box5375_14_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram21_run16.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174))).map Grid.toRows)
private def box5375_14_gram21_run24 : Option (Grid 12) := box5375_14_gram21_run24Rows.map Grid.ofRows
private theorem box5375_14_gram21_run24_eq : (box5375_14_gram21_run16.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174)) = box5375_14_gram21_run24 := by decide +kernel

private def box5375_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram21_run24.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8))).map Grid.toRows)
private def box5375_14_gram21_run32 : Option (Grid 12) := box5375_14_gram21_run32Rows.map Grid.ofRows
private theorem box5375_14_gram21_run32_eq : (box5375_14_gram21_run24.bind (run row5375Orientation.signs 8 0xa184a164a154516381a2a2618261a6416541a4b964b8)) = box5375_14_gram21_run32 := by decide +kernel

private def box5375_14_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram21_run32.bind (run row5375Orientation.signs 3 0xa184a164a154))).map Grid.toRows)
private def box5375_14_gram21_run40 : Option (Grid 12) := box5375_14_gram21_run40Rows.map Grid.ofRows
private theorem box5375_14_gram21_run40_eq : (box5375_14_gram21_run32.bind (run row5375Orientation.signs 3 0xa184a164a154)) = box5375_14_gram21_run40 := by decide +kernel

private theorem box5375_14_gram21_run : box5375_14_gram20_left.bind (run row5375Orientation.signs 43 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a576858265a4b9a6b865b8b7a8b5a8b4a8) = box5375_14_gram21_run40 :=
  run_from_eq row5375Orientation.signs 8 35 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a576858265a4b9a6b865b8b7a8b5a8b4a8 box5375_14_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 27 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a5 box5375_14_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 19 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8 box5375_14_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 11 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174 box5375_14_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 3 0xa184a164a154516381a2a2618261a6416541a4b964b8 box5375_14_gram21_run32_eq (box5375_14_gram21_run40_eq)))))

def box5375_14_gram21 : Tree 12 := .close 43 0xa184a164a154516381a2a2618261a6416541a4b964b8b4a854a8a1b6a186a6858265b1848174a154a1735163816265415120a4b964b8b4a874a864a854a8a3b750b7b37674a576858265a4b9a6b865b8b7a8b5a8b4a8
private theorem box5375_14_gram21_checked : box5375_14_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram21_run (by decide +kernel)

private def box5375_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram20_right.bind (run row5375Orientation.signs 8 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b782b5987597ba96ba95baa6b8b7a8b5a8))).map Grid.toRows)
private def box5375_14_gram22_run0 : Option (Grid 12) := box5375_14_gram22_run0Rows.map Grid.ofRows
private theorem box5375_14_gram22_run0_eq : (box5375_14_gram20_right.bind (run row5375Orientation.signs 8 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b782b5987597ba96ba95baa6b8b7a8b5a8)) = box5375_14_gram22_run0 := by decide +kernel

private def box5375_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram22_run0.bind (run row5375Orientation.signs 8 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b7))).map Grid.toRows)
private def box5375_14_gram22_run8 : Option (Grid 12) := box5375_14_gram22_run8Rows.map Grid.ofRows
private theorem box5375_14_gram22_run8_eq : (box5375_14_gram22_run0.bind (run row5375Orientation.signs 8 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b7)) = box5375_14_gram22_run8 := by decide +kernel

private def box5375_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram22_run8.bind (run row5375Orientation.signs 8 0x61a8a1b7b197a1b6b1a6a19671969186))).map Grid.toRows)
private def box5375_14_gram22_run16 : Option (Grid 12) := box5375_14_gram22_run16Rows.map Grid.ofRows
private theorem box5375_14_gram22_run16_eq : (box5375_14_gram22_run8.bind (run row5375Orientation.signs 8 0x61a8a1b7b197a1b6b1a6a19671969186)) = box5375_14_gram22_run16 := by decide +kernel

private theorem box5375_14_gram22_run : box5375_14_gram20_right.bind (run row5375Orientation.signs 24 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b782b5987597ba96ba95baa6b8b7a8b5a8) = box5375_14_gram22_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b782b5987597ba96ba95baa6b8b7a8b5a8 box5375_14_gram22_run0_eq (run_from_eq row5375Orientation.signs 8 8 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b7 box5375_14_gram22_run8_eq (box5375_14_gram22_run16_eq))

def box5375_14_gram22 : Tree 12 := .close 24 0x61a8a1b7b197a1b6b1a6a19671969186a1948194b1849184a173816298baa3b782b5987597ba96ba95baa6b8b7a8b5a8
private theorem box5375_14_gram22_checked : box5375_14_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box5375_14_gram22_run (by decide +kernel)

def box5375_14_gram20 : Tree 12 := .split 6 0xb376b06296b7b286a6858261 10 11 (-84128439188682) box5375_14_gram21 box5375_14_gram22
private theorem box5375_14_gram20_checked : box5375_14_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box5375_14_gram20_run box5375_14_gram20_left_eq box5375_14_gram20_right_eq box5375_14_gram21_checked box5375_14_gram22_checked

private def box5375_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram19_right.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b37664b5768583658265a6b865b864b8a685))).map Grid.toRows)
private def box5375_14_gram23_run0 : Option (Grid 12) := box5375_14_gram23_run0Rows.map Grid.ofRows
private theorem box5375_14_gram23_run0_eq : (box5375_14_gram19_right.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b37664b5768583658265a6b865b864b8a685)) = box5375_14_gram23_run0 := by decide +kernel

private def box5375_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_run0.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b376))).map Grid.toRows)
private def box5375_14_gram23_run8 : Option (Grid 12) := box5375_14_gram23_run8Rows.map Grid.ofRows
private theorem box5375_14_gram23_run8_eq : (box5375_14_gram23_run0.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b376)) = box5375_14_gram23_run8 := by decide +kernel

private def box5375_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_run8.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387))).map Grid.toRows)
private def box5375_14_gram23_run16 : Option (Grid 12) := box5375_14_gram23_run16Rows.map Grid.ofRows
private theorem box5375_14_gram23_run16_eq : (box5375_14_gram23_run8.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387)) = box5375_14_gram23_run16 := by decide +kernel

private def box5375_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_run16.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163))).map Grid.toRows)
private def box5375_14_gram23_run24 : Option (Grid 12) := box5375_14_gram23_run24Rows.map Grid.ofRows
private theorem box5375_14_gram23_run24_eq : (box5375_14_gram23_run16.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163)) = box5375_14_gram23_run24 := by decide +kernel

private def box5375_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_run24.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7))).map Grid.toRows)
private def box5375_14_gram23_run32 : Option (Grid 12) := box5375_14_gram23_run32Rows.map Grid.ofRows
private theorem box5375_14_gram23_run32_eq : (box5375_14_gram23_run24.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7)) = box5375_14_gram23_run32 := by decide +kernel

private def box5375_14_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_run32.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3))).map Grid.toRows)
private def box5375_14_gram23_run40 : Option (Grid 12) := box5375_14_gram23_run40Rows.map Grid.ofRows
private theorem box5375_14_gram23_run40_eq : (box5375_14_gram23_run32.bind (run row5375Orientation.signs 8 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3)) = box5375_14_gram23_run40 := by decide +kernel

private def box5375_14_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_run40.bind (run row5375Orientation.signs 7 0x96ba4031431043b54031b3a643b5))).map Grid.toRows)
private def box5375_14_gram23_run48 : Option (Grid 12) := box5375_14_gram23_run48Rows.map Grid.ofRows
private theorem box5375_14_gram23_run48_eq : (box5375_14_gram23_run40.bind (run row5375Orientation.signs 7 0x96ba4031431043b54031b3a643b5)) = box5375_14_gram23_run48 := by decide +kernel

private theorem box5375_14_gram23_run : box5375_14_gram19_right.bind (run row5375Orientation.signs 55 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b37664b5768583658265a6b865b864b8a685) = box5375_14_gram23_run48 :=
  run_from_eq row5375Orientation.signs 8 47 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b37664b5768583658265a6b865b864b8a685 box5375_14_gram23_run0_eq (run_from_eq row5375Orientation.signs 8 39 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b376 box5375_14_gram23_run8_eq (run_from_eq row5375Orientation.signs 8 31 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387 box5375_14_gram23_run16_eq (run_from_eq row5375Orientation.signs 8 23 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163 box5375_14_gram23_run24_eq (run_from_eq row5375Orientation.signs 8 15 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7 box5375_14_gram23_run32_eq (run_from_eq row5375Orientation.signs 8 7 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3 box5375_14_gram23_run40_eq (box5375_14_gram23_run48_eq))))))

private def box5375_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram23_run48 0 0 10 11 (-84128439188682) false).map Grid.toRows)
private def box5375_14_gram23_left : Option (Grid 12) := box5375_14_gram23_leftRows.map Grid.ofRows
private theorem box5375_14_gram23_left_eq : splitChild? row5375Orientation.signs box5375_14_gram23_run48 0 0 10 11 (-84128439188682) false = box5375_14_gram23_left := by decide +kernel

private def box5375_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram23_run48 0 0 10 11 (-84128439188682) true).map Grid.toRows)
private def box5375_14_gram23_right : Option (Grid 12) := box5375_14_gram23_rightRows.map Grid.ofRows
private theorem box5375_14_gram23_right_eq : splitChild? row5375Orientation.signs box5375_14_gram23_run48 0 0 10 11 (-84128439188682) true = box5375_14_gram23_right := by decide +kernel

private def box5375_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_left.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8b5a8b4a864a8a68798b676b340314310))).map Grid.toRows)
private def box5375_14_gram24_run0 : Option (Grid 12) := box5375_14_gram24_run0Rows.map Grid.ofRows
private theorem box5375_14_gram24_run0_eq : (box5375_14_gram23_left.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8b5a8b4a864a8a68798b676b340314310)) = box5375_14_gram24_run0 := by decide +kernel

private def box5375_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram24_run0.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8))).map Grid.toRows)
private def box5375_14_gram24_run8 : Option (Grid 12) := box5375_14_gram24_run8Rows.map Grid.ofRows
private theorem box5375_14_gram24_run8_eq : (box5375_14_gram24_run0.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8)) = box5375_14_gram24_run8 := by decide +kernel

private def box5375_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram24_run8.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba))).map Grid.toRows)
private def box5375_14_gram24_run16 : Option (Grid 12) := box5375_14_gram24_run16Rows.map Grid.ofRows
private theorem box5375_14_gram24_run16_eq : (box5375_14_gram24_run8.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba)) = box5375_14_gram24_run16 := by decide +kernel

private def box5375_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram24_run16.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a164))).map Grid.toRows)
private def box5375_14_gram24_run24 : Option (Grid 12) := box5375_14_gram24_run24Rows.map Grid.ofRows
private theorem box5375_14_gram24_run24_eq : (box5375_14_gram24_run16.bind (run row5375Orientation.signs 8 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a164)) = box5375_14_gram24_run24 := by decide +kernel

private def box5375_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram24_run24.bind (run row5375Orientation.signs 4 0x41b9b4a9b4a8b1a6))).map Grid.toRows)
private def box5375_14_gram24_run32 : Option (Grid 12) := box5375_14_gram24_run32Rows.map Grid.ofRows
private theorem box5375_14_gram24_run32_eq : (box5375_14_gram24_run24.bind (run row5375Orientation.signs 4 0x41b9b4a9b4a8b1a6)) = box5375_14_gram24_run32 := by decide +kernel

private theorem box5375_14_gram24_run : box5375_14_gram23_left.bind (run row5375Orientation.signs 36 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8b5a8b4a864a8a68798b676b340314310) = box5375_14_gram24_run32 :=
  run_from_eq row5375Orientation.signs 8 28 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8b5a8b4a864a8a68798b676b340314310 box5375_14_gram24_run0_eq (run_from_eq row5375Orientation.signs 8 20 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8 box5375_14_gram24_run8_eq (run_from_eq row5375Orientation.signs 8 12 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba box5375_14_gram24_run16_eq (run_from_eq row5375Orientation.signs 8 4 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a164 box5375_14_gram24_run24_eq (box5375_14_gram24_run32_eq))))

def box5375_14_gram24 : Tree 12 := .close 36 0x41b9b4a9b4a8b1a6a486917671a57685b18491846184a1645164a1546154645354614351431097ba96ba43baa4b9a6b865b864b854b8b7a8b5a8b4a864a8a68798b676b340314310
private theorem box5375_14_gram24_checked : box5375_14_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram24_run (by decide +kernel)

private def box5375_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram23_right.bind (run row5375Orientation.signs 8 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a876a8b5a864a8a3b732b7b3a6b28682a5))).map Grid.toRows)
private def box5375_14_gram25_run0 : Option (Grid 12) := box5375_14_gram25_run0Rows.map Grid.ofRows
private theorem box5375_14_gram25_run0_eq : (box5375_14_gram23_right.bind (run row5375Orientation.signs 8 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a876a8b5a864a8a3b732b7b3a6b28682a5)) = box5375_14_gram25_run0 := by decide +kernel

private def box5375_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram25_run0.bind (run row5375Orientation.signs 8 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a8))).map Grid.toRows)
private def box5375_14_gram25_run8 : Option (Grid 12) := box5375_14_gram25_run8Rows.map Grid.ofRows
private theorem box5375_14_gram25_run8_eq : (box5375_14_gram25_run0.bind (run row5375Orientation.signs 8 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a8)) = box5375_14_gram25_run8 := by decide +kernel

private def box5375_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram25_run8.bind (run row5375Orientation.signs 8 0x6541652164702130321074b9516464526032))).map Grid.toRows)
private def box5375_14_gram25_run16 : Option (Grid 12) := box5375_14_gram25_run16Rows.map Grid.ofRows
private theorem box5375_14_gram25_run16_eq : (box5375_14_gram25_run8.bind (run row5375Orientation.signs 8 0x6541652164702130321074b9516464526032)) = box5375_14_gram25_run16 := by decide +kernel

private def box5375_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram25_run16.bind (run row5375Orientation.signs 1 0x6541))).map Grid.toRows)
private def box5375_14_gram25_run24 : Option (Grid 12) := box5375_14_gram25_run24Rows.map Grid.ofRows
private theorem box5375_14_gram25_run24_eq : (box5375_14_gram25_run16.bind (run row5375Orientation.signs 1 0x6541)) = box5375_14_gram25_run24 := by decide +kernel

private theorem box5375_14_gram25_run : box5375_14_gram23_right.bind (run row5375Orientation.signs 25 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a876a8b5a864a8a3b732b7b3a6b28682a5) = box5375_14_gram25_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a876a8b5a864a8a3b732b7b3a6b28682a5 box5375_14_gram25_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a8 box5375_14_gram25_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x6541652164702130321074b9516464526032 box5375_14_gram25_run16_eq (box5375_14_gram25_run24_eq)))

def box5375_14_gram25 : Tree 12 := .close 25 0x6541652164702130321074b9516464526032425140312130431097ba43ba54b8b7a876a8b5a864a8a3b732b7b3a6b28682a5
private theorem box5375_14_gram25_checked : box5375_14_gram25.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box5375_14_gram25_run (by decide +kernel)

def box5375_14_gram23 : Tree 12 := .split 55 0x96ba4031431043b54031b3a643b5a687a3875387a2b6b3a68365816576b3a3875387b3a6b2865186836551a496b7a687a3875387a186a176836576b37163a6875387b3a6836576b3a687a3875387b376836576b3a1738162a3875387b37664b5768583658265a6b865b864b8a685 10 11 (-84128439188682) box5375_14_gram24 box5375_14_gram25
private theorem box5375_14_gram23_checked : box5375_14_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram23_run box5375_14_gram23_left_eq box5375_14_gram23_right_eq box5375_14_gram24_checked box5375_14_gram25_checked

def box5375_14_gram19 : Tree 12 := .split 10 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8 6 8 (-51347244694185) box5375_14_gram20 box5375_14_gram23
private theorem box5375_14_gram19_checked : box5375_14_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box5375_14_gram19_run box5375_14_gram19_left_eq box5375_14_gram19_right_eq box5375_14_gram20_checked box5375_14_gram23_checked

private def box5375_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram18_right.bind (run row5375Orientation.signs 8 0xa0858162806254b882b5b495b7a8b5a8b5a7))).map Grid.toRows)
private def box5375_14_gram26_run0 : Option (Grid 12) := box5375_14_gram26_run0Rows.map Grid.ofRows
private theorem box5375_14_gram26_run0_eq : (box5375_14_gram18_right.bind (run row5375Orientation.signs 8 0xa0858162806254b882b5b495b7a8b5a8b5a7)) = box5375_14_gram26_run0 := by decide +kernel

private def box5375_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram26_run0.bind (run row5375Orientation.signs 1 0xa085))).map Grid.toRows)
private def box5375_14_gram26_run8 : Option (Grid 12) := box5375_14_gram26_run8Rows.map Grid.ofRows
private theorem box5375_14_gram26_run8_eq : (box5375_14_gram26_run0.bind (run row5375Orientation.signs 1 0xa085)) = box5375_14_gram26_run8 := by decide +kernel

private theorem box5375_14_gram26_run : box5375_14_gram18_right.bind (run row5375Orientation.signs 9 0xa0858162806254b882b5b495b7a8b5a8b5a7) = box5375_14_gram26_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0xa0858162806254b882b5b495b7a8b5a8b5a7 box5375_14_gram26_run0_eq (box5375_14_gram26_run8_eq)

private def box5375_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram26_run8 0 0 6 8 (-51347244694185) false).map Grid.toRows)
private def box5375_14_gram26_left : Option (Grid 12) := box5375_14_gram26_leftRows.map Grid.ofRows
private theorem box5375_14_gram26_left_eq : splitChild? row5375Orientation.signs box5375_14_gram26_run8 0 0 6 8 (-51347244694185) false = box5375_14_gram26_left := by decide +kernel

private def box5375_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram26_run8 0 0 6 8 (-51347244694185) true).map Grid.toRows)
private def box5375_14_gram26_right : Option (Grid 12) := box5375_14_gram26_rightRows.map Grid.ofRows
private theorem box5375_14_gram26_right_eq : splitChild? row5375Orientation.signs box5375_14_gram26_run8 0 0 6 8 (-51347244694185) true = box5375_14_gram26_right := by decide +kernel

private def box5375_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram26_left.bind (run row5375Orientation.signs 8 0x8041403143104053816243514031431040b7b07580755162b062506265b8b2868261))).map Grid.toRows)
private def box5375_14_gram27_run0 : Option (Grid 12) := box5375_14_gram27_run0Rows.map Grid.ofRows
private theorem box5375_14_gram27_run0_eq : (box5375_14_gram26_left.bind (run row5375Orientation.signs 8 0x8041403143104053816243514031431040b7b07580755162b062506265b8b2868261)) = box5375_14_gram27_run0 := by decide +kernel

private def box5375_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram27_run0.bind (run row5375Orientation.signs 8 0x8041403143104053816243514031431040b7))).map Grid.toRows)
private def box5375_14_gram27_run8 : Option (Grid 12) := box5375_14_gram27_run8Rows.map Grid.ofRows
private theorem box5375_14_gram27_run8_eq : (box5375_14_gram27_run0.bind (run row5375Orientation.signs 8 0x8041403143104053816243514031431040b7)) = box5375_14_gram27_run8 := by decide +kernel

private def box5375_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram27_run8.bind (run row5375Orientation.signs 1 0x8041))).map Grid.toRows)
private def box5375_14_gram27_run16 : Option (Grid 12) := box5375_14_gram27_run16Rows.map Grid.ofRows
private theorem box5375_14_gram27_run16_eq : (box5375_14_gram27_run8.bind (run row5375Orientation.signs 1 0x8041)) = box5375_14_gram27_run16 := by decide +kernel

private theorem box5375_14_gram27_run : box5375_14_gram26_left.bind (run row5375Orientation.signs 17 0x8041403143104053816243514031431040b7b07580755162b062506265b8b2868261) = box5375_14_gram27_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0x8041403143104053816243514031431040b7b07580755162b062506265b8b2868261 box5375_14_gram27_run0_eq (run_from_eq row5375Orientation.signs 8 1 0x8041403143104053816243514031431040b7 box5375_14_gram27_run8_eq (box5375_14_gram27_run16_eq))

def box5375_14_gram27 : Tree 12 := .close 17 0x8041403143104053816243514031431040b7b07580755162b062506265b8b2868261
private theorem box5375_14_gram27_checked : box5375_14_gram27.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram27_run (by decide +kernel)

private def box5375_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram26_right.bind (run row5375Orientation.signs 8 0x7163b37676b3b072b162b062a6b865b8b286b186a6858261))).map Grid.toRows)
private def box5375_14_gram28_run0 : Option (Grid 12) := box5375_14_gram28_run0Rows.map Grid.ofRows
private theorem box5375_14_gram28_run0_eq : (box5375_14_gram26_right.bind (run row5375Orientation.signs 8 0x7163b37676b3b072b162b062a6b865b8b286b186a6858261)) = box5375_14_gram28_run0 := by decide +kernel

private def box5375_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram28_run0.bind (run row5375Orientation.signs 4 0x7163b37676b3b072))).map Grid.toRows)
private def box5375_14_gram28_run8 : Option (Grid 12) := box5375_14_gram28_run8Rows.map Grid.ofRows
private theorem box5375_14_gram28_run8_eq : (box5375_14_gram28_run0.bind (run row5375Orientation.signs 4 0x7163b37676b3b072)) = box5375_14_gram28_run8 := by decide +kernel

private theorem box5375_14_gram28_run : box5375_14_gram26_right.bind (run row5375Orientation.signs 12 0x7163b37676b3b072b162b062a6b865b8b286b186a6858261) = box5375_14_gram28_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x7163b37676b3b072b162b062a6b865b8b286b186a6858261 box5375_14_gram28_run0_eq (box5375_14_gram28_run8_eq)

private def box5375_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram28_run8 0 0 10 11 (-47228387902034) false).map Grid.toRows)
private def box5375_14_gram28_left : Option (Grid 12) := box5375_14_gram28_leftRows.map Grid.ofRows
private theorem box5375_14_gram28_left_eq : splitChild? row5375Orientation.signs box5375_14_gram28_run8 0 0 10 11 (-47228387902034) false = box5375_14_gram28_left := by decide +kernel

private def box5375_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_14_gram28_run8 0 0 10 11 (-47228387902034) true).map Grid.toRows)
private def box5375_14_gram28_right : Option (Grid 12) := box5375_14_gram28_rightRows.map Grid.ofRows
private theorem box5375_14_gram28_right_eq : splitChild? row5375Orientation.signs box5375_14_gram28_run8 0 0 10 11 (-47228387902034) true = box5375_14_gram28_right := by decide +kernel

private def box5375_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram28_left.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba97ba95baa6b876b865b8b7a8b5a8a3b7))).map Grid.toRows)
private def box5375_14_gram29_run0 : Option (Grid 12) := box5375_14_gram29_run0Rows.map Grid.ofRows
private theorem box5375_14_gram29_run0_eq : (box5375_14_gram28_left.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba97ba95baa6b876b865b8b7a8b5a8a3b7)) = box5375_14_gram29_run0 := by decide +kernel

private def box5375_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram29_run0.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba))).map Grid.toRows)
private def box5375_14_gram29_run8 : Option (Grid 12) := box5375_14_gram29_run8Rows.map Grid.ofRows
private theorem box5375_14_gram29_run8_eq : (box5375_14_gram29_run0.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba)) = box5375_14_gram29_run8 := by decide +kernel

private def box5375_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram29_run8.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b3))).map Grid.toRows)
private def box5375_14_gram29_run16 : Option (Grid 12) := box5375_14_gram29_run16Rows.map Grid.ofRows
private theorem box5375_14_gram29_run16_eq : (box5375_14_gram29_run8.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b3)) = box5375_14_gram29_run16 := by decide +kernel

private def box5375_14_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram29_run16.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b7))).map Grid.toRows)
private def box5375_14_gram29_run24 : Option (Grid 12) := box5375_14_gram29_run24Rows.map Grid.ofRows
private theorem box5375_14_gram29_run24_eq : (box5375_14_gram29_run16.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b7)) = box5375_14_gram29_run24 := by decide +kernel

private def box5375_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram29_run24.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b7))).map Grid.toRows)
private def box5375_14_gram29_run32 : Option (Grid 12) := box5375_14_gram29_run32Rows.map Grid.ofRows
private theorem box5375_14_gram29_run32_eq : (box5375_14_gram29_run24.bind (run row5375Orientation.signs 8 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b7)) = box5375_14_gram29_run32 := by decide +kernel

private def box5375_14_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram29_run32.bind (run row5375Orientation.signs 7 0x21b661b551b4b1949154915351b2))).map Grid.toRows)
private def box5375_14_gram29_run40 : Option (Grid 12) := box5375_14_gram29_run40Rows.map Grid.ofRows
private theorem box5375_14_gram29_run40_eq : (box5375_14_gram29_run32.bind (run row5375Orientation.signs 7 0x21b661b551b4b1949154915351b2)) = box5375_14_gram29_run40 := by decide +kernel

private theorem box5375_14_gram29_run : box5375_14_gram28_left.bind (run row5375Orientation.signs 47 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba97ba95baa6b876b865b8b7a8b5a8a3b7) = box5375_14_gram29_run40 :=
  run_from_eq row5375Orientation.signs 8 39 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba97ba95baa6b876b865b8b7a8b5a8a3b7 box5375_14_gram29_run0_eq (run_from_eq row5375Orientation.signs 8 31 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba box5375_14_gram29_run8_eq (run_from_eq row5375Orientation.signs 8 23 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b3 box5375_14_gram29_run16_eq (run_from_eq row5375Orientation.signs 8 15 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b7 box5375_14_gram29_run24_eq (run_from_eq row5375Orientation.signs 8 7 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b7 box5375_14_gram29_run32_eq (box5375_14_gram29_run40_eq)))))

def box5375_14_gram29 : Tree 12 := .close 47 0x21b661b551b4b1949154915351b2b1625142b26193514251b1a993b7a1b751b7b3a6a1869186518671b951a9a6b796b7a3b7a186b3764285b184918476b38162a120a0b7b37682b59875a06398ba97ba95baa6b876b865b8b7a8b5a8a3b7
private theorem box5375_14_gram29_checked : box5375_14_gram29.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box5375_14_gram29_run (by decide +kernel)

private def box5375_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram28_right.bind (run row5375Orientation.signs 8 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5b495a495a12095ba54b8b5a8a1b7a0b7))).map Grid.toRows)
private def box5375_14_gram30_run0 : Option (Grid 12) := box5375_14_gram30_run0Rows.map Grid.ofRows
private theorem box5375_14_gram30_run0_eq : (box5375_14_gram28_right.bind (run row5375Orientation.signs 8 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5b495a495a12095ba54b8b5a8a1b7a0b7)) = box5375_14_gram30_run0 := by decide +kernel

private def box5375_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram30_run0.bind (run row5375Orientation.signs 8 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5))).map Grid.toRows)
private def box5375_14_gram30_run8 : Option (Grid 12) := box5375_14_gram30_run8Rows.map Grid.ofRows
private theorem box5375_14_gram30_run8_eq : (box5375_14_gram30_run0.bind (run row5375Orientation.signs 8 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5)) = box5375_14_gram30_run8 := by decide +kernel

private def box5375_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_14_gram30_run8.bind (run row5375Orientation.signs 7 0xb362b352b2613261b25121303210))).map Grid.toRows)
private def box5375_14_gram30_run16 : Option (Grid 12) := box5375_14_gram30_run16Rows.map Grid.ofRows
private theorem box5375_14_gram30_run16_eq : (box5375_14_gram30_run8.bind (run row5375Orientation.signs 7 0xb362b352b2613261b25121303210)) = box5375_14_gram30_run16 := by decide +kernel

private theorem box5375_14_gram30_run : box5375_14_gram28_right.bind (run row5375Orientation.signs 23 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5b495a495a12095ba54b8b5a8a1b7a0b7) = box5375_14_gram30_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5b495a495a12095ba54b8b5a8a1b7a0b7 box5375_14_gram30_run0_eq (run_from_eq row5375Orientation.signs 8 7 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5 box5375_14_gram30_run8_eq (box5375_14_gram30_run16_eq))

def box5375_14_gram30 : Tree 12 := .close 23 0xb362b352b2613261b2512130321021b6518651a4b1848162a4b8a18682b5b495a495a12095ba54b8b5a8a1b7a0b7
private theorem box5375_14_gram30_checked : box5375_14_gram30.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box5375_14_gram30_run (by decide +kernel)

def box5375_14_gram28 : Tree 12 := .split 12 0x7163b37676b3b072b162b062a6b865b8b286b186a6858261 10 11 (-47228387902034) box5375_14_gram29 box5375_14_gram30
private theorem box5375_14_gram28_checked : box5375_14_gram28.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram28_run box5375_14_gram28_left_eq box5375_14_gram28_right_eq box5375_14_gram29_checked box5375_14_gram30_checked

def box5375_14_gram26 : Tree 12 := .split 9 0xa0858162806254b882b5b495b7a8b5a8b5a7 6 8 (-51347244694185) box5375_14_gram27 box5375_14_gram28
private theorem box5375_14_gram26_checked : box5375_14_gram26.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram26_run box5375_14_gram26_left_eq box5375_14_gram26_right_eq box5375_14_gram27_checked box5375_14_gram28_checked

def box5375_14_gram18 : Tree 12 := .split 0 0x0 10 11 (-65678413545358) box5375_14_gram19 box5375_14_gram26
private theorem box5375_14_gram18_checked : box5375_14_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram18_run box5375_14_gram18_left_eq box5375_14_gram18_right_eq box5375_14_gram19_checked box5375_14_gram26_checked

def box5375_14_gram10 : Tree 12 := .split 0 0x0 6 8 (-73916127129659) box5375_14_gram11 box5375_14_gram18
private theorem box5375_14_gram10_checked : box5375_14_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram10_run box5375_14_gram10_left_eq box5375_14_gram10_right_eq box5375_14_gram11_checked box5375_14_gram18_checked

def box5375_14_gram8 : Tree 12 := .split 22 0x6032213032612130321021303210326121303210326121303210326121303210326121303210326121303210 10 11 (-102578464832005) box5375_14_gram9 box5375_14_gram10
private theorem box5375_14_gram8_checked : box5375_14_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_14_gram8_run box5375_14_gram8_left_eq box5375_14_gram8_right_eq box5375_14_gram9_checked box5375_14_gram10_checked

def box5375_14_gram0 : Tree 12 := .split 11 0xb37632612130b4a874a8ba87b0735163326140315120 6 8 (-119053892000608) box5375_14_gram1 box5375_14_gram8
private theorem box5375_14_gram0_checked : box5375_14_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_14_start = true :=
  Tree.checkToFrom_split_eq box5375_14_gram0_run box5375_14_gram0_left_eq box5375_14_gram0_right_eq box5375_14_gram1_checked box5375_14_gram8_checked

def box5375_14 : CoherenceTree 12 := .box box5375_14_gram0

theorem box5375_14_checked : box5375_14.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5375_14_gram0)
    box5375_14_start_eq box5375_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
