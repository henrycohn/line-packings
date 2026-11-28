module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.Bounds

/-! # Gram checks for row 5498 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram0_left.bind (run row5498Orientation.signs 8 0x3261213032107263506232612130603232613210))).map Grid.toRows)
private def box5498_2_gram1_run0 : Option (Grid 12) := box5498_2_gram1_run0Rows.map Grid.ofRows
private theorem box5498_2_gram1_run0_eq : (box5498_2_gram0_left.bind (run row5498Orientation.signs 8 0x3261213032107263506232612130603232613210)) = box5498_2_gram1_run0 := by decide +kernel

private def box5498_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram1_run0.bind (run row5498Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5498_2_gram1_run8 : Option (Grid 12) := box5498_2_gram1_run8Rows.map Grid.ofRows
private theorem box5498_2_gram1_run8_eq : (box5498_2_gram1_run0.bind (run row5498Orientation.signs 2 0x32612130)) = box5498_2_gram1_run8 := by decide +kernel

private theorem box5498_2_gram1_run : box5498_2_gram0_left.bind (run row5498Orientation.signs 10 0x3261213032107263506232612130603232613210) = box5498_2_gram1_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x3261213032107263506232612130603232613210 box5498_2_gram1_run0_eq (box5498_2_gram1_run8_eq)

private def box5498_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram1_run8 0 0 3 8 (110324860391599) false).map Grid.toRows)
private def box5498_2_gram1_left : Option (Grid 12) := box5498_2_gram1_leftRows.map Grid.ofRows
private theorem box5498_2_gram1_left_eq : splitChild? row5498Orientation.signs box5498_2_gram1_run8 0 0 3 8 (110324860391599) false = box5498_2_gram1_left := by decide +kernel

private def box5498_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram1_run8 0 0 3 8 (110324860391599) true).map Grid.toRows)
private def box5498_2_gram1_right : Option (Grid 12) := box5498_2_gram1_rightRows.map Grid.ofRows
private theorem box5498_2_gram1_right_eq : splitChild? row5498Orientation.signs box5498_2_gram1_run8 0 0 3 8 (110324860391599) true = box5498_2_gram1_right := by decide +kernel

private theorem box5498_2_gram2_run : box5498_2_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram1_left

private def box5498_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram1_left 0 0 2 8 (-157610525625456) false).map Grid.toRows)
private def box5498_2_gram2_left : Option (Grid 12) := box5498_2_gram2_leftRows.map Grid.ofRows
private theorem box5498_2_gram2_left_eq : splitChild? row5498Orientation.signs box5498_2_gram1_left 0 0 2 8 (-157610525625456) false = box5498_2_gram2_left := by decide +kernel

private def box5498_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram1_left 0 0 2 8 (-157610525625456) true).map Grid.toRows)
private def box5498_2_gram2_right : Option (Grid 12) := box5498_2_gram2_rightRows.map Grid.ofRows
private theorem box5498_2_gram2_right_eq : splitChild? row5498Orientation.signs box5498_2_gram1_left 0 0 2 8 (-157610525625456) true = box5498_2_gram2_right := by decide +kernel

private def box5498_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652))).map Grid.toRows)
private def box5498_2_gram3_run0 : Option (Grid 12) := box5498_2_gram3_run0Rows.map Grid.ofRows
private theorem box5498_2_gram3_run0_eq : (box5498_2_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652)) = box5498_2_gram3_run0 := by decide +kernel

private theorem box5498_2_gram3_run : box5498_2_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652) = box5498_2_gram3_run0 :=
  box5498_2_gram3_run0_eq

private def box5498_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram3_run0 0 0 3 8 (63039195157742) false).map Grid.toRows)
private def box5498_2_gram3_left : Option (Grid 12) := box5498_2_gram3_leftRows.map Grid.ofRows
private theorem box5498_2_gram3_left_eq : splitChild? row5498Orientation.signs box5498_2_gram3_run0 0 0 3 8 (63039195157742) false = box5498_2_gram3_left := by decide +kernel

private def box5498_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram3_run0 0 0 3 8 (63039195157742) true).map Grid.toRows)
private def box5498_2_gram3_right : Option (Grid 12) := box5498_2_gram3_rightRows.map Grid.ofRows
private theorem box5498_2_gram3_right_eq : splitChild? row5498Orientation.signs box5498_2_gram3_run0 0 0 3 8 (63039195157742) true = box5498_2_gram3_right := by decide +kernel

private def box5498_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram3_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_2_gram4_run0 : Option (Grid 12) := box5498_2_gram4_run0Rows.map Grid.ofRows
private theorem box5498_2_gram4_run0_eq : (box5498_2_gram3_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_2_gram4_run0 := by decide +kernel

private theorem box5498_2_gram4_run : box5498_2_gram3_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_2_gram4_run0 :=
  box5498_2_gram4_run0_eq

private def box5498_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram4_run0 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram4_left : Option (Grid 12) := box5498_2_gram4_leftRows.map Grid.ofRows
private theorem box5498_2_gram4_left_eq : splitChild? row5498Orientation.signs box5498_2_gram4_run0 0 0 2 3 (78145238858513) false = box5498_2_gram4_left := by decide +kernel

private def box5498_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram4_run0 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram4_right : Option (Grid 12) := box5498_2_gram4_rightRows.map Grid.ofRows
private theorem box5498_2_gram4_right_eq : splitChild? row5498Orientation.signs box5498_2_gram4_run0 0 0 2 3 (78145238858513) true = box5498_2_gram4_right := by decide +kernel

private def box5498_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram4_left.bind (run row5498Orientation.signs 5 0x32612130532050626032))).map Grid.toRows)
private def box5498_2_gram5_run0 : Option (Grid 12) := box5498_2_gram5_run0Rows.map Grid.ofRows
private theorem box5498_2_gram5_run0_eq : (box5498_2_gram4_left.bind (run row5498Orientation.signs 5 0x32612130532050626032)) = box5498_2_gram5_run0 := by decide +kernel

private theorem box5498_2_gram5_run : box5498_2_gram4_left.bind (run row5498Orientation.signs 5 0x32612130532050626032) = box5498_2_gram5_run0 :=
  box5498_2_gram5_run0_eq

private def box5498_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram5_run0 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram5_left : Option (Grid 12) := box5498_2_gram5_leftRows.map Grid.ofRows
private theorem box5498_2_gram5_left_eq : splitChild? row5498Orientation.signs box5498_2_gram5_run0 0 0 2 8 (-181253358242384) false = box5498_2_gram5_left := by decide +kernel

private def box5498_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram5_run0 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram5_right : Option (Grid 12) := box5498_2_gram5_rightRows.map Grid.ofRows
private theorem box5498_2_gram5_right_eq : splitChild? row5498Orientation.signs box5498_2_gram5_run0 0 0 2 8 (-181253358242384) true = box5498_2_gram5_right := by decide +kernel

private def box5498_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram5_left.bind (run row5498Orientation.signs 4 0x5387758383525382))).map Grid.toRows)
private def box5498_2_gram6_run0 : Option (Grid 12) := box5498_2_gram6_run0Rows.map Grid.ofRows
private theorem box5498_2_gram6_run0_eq : (box5498_2_gram5_left.bind (run row5498Orientation.signs 4 0x5387758383525382)) = box5498_2_gram6_run0 := by decide +kernel

private theorem box5498_2_gram6_run : box5498_2_gram5_left.bind (run row5498Orientation.signs 4 0x5387758383525382) = box5498_2_gram6_run0 :=
  box5498_2_gram6_run0_eq

def box5498_2_gram6 : Tree 12 := .close 4 0x5387758383525382
private theorem box5498_2_gram6_checked : box5498_2_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram6_run (by decide +kernel)

private def box5498_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132))).map Grid.toRows)
private def box5498_2_gram7_run0 : Option (Grid 12) := box5498_2_gram7_run0Rows.map Grid.ofRows
private theorem box5498_2_gram7_run0_eq : (box5498_2_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132)) = box5498_2_gram7_run0 := by decide +kernel

private theorem box5498_2_gram7_run : box5498_2_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132) = box5498_2_gram7_run0 :=
  box5498_2_gram7_run0_eq

def box5498_2_gram7 : Tree 12 := .close 8 0x72312130728532857583718353828132
private theorem box5498_2_gram7_checked : box5498_2_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram7_run (by decide +kernel)

def box5498_2_gram5 : Tree 12 := .split 5 0x32612130532050626032 2 8 (-181253358242384) box5498_2_gram6 box5498_2_gram7
private theorem box5498_2_gram5_checked : box5498_2_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram5_run box5498_2_gram5_left_eq box5498_2_gram5_right_eq box5498_2_gram6_checked box5498_2_gram7_checked

private def box5498_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram4_right.bind (run row5498Orientation.signs 8 0x5320321050626132603221303210213032102130))).map Grid.toRows)
private def box5498_2_gram8_run0 : Option (Grid 12) := box5498_2_gram8_run0Rows.map Grid.ofRows
private theorem box5498_2_gram8_run0_eq : (box5498_2_gram4_right.bind (run row5498Orientation.signs 8 0x5320321050626132603221303210213032102130)) = box5498_2_gram8_run0 := by decide +kernel

private def box5498_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram8_run0.bind (run row5498Orientation.signs 2 0x53203210))).map Grid.toRows)
private def box5498_2_gram8_run8 : Option (Grid 12) := box5498_2_gram8_run8Rows.map Grid.ofRows
private theorem box5498_2_gram8_run8_eq : (box5498_2_gram8_run0.bind (run row5498Orientation.signs 2 0x53203210)) = box5498_2_gram8_run8 := by decide +kernel

private theorem box5498_2_gram8_run : box5498_2_gram4_right.bind (run row5498Orientation.signs 10 0x5320321050626132603221303210213032102130) = box5498_2_gram8_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x5320321050626132603221303210213032102130 box5498_2_gram8_run0_eq (box5498_2_gram8_run8_eq)

private def box5498_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram8_run8 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram8_left : Option (Grid 12) := box5498_2_gram8_leftRows.map Grid.ofRows
private theorem box5498_2_gram8_left_eq : splitChild? row5498Orientation.signs box5498_2_gram8_run8 0 0 2 8 (-181253358242384) false = box5498_2_gram8_left := by decide +kernel

private def box5498_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram8_run8 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram8_right : Option (Grid 12) := box5498_2_gram8_rightRows.map Grid.ofRows
private theorem box5498_2_gram8_right_eq : splitChild? row5498Orientation.signs box5498_2_gram8_run8 0 0 2 8 (-181253358242384) true = box5498_2_gram8_right := by decide +kernel

private def box5498_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram8_left.bind (run row5498Orientation.signs 8 0xb162b470b0624031b2857483b5824381b285b582536281328032b285b5826582816280628652))).map Grid.toRows)
private def box5498_2_gram9_run0 : Option (Grid 12) := box5498_2_gram9_run0Rows.map Grid.ofRows
private theorem box5498_2_gram9_run0_eq : (box5498_2_gram8_left.bind (run row5498Orientation.signs 8 0xb162b470b0624031b2857483b5824381b285b582536281328032b285b5826582816280628652)) = box5498_2_gram9_run0 := by decide +kernel

private def box5498_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram9_run0.bind (run row5498Orientation.signs 8 0xb162b470b0624031b2857483b5824381b285b5825362))).map Grid.toRows)
private def box5498_2_gram9_run8 : Option (Grid 12) := box5498_2_gram9_run8Rows.map Grid.ofRows
private theorem box5498_2_gram9_run8_eq : (box5498_2_gram9_run0.bind (run row5498Orientation.signs 8 0xb162b470b0624031b2857483b5824381b285b5825362)) = box5498_2_gram9_run8 := by decide +kernel

private def box5498_2_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram9_run8.bind (run row5498Orientation.signs 3 0xb162b470b062))).map Grid.toRows)
private def box5498_2_gram9_run16 : Option (Grid 12) := box5498_2_gram9_run16Rows.map Grid.ofRows
private theorem box5498_2_gram9_run16_eq : (box5498_2_gram9_run8.bind (run row5498Orientation.signs 3 0xb162b470b062)) = box5498_2_gram9_run16 := by decide +kernel

private theorem box5498_2_gram9_run : box5498_2_gram8_left.bind (run row5498Orientation.signs 19 0xb162b470b0624031b2857483b5824381b285b582536281328032b285b5826582816280628652) = box5498_2_gram9_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0xb162b470b0624031b2857483b5824381b285b582536281328032b285b5826582816280628652 box5498_2_gram9_run0_eq (run_from_eq row5498Orientation.signs 8 3 0xb162b470b0624031b2857483b5824381b285b5825362 box5498_2_gram9_run8_eq (box5498_2_gram9_run16_eq))

private def box5498_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram9_run16 0 0 3 8 (39396362540814) false).map Grid.toRows)
private def box5498_2_gram9_left : Option (Grid 12) := box5498_2_gram9_leftRows.map Grid.ofRows
private theorem box5498_2_gram9_left_eq : splitChild? row5498Orientation.signs box5498_2_gram9_run16 0 0 3 8 (39396362540814) false = box5498_2_gram9_left := by decide +kernel

private def box5498_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram9_run16 0 0 3 8 (39396362540814) true).map Grid.toRows)
private def box5498_2_gram9_right : Option (Grid 12) := box5498_2_gram9_rightRows.map Grid.ofRows
private theorem box5498_2_gram9_right_eq : splitChild? row5498Orientation.signs box5498_2_gram9_run16 0 0 3 8 (39396362540814) true = box5498_2_gram9_right := by decide +kernel

private def box5498_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram9_left.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b18476837583518370834083817380736582538286328132803243818630))).map Grid.toRows)
private def box5498_2_gram10_run0 : Option (Grid 12) := box5498_2_gram10_run0Rows.map Grid.ofRows
private theorem box5498_2_gram10_run0_eq : (box5498_2_gram9_left.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b18476837583518370834083817380736582538286328132803243818630)) = box5498_2_gram10_run0 := by decide +kernel

private def box5498_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram10_run0.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b184768375835183708340838173))).map Grid.toRows)
private def box5498_2_gram10_run8 : Option (Grid 12) := box5498_2_gram10_run8Rows.map Grid.ofRows
private theorem box5498_2_gram10_run8_eq : (box5498_2_gram10_run0.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b184768375835183708340838173)) = box5498_2_gram10_run8 := by decide +kernel

private def box5498_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram10_run8.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b076))).map Grid.toRows)
private def box5498_2_gram10_run16 : Option (Grid 12) := box5498_2_gram10_run16Rows.map Grid.ofRows
private theorem box5498_2_gram10_run16_eq : (box5498_2_gram10_run8.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b076)) = box5498_2_gram10_run16 := by decide +kernel

private def box5498_2_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram10_run16.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b541))).map Grid.toRows)
private def box5498_2_gram10_run24 : Option (Grid 12) := box5498_2_gram10_run24Rows.map Grid.ofRows
private theorem box5498_2_gram10_run24_eq : (box5498_2_gram10_run16.bind (run row5498Orientation.signs 8 0xb5425461b2614261b4516451b2514251b541)) = box5498_2_gram10_run24 := by decide +kernel

private def box5498_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram10_run24.bind (run row5498Orientation.signs 1 0xb542))).map Grid.toRows)
private def box5498_2_gram10_run32 : Option (Grid 12) := box5498_2_gram10_run32Rows.map Grid.ofRows
private theorem box5498_2_gram10_run32_eq : (box5498_2_gram10_run24.bind (run row5498Orientation.signs 1 0xb542)) = box5498_2_gram10_run32 := by decide +kernel

private theorem box5498_2_gram10_run : box5498_2_gram9_left.bind (run row5498Orientation.signs 33 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b18476837583518370834083817380736582538286328132803243818630) = box5498_2_gram10_run32 :=
  run_from_eq row5498Orientation.signs 8 25 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b18476837583518370834083817380736582538286328132803243818630 box5498_2_gram10_run0_eq (run_from_eq row5498Orientation.signs 8 17 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b184768375835183708340838173 box5498_2_gram10_run8_eq (run_from_eq row5498Orientation.signs 8 9 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b076 box5498_2_gram10_run16_eq (run_from_eq row5498Orientation.signs 8 1 0xb5425461b2614261b4516451b2514251b541 box5498_2_gram10_run24_eq (box5498_2_gram10_run32_eq))))

def box5498_2_gram10 : Tree 12 := .close 33 0xb5425461b2614261b4516451b2514251b54165416521b4705120421064b85087b0766485b18476837583518370834083817380736582538286328132803243818630
private theorem box5498_2_gram10_checked : box5498_2_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram10_run (by decide +kernel)

private def box5498_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_2_gram11_run0 : Option (Grid 12) := box5498_2_gram11_run0Rows.map Grid.ofRows
private theorem box5498_2_gram11_run0_eq : (box5498_2_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_2_gram11_run0 := by decide +kernel

private theorem box5498_2_gram11_run : box5498_2_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_2_gram11_run0 :=
  box5498_2_gram11_run0_eq

def box5498_2_gram11 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_2_gram11_checked : box5498_2_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram11_run (by decide +kernel)

def box5498_2_gram9 : Tree 12 := .split 19 0xb162b470b0624031b2857483b5824381b285b582536281328032b285b5826582816280628652 3 8 (39396362540814) box5498_2_gram10 box5498_2_gram11
private theorem box5498_2_gram9_checked : box5498_2_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram9_run box5498_2_gram9_left_eq box5498_2_gram9_right_eq box5498_2_gram10_checked box5498_2_gram11_checked

private def box5498_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram8_right.bind (run row5498Orientation.signs 8 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b5828032438172317285758371835183538280628132))).map Grid.toRows)
private def box5498_2_gram12_run0 : Option (Grid 12) := box5498_2_gram12_run0Rows.map Grid.ofRows
private theorem box5498_2_gram12_run0_eq : (box5498_2_gram8_right.bind (run row5498Orientation.signs 8 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b5828032438172317285758371835183538280628132)) = box5498_2_gram12_run0 := by decide +kernel

private def box5498_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram12_run0.bind (run row5498Orientation.signs 8 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b58280324381))).map Grid.toRows)
private def box5498_2_gram12_run8 : Option (Grid 12) := box5498_2_gram12_run8Rows.map Grid.ofRows
private theorem box5498_2_gram12_run8_eq : (box5498_2_gram12_run0.bind (run row5498Orientation.signs 8 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b58280324381)) = box5498_2_gram12_run8 := by decide +kernel

private def box5498_2_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram12_run8.bind (run row5498Orientation.signs 8 0x74323241742143217480428340834031432142b8b4704021))).map Grid.toRows)
private def box5498_2_gram12_run16 : Option (Grid 12) := box5498_2_gram12_run16Rows.map Grid.ofRows
private theorem box5498_2_gram12_run16_eq : (box5498_2_gram12_run8.bind (run row5498Orientation.signs 8 0x74323241742143217480428340834031432142b8b4704021)) = box5498_2_gram12_run16 := by decide +kernel

private def box5498_2_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram12_run16.bind (run row5498Orientation.signs 4 0x7432324174214321))).map Grid.toRows)
private def box5498_2_gram12_run24 : Option (Grid 12) := box5498_2_gram12_run24Rows.map Grid.ofRows
private theorem box5498_2_gram12_run24_eq : (box5498_2_gram12_run16.bind (run row5498Orientation.signs 4 0x7432324174214321)) = box5498_2_gram12_run24 := by decide +kernel

private theorem box5498_2_gram12_run : box5498_2_gram8_right.bind (run row5498Orientation.signs 28 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b5828032438172317285758371835183538280628132) = box5498_2_gram12_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b5828032438172317285758371835183538280628132 box5498_2_gram12_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b58280324381 box5498_2_gram12_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x74323241742143217480428340834031432142b8b4704021 box5498_2_gram12_run16_eq (box5498_2_gram12_run24_eq)))

def box5498_2_gram12 : Tree 12 := .close 28 0x74323241742143217480428340834031432142b8b4704021b062425151205087b285b5828032438172317285758371835183538280628132
private theorem box5498_2_gram12_checked : box5498_2_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram12_run (by decide +kernel)

def box5498_2_gram8 : Tree 12 := .split 10 0x5320321050626132603221303210213032102130 2 8 (-181253358242384) box5498_2_gram9 box5498_2_gram12
private theorem box5498_2_gram8_checked : box5498_2_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram8_run box5498_2_gram8_left_eq box5498_2_gram8_right_eq box5498_2_gram9_checked box5498_2_gram12_checked

def box5498_2_gram4 : Tree 12 := .split 2 0x53878073 2 3 (78145238858513) box5498_2_gram5 box5498_2_gram8
private theorem box5498_2_gram4_checked : box5498_2_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram4_run box5498_2_gram4_left_eq box5498_2_gram4_right_eq box5498_2_gram5_checked box5498_2_gram8_checked

private theorem box5498_2_gram13_run : box5498_2_gram3_right.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram3_right :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram3_right

private def box5498_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram3_right 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram13_left : Option (Grid 12) := box5498_2_gram13_leftRows.map Grid.ofRows
private theorem box5498_2_gram13_left_eq : splitChild? row5498Orientation.signs box5498_2_gram3_right 0 0 2 3 (78145238858513) false = box5498_2_gram13_left := by decide +kernel

private def box5498_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram3_right 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram13_right : Option (Grid 12) := box5498_2_gram13_rightRows.map Grid.ofRows
private theorem box5498_2_gram13_right_eq : splitChild? row5498Orientation.signs box5498_2_gram3_right 0 0 2 3 (78145238858513) true = box5498_2_gram13_right := by decide +kernel

private def box5498_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram13_left.bind (run row5498Orientation.signs 6 0x326161302130603232612130))).map Grid.toRows)
private def box5498_2_gram14_run0 : Option (Grid 12) := box5498_2_gram14_run0Rows.map Grid.ofRows
private theorem box5498_2_gram14_run0_eq : (box5498_2_gram13_left.bind (run row5498Orientation.signs 6 0x326161302130603232612130)) = box5498_2_gram14_run0 := by decide +kernel

private theorem box5498_2_gram14_run : box5498_2_gram13_left.bind (run row5498Orientation.signs 6 0x326161302130603232612130) = box5498_2_gram14_run0 :=
  box5498_2_gram14_run0_eq

private def box5498_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram14_run0 0 0 3 8 (86682027774670) false).map Grid.toRows)
private def box5498_2_gram14_left : Option (Grid 12) := box5498_2_gram14_leftRows.map Grid.ofRows
private theorem box5498_2_gram14_left_eq : splitChild? row5498Orientation.signs box5498_2_gram14_run0 0 0 3 8 (86682027774670) false = box5498_2_gram14_left := by decide +kernel

private def box5498_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram14_run0 0 0 3 8 (86682027774670) true).map Grid.toRows)
private def box5498_2_gram14_right : Option (Grid 12) := box5498_2_gram14_rightRows.map Grid.ofRows
private theorem box5498_2_gram14_right_eq : splitChild? row5498Orientation.signs box5498_2_gram14_run0 0 0 3 8 (86682027774670) true = box5498_2_gram14_right := by decide +kernel

private def box5498_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram14_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_2_gram15_run0 : Option (Grid 12) := box5498_2_gram15_run0Rows.map Grid.ofRows
private theorem box5498_2_gram15_run0_eq : (box5498_2_gram14_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_2_gram15_run0 := by decide +kernel

private theorem box5498_2_gram15_run : box5498_2_gram14_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_2_gram15_run0 :=
  box5498_2_gram15_run0_eq

private def box5498_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram15_run0 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram15_left : Option (Grid 12) := box5498_2_gram15_leftRows.map Grid.ofRows
private theorem box5498_2_gram15_left_eq : splitChild? row5498Orientation.signs box5498_2_gram15_run0 0 0 2 8 (-181253358242384) false = box5498_2_gram15_left := by decide +kernel

private def box5498_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram15_run0 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram15_right : Option (Grid 12) := box5498_2_gram15_rightRows.map Grid.ofRows
private theorem box5498_2_gram15_right_eq : splitChild? row5498Orientation.signs box5498_2_gram15_run0 0 0 2 8 (-181253358242384) true = box5498_2_gram15_right := by decide +kernel

private def box5498_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram15_left.bind (run row5498Orientation.signs 5 0x85325382536265828652))).map Grid.toRows)
private def box5498_2_gram16_run0 : Option (Grid 12) := box5498_2_gram16_run0Rows.map Grid.ofRows
private theorem box5498_2_gram16_run0_eq : (box5498_2_gram15_left.bind (run row5498Orientation.signs 5 0x85325382536265828652)) = box5498_2_gram16_run0 := by decide +kernel

private theorem box5498_2_gram16_run : box5498_2_gram15_left.bind (run row5498Orientation.signs 5 0x85325382536265828652) = box5498_2_gram16_run0 :=
  box5498_2_gram16_run0_eq

def box5498_2_gram16 : Tree 12 := .close 5 0x85325382536265828652
private theorem box5498_2_gram16_checked : box5498_2_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram16_run (by decide +kernel)

private def box5498_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram15_right.bind (run row5498Orientation.signs 4 0x8253538253626582))).map Grid.toRows)
private def box5498_2_gram17_run0 : Option (Grid 12) := box5498_2_gram17_run0Rows.map Grid.ofRows
private theorem box5498_2_gram17_run0_eq : (box5498_2_gram15_right.bind (run row5498Orientation.signs 4 0x8253538253626582)) = box5498_2_gram17_run0 := by decide +kernel

private theorem box5498_2_gram17_run : box5498_2_gram15_right.bind (run row5498Orientation.signs 4 0x8253538253626582) = box5498_2_gram17_run0 :=
  box5498_2_gram17_run0_eq

def box5498_2_gram17 : Tree 12 := .close 4 0x8253538253626582
private theorem box5498_2_gram17_checked : box5498_2_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram17_run (by decide +kernel)

def box5498_2_gram15 : Tree 12 := .split 1 0x5387 2 8 (-181253358242384) box5498_2_gram16 box5498_2_gram17
private theorem box5498_2_gram15_checked : box5498_2_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram15_run box5498_2_gram15_left_eq box5498_2_gram15_right_eq box5498_2_gram16_checked box5498_2_gram17_checked

private def box5498_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram14_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_2_gram18_run0 : Option (Grid 12) := box5498_2_gram18_run0Rows.map Grid.ofRows
private theorem box5498_2_gram18_run0_eq : (box5498_2_gram14_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_2_gram18_run0 := by decide +kernel

private theorem box5498_2_gram18_run : box5498_2_gram14_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_2_gram18_run0 :=
  box5498_2_gram18_run0_eq

private def box5498_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram18_run0 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram18_left : Option (Grid 12) := box5498_2_gram18_leftRows.map Grid.ofRows
private theorem box5498_2_gram18_left_eq : splitChild? row5498Orientation.signs box5498_2_gram18_run0 0 0 2 8 (-181253358242384) false = box5498_2_gram18_left := by decide +kernel

private def box5498_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram18_run0 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram18_right : Option (Grid 12) := box5498_2_gram18_rightRows.map Grid.ofRows
private theorem box5498_2_gram18_right_eq : splitChild? row5498Orientation.signs box5498_2_gram18_run0 0 0 2 8 (-181253358242384) true = box5498_2_gram18_right := by decide +kernel

private def box5498_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram18_left.bind (run row5498Orientation.signs 8 0x85323285538775b8b58253825362b285658286528632))).map Grid.toRows)
private def box5498_2_gram19_run0 : Option (Grid 12) := box5498_2_gram19_run0Rows.map Grid.ofRows
private theorem box5498_2_gram19_run0_eq : (box5498_2_gram18_left.bind (run row5498Orientation.signs 8 0x85323285538775b8b58253825362b285658286528632)) = box5498_2_gram19_run0 := by decide +kernel

private def box5498_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram19_run0.bind (run row5498Orientation.signs 3 0x853232855387))).map Grid.toRows)
private def box5498_2_gram19_run8 : Option (Grid 12) := box5498_2_gram19_run8Rows.map Grid.ofRows
private theorem box5498_2_gram19_run8_eq : (box5498_2_gram19_run0.bind (run row5498Orientation.signs 3 0x853232855387)) = box5498_2_gram19_run8 := by decide +kernel

private theorem box5498_2_gram19_run : box5498_2_gram18_left.bind (run row5498Orientation.signs 11 0x85323285538775b8b58253825362b285658286528632) = box5498_2_gram19_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x85323285538775b8b58253825362b285658286528632 box5498_2_gram19_run0_eq (box5498_2_gram19_run8_eq)

def box5498_2_gram19 : Tree 12 := .close 11 0x85323285538775b8b58253825362b285658286528632
private theorem box5498_2_gram19_checked : box5498_2_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram19_run (by decide +kernel)

private def box5498_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram18_right.bind (run row5498Orientation.signs 5 0x32855382536265828632))).map Grid.toRows)
private def box5498_2_gram20_run0 : Option (Grid 12) := box5498_2_gram20_run0Rows.map Grid.ofRows
private theorem box5498_2_gram20_run0_eq : (box5498_2_gram18_right.bind (run row5498Orientation.signs 5 0x32855382536265828632)) = box5498_2_gram20_run0 := by decide +kernel

private theorem box5498_2_gram20_run : box5498_2_gram18_right.bind (run row5498Orientation.signs 5 0x32855382536265828632) = box5498_2_gram20_run0 :=
  box5498_2_gram20_run0_eq

def box5498_2_gram20 : Tree 12 := .close 5 0x32855382536265828632
private theorem box5498_2_gram20_checked : box5498_2_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram20_run (by decide +kernel)

def box5498_2_gram18 : Tree 12 := .split 1 0x5387 2 8 (-181253358242384) box5498_2_gram19 box5498_2_gram20
private theorem box5498_2_gram18_checked : box5498_2_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram18_run box5498_2_gram18_left_eq box5498_2_gram18_right_eq box5498_2_gram19_checked box5498_2_gram20_checked

def box5498_2_gram14 : Tree 12 := .split 6 0x326161302130603232612130 3 8 (86682027774670) box5498_2_gram15 box5498_2_gram18
private theorem box5498_2_gram14_checked : box5498_2_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram14_run box5498_2_gram14_left_eq box5498_2_gram14_right_eq box5498_2_gram15_checked box5498_2_gram18_checked

private def box5498_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram13_right.bind (run row5498Orientation.signs 7 0x6032321021303210213032102130))).map Grid.toRows)
private def box5498_2_gram21_run0 : Option (Grid 12) := box5498_2_gram21_run0Rows.map Grid.ofRows
private theorem box5498_2_gram21_run0_eq : (box5498_2_gram13_right.bind (run row5498Orientation.signs 7 0x6032321021303210213032102130)) = box5498_2_gram21_run0 := by decide +kernel

private theorem box5498_2_gram21_run : box5498_2_gram13_right.bind (run row5498Orientation.signs 7 0x6032321021303210213032102130) = box5498_2_gram21_run0 :=
  box5498_2_gram21_run0_eq

private def box5498_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram21_run0 0 0 3 8 (86682027774670) false).map Grid.toRows)
private def box5498_2_gram21_left : Option (Grid 12) := box5498_2_gram21_leftRows.map Grid.ofRows
private theorem box5498_2_gram21_left_eq : splitChild? row5498Orientation.signs box5498_2_gram21_run0 0 0 3 8 (86682027774670) false = box5498_2_gram21_left := by decide +kernel

private def box5498_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram21_run0 0 0 3 8 (86682027774670) true).map Grid.toRows)
private def box5498_2_gram21_right : Option (Grid 12) := box5498_2_gram21_rightRows.map Grid.ofRows
private theorem box5498_2_gram21_right_eq : splitChild? row5498Orientation.signs box5498_2_gram21_run0 0 0 3 8 (86682027774670) true = box5498_2_gram21_right := by decide +kernel

private theorem box5498_2_gram22_run : box5498_2_gram21_left.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram21_left :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram21_left

private def box5498_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram21_left 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram22_left : Option (Grid 12) := box5498_2_gram22_leftRows.map Grid.ofRows
private theorem box5498_2_gram22_left_eq : splitChild? row5498Orientation.signs box5498_2_gram21_left 0 0 2 8 (-181253358242384) false = box5498_2_gram22_left := by decide +kernel

private def box5498_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram21_left 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram22_right : Option (Grid 12) := box5498_2_gram22_rightRows.map Grid.ofRows
private theorem box5498_2_gram22_right_eq : splitChild? row5498Orientation.signs box5498_2_gram21_left 0 0 2 8 (-181253358242384) true = box5498_2_gram22_right := by decide +kernel

private def box5498_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram22_left.bind (run row5498Orientation.signs 8 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382536286328132b285b582658281628652))).map Grid.toRows)
private def box5498_2_gram23_run0 : Option (Grid 12) := box5498_2_gram23_run0Rows.map Grid.ofRows
private theorem box5498_2_gram23_run0_eq : (box5498_2_gram22_left.bind (run row5498Orientation.signs 8 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382536286328132b285b582658281628652)) = box5498_2_gram23_run0 := by decide +kernel

private def box5498_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram23_run0.bind (run row5498Orientation.signs 8 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382))).map Grid.toRows)
private def box5498_2_gram23_run8 : Option (Grid 12) := box5498_2_gram23_run8Rows.map Grid.ofRows
private theorem box5498_2_gram23_run8_eq : (box5498_2_gram23_run0.bind (run row5498Orientation.signs 8 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382)) = box5498_2_gram23_run8 := by decide +kernel

private def box5498_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram23_run8.bind (run row5498Orientation.signs 8 0x53215130213053205120538732855183506375435062))).map Grid.toRows)
private def box5498_2_gram23_run16 : Option (Grid 12) := box5498_2_gram23_run16Rows.map Grid.ofRows
private theorem box5498_2_gram23_run16_eq : (box5498_2_gram23_run8.bind (run row5498Orientation.signs 8 0x53215130213053205120538732855183506375435062)) = box5498_2_gram23_run16 := by decide +kernel

private def box5498_2_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram23_run16.bind (run row5498Orientation.signs 3 0x532151302130))).map Grid.toRows)
private def box5498_2_gram23_run24 : Option (Grid 12) := box5498_2_gram23_run24Rows.map Grid.ofRows
private theorem box5498_2_gram23_run24_eq : (box5498_2_gram23_run16.bind (run row5498Orientation.signs 3 0x532151302130)) = box5498_2_gram23_run24 := by decide +kernel

private theorem box5498_2_gram23_run : box5498_2_gram22_left.bind (run row5498Orientation.signs 27 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382536286328132b285b582658281628652) = box5498_2_gram23_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382536286328132b285b582658281628652 box5498_2_gram23_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382 box5498_2_gram23_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x53215130213053205120538732855183506375435062 box5498_2_gram23_run16_eq (box5498_2_gram23_run24_eq)))

def box5498_2_gram23 : Tree 12 := .close 27 0x53215130213053205120538732855183506375435062653253877483438175b8b58265825382536286328132b285b582658281628652
private theorem box5498_2_gram23_checked : box5498_2_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram23_run (by decide +kernel)

private def box5498_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram22_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582))).map Grid.toRows)
private def box5498_2_gram24_run0 : Option (Grid 12) := box5498_2_gram24_run0Rows.map Grid.ofRows
private theorem box5498_2_gram24_run0_eq : (box5498_2_gram22_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582)) = box5498_2_gram24_run0 := by decide +kernel

private theorem box5498_2_gram24_run : box5498_2_gram22_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582) = box5498_2_gram24_run0 :=
  box5498_2_gram24_run0_eq

def box5498_2_gram24 : Tree 12 := .close 7 0x853253875382536275b8b5826582
private theorem box5498_2_gram24_checked : box5498_2_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram24_run (by decide +kernel)

def box5498_2_gram22 : Tree 12 := .split 0 0x0 2 8 (-181253358242384) box5498_2_gram23 box5498_2_gram24
private theorem box5498_2_gram22_checked : box5498_2_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram22_run box5498_2_gram22_left_eq box5498_2_gram22_right_eq box5498_2_gram23_checked box5498_2_gram24_checked

private theorem box5498_2_gram25_run : box5498_2_gram21_right.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram21_right :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram21_right

private def box5498_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram21_right 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram25_left : Option (Grid 12) := box5498_2_gram25_leftRows.map Grid.ofRows
private theorem box5498_2_gram25_left_eq : splitChild? row5498Orientation.signs box5498_2_gram21_right 0 0 2 8 (-181253358242384) false = box5498_2_gram25_left := by decide +kernel

private def box5498_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram21_right 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram25_right : Option (Grid 12) := box5498_2_gram25_rightRows.map Grid.ofRows
private theorem box5498_2_gram25_right_eq : splitChild? row5498Orientation.signs box5498_2_gram21_right 0 0 2 8 (-181253358242384) true = box5498_2_gram25_right := by decide +kernel

private def box5498_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram25_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b4535362432142b85387b47075b87483b582b0624381b2836582816286528632))).map Grid.toRows)
private def box5498_2_gram26_run0 : Option (Grid 12) := box5498_2_gram26_run0Rows.map Grid.ofRows
private theorem box5498_2_gram26_run0_eq : (box5498_2_gram25_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b4535362432142b85387b47075b87483b582b0624381b2836582816286528632)) = box5498_2_gram26_run0 := by decide +kernel

private def box5498_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram26_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b4535362432142b85387b47075b87483))).map Grid.toRows)
private def box5498_2_gram26_run8 : Option (Grid 12) := box5498_2_gram26_run8Rows.map Grid.ofRows
private theorem box5498_2_gram26_run8_eq : (box5498_2_gram26_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b4535362432142b85387b47075b87483)) = box5498_2_gram26_run8 := by decide +kernel

private def box5498_2_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram26_run8.bind (run row5498Orientation.signs 5 0x21b6b285b184b5747483))).map Grid.toRows)
private def box5498_2_gram26_run16 : Option (Grid 12) := box5498_2_gram26_run16Rows.map Grid.ofRows
private theorem box5498_2_gram26_run16_eq : (box5498_2_gram26_run8.bind (run row5498Orientation.signs 5 0x21b6b285b184b5747483)) = box5498_2_gram26_run16 := by decide +kernel

private theorem box5498_2_gram26_run : box5498_2_gram25_left.bind (run row5498Orientation.signs 21 0x21b6b285b184b5747483b4535362432142b85387b47075b87483b582b0624381b2836582816286528632) = box5498_2_gram26_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x21b6b285b184b5747483b4535362432142b85387b47075b87483b582b0624381b2836582816286528632 box5498_2_gram26_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x21b6b285b184b5747483b4535362432142b85387b47075b87483 box5498_2_gram26_run8_eq (box5498_2_gram26_run16_eq))

def box5498_2_gram26 : Tree 12 := .close 21 0x21b6b285b184b5747483b4535362432142b85387b47075b87483b582b0624381b2836582816286528632
private theorem box5498_2_gram26_checked : box5498_2_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram26_run (by decide +kernel)

private def box5498_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram25_right.bind (run row5498Orientation.signs 8 0x728575837283754343817231538774837183538253628132438175b8b582658281628632))).map Grid.toRows)
private def box5498_2_gram27_run0 : Option (Grid 12) := box5498_2_gram27_run0Rows.map Grid.ofRows
private theorem box5498_2_gram27_run0_eq : (box5498_2_gram25_right.bind (run row5498Orientation.signs 8 0x728575837283754343817231538774837183538253628132438175b8b582658281628632)) = box5498_2_gram27_run0 := by decide +kernel

private def box5498_2_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram27_run0.bind (run row5498Orientation.signs 8 0x7285758372837543438172315387748371835382))).map Grid.toRows)
private def box5498_2_gram27_run8 : Option (Grid 12) := box5498_2_gram27_run8Rows.map Grid.ofRows
private theorem box5498_2_gram27_run8_eq : (box5498_2_gram27_run0.bind (run row5498Orientation.signs 8 0x7285758372837543438172315387748371835382)) = box5498_2_gram27_run8 := by decide +kernel

private def box5498_2_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram27_run8.bind (run row5498Orientation.signs 2 0x72857583))).map Grid.toRows)
private def box5498_2_gram27_run16 : Option (Grid 12) := box5498_2_gram27_run16Rows.map Grid.ofRows
private theorem box5498_2_gram27_run16_eq : (box5498_2_gram27_run8.bind (run row5498Orientation.signs 2 0x72857583)) = box5498_2_gram27_run16 := by decide +kernel

private theorem box5498_2_gram27_run : box5498_2_gram25_right.bind (run row5498Orientation.signs 18 0x728575837283754343817231538774837183538253628132438175b8b582658281628632) = box5498_2_gram27_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x728575837283754343817231538774837183538253628132438175b8b582658281628632 box5498_2_gram27_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7285758372837543438172315387748371835382 box5498_2_gram27_run8_eq (box5498_2_gram27_run16_eq))

def box5498_2_gram27 : Tree 12 := .close 18 0x728575837283754343817231538774837183538253628132438175b8b582658281628632
private theorem box5498_2_gram27_checked : box5498_2_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram27_run (by decide +kernel)

def box5498_2_gram25 : Tree 12 := .split 0 0x0 2 8 (-181253358242384) box5498_2_gram26 box5498_2_gram27
private theorem box5498_2_gram25_checked : box5498_2_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram25_run box5498_2_gram25_left_eq box5498_2_gram25_right_eq box5498_2_gram26_checked box5498_2_gram27_checked

def box5498_2_gram21 : Tree 12 := .split 7 0x6032321021303210213032102130 3 8 (86682027774670) box5498_2_gram22 box5498_2_gram25
private theorem box5498_2_gram21_checked : box5498_2_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram21_run box5498_2_gram21_left_eq box5498_2_gram21_right_eq box5498_2_gram22_checked box5498_2_gram25_checked

def box5498_2_gram13 : Tree 12 := .split 0 0x0 2 3 (78145238858513) box5498_2_gram14 box5498_2_gram21
private theorem box5498_2_gram13_checked : box5498_2_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram13_run box5498_2_gram13_left_eq box5498_2_gram13_right_eq box5498_2_gram14_checked box5498_2_gram21_checked

def box5498_2_gram3 : Tree 12 := .split 3 0xb28565828652 3 8 (63039195157742) box5498_2_gram4 box5498_2_gram13
private theorem box5498_2_gram3_checked : box5498_2_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram3_run box5498_2_gram3_left_eq box5498_2_gram3_right_eq box5498_2_gram4_checked box5498_2_gram13_checked

private theorem box5498_2_gram28_run : box5498_2_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram2_right

private def box5498_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram2_right 0 0 3 8 (63039195157742) false).map Grid.toRows)
private def box5498_2_gram28_left : Option (Grid 12) := box5498_2_gram28_leftRows.map Grid.ofRows
private theorem box5498_2_gram28_left_eq : splitChild? row5498Orientation.signs box5498_2_gram2_right 0 0 3 8 (63039195157742) false = box5498_2_gram28_left := by decide +kernel

private def box5498_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram2_right 0 0 3 8 (63039195157742) true).map Grid.toRows)
private def box5498_2_gram28_right : Option (Grid 12) := box5498_2_gram28_rightRows.map Grid.ofRows
private theorem box5498_2_gram28_right_eq : splitChild? row5498Orientation.signs box5498_2_gram2_right 0 0 3 8 (63039195157742) true = box5498_2_gram28_right := by decide +kernel

private def box5498_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram28_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_2_gram29_run0 : Option (Grid 12) := box5498_2_gram29_run0Rows.map Grid.ofRows
private theorem box5498_2_gram29_run0_eq : (box5498_2_gram28_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_2_gram29_run0 := by decide +kernel

private theorem box5498_2_gram29_run : box5498_2_gram28_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_2_gram29_run0 :=
  box5498_2_gram29_run0_eq

private def box5498_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram29_run0 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram29_left : Option (Grid 12) := box5498_2_gram29_leftRows.map Grid.ofRows
private theorem box5498_2_gram29_left_eq : splitChild? row5498Orientation.signs box5498_2_gram29_run0 0 0 2 3 (78145238858513) false = box5498_2_gram29_left := by decide +kernel

private def box5498_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram29_run0 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram29_right : Option (Grid 12) := box5498_2_gram29_rightRows.map Grid.ofRows
private theorem box5498_2_gram29_right_eq : splitChild? row5498Orientation.signs box5498_2_gram29_run0 0 0 2 3 (78145238858513) true = box5498_2_gram29_right := by decide +kernel

private def box5498_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram29_left.bind (run row5498Orientation.signs 8 0x326172316130213053207183506281326032))).map Grid.toRows)
private def box5498_2_gram30_run0 : Option (Grid 12) := box5498_2_gram30_run0Rows.map Grid.ofRows
private theorem box5498_2_gram30_run0_eq : (box5498_2_gram29_left.bind (run row5498Orientation.signs 8 0x326172316130213053207183506281326032)) = box5498_2_gram30_run0 := by decide +kernel

private def box5498_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram30_run0.bind (run row5498Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5498_2_gram30_run8 : Option (Grid 12) := box5498_2_gram30_run8Rows.map Grid.ofRows
private theorem box5498_2_gram30_run8_eq : (box5498_2_gram30_run0.bind (run row5498Orientation.signs 1 0x3261)) = box5498_2_gram30_run8 := by decide +kernel

private theorem box5498_2_gram30_run : box5498_2_gram29_left.bind (run row5498Orientation.signs 9 0x326172316130213053207183506281326032) = box5498_2_gram30_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x326172316130213053207183506281326032 box5498_2_gram30_run0_eq (box5498_2_gram30_run8_eq)

private def box5498_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram30_run8 0 0 2 8 (-133967693008528) false).map Grid.toRows)
private def box5498_2_gram30_left : Option (Grid 12) := box5498_2_gram30_leftRows.map Grid.ofRows
private theorem box5498_2_gram30_left_eq : splitChild? row5498Orientation.signs box5498_2_gram30_run8 0 0 2 8 (-133967693008528) false = box5498_2_gram30_left := by decide +kernel

private def box5498_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram30_run8 0 0 2 8 (-133967693008528) true).map Grid.toRows)
private def box5498_2_gram30_right : Option (Grid 12) := box5498_2_gram30_rightRows.map Grid.ofRows
private theorem box5498_2_gram30_right_eq : splitChild? row5498Orientation.signs box5498_2_gram30_run8 0 0 2 8 (-133967693008528) true = box5498_2_gram30_right := by decide +kernel

private def box5498_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram30_left.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_2_gram31_run0 : Option (Grid 12) := box5498_2_gram31_run0Rows.map Grid.ofRows
private theorem box5498_2_gram31_run0_eq : (box5498_2_gram30_left.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_2_gram31_run0 := by decide +kernel

private theorem box5498_2_gram31_run : box5498_2_gram30_left.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_2_gram31_run0 :=
  box5498_2_gram31_run0_eq

def box5498_2_gram31 : Tree 12 := .close 3 0x728575835382
private theorem box5498_2_gram31_checked : box5498_2_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram31_run (by decide +kernel)

private def box5498_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram30_right.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_2_gram32_run0 : Option (Grid 12) := box5498_2_gram32_run0Rows.map Grid.ofRows
private theorem box5498_2_gram32_run0_eq : (box5498_2_gram30_right.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_2_gram32_run0 := by decide +kernel

private theorem box5498_2_gram32_run : box5498_2_gram30_right.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_2_gram32_run0 :=
  box5498_2_gram32_run0_eq

def box5498_2_gram32 : Tree 12 := .close 3 0x728575835382
private theorem box5498_2_gram32_checked : box5498_2_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram32_run (by decide +kernel)

def box5498_2_gram30 : Tree 12 := .split 9 0x326172316130213053207183506281326032 2 8 (-133967693008528) box5498_2_gram31 box5498_2_gram32
private theorem box5498_2_gram30_checked : box5498_2_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram30_run box5498_2_gram30_left_eq box5498_2_gram30_right_eq box5498_2_gram31_checked box5498_2_gram32_checked

private def box5498_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram29_right.bind (run row5498Orientation.signs 6 0x807383208032321080622130))).map Grid.toRows)
private def box5498_2_gram33_run0 : Option (Grid 12) := box5498_2_gram33_run0Rows.map Grid.ofRows
private theorem box5498_2_gram33_run0_eq : (box5498_2_gram29_right.bind (run row5498Orientation.signs 6 0x807383208032321080622130)) = box5498_2_gram33_run0 := by decide +kernel

private theorem box5498_2_gram33_run : box5498_2_gram29_right.bind (run row5498Orientation.signs 6 0x807383208032321080622130) = box5498_2_gram33_run0 :=
  box5498_2_gram33_run0_eq

def box5498_2_gram33 : Tree 12 := .close 6 0x807383208032321080622130
private theorem box5498_2_gram33_checked : box5498_2_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram33_run (by decide +kernel)

def box5498_2_gram29 : Tree 12 := .split 1 0x8073 2 3 (78145238858513) box5498_2_gram30 box5498_2_gram33
private theorem box5498_2_gram29_checked : box5498_2_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram29_run box5498_2_gram29_left_eq box5498_2_gram29_right_eq box5498_2_gram30_checked box5498_2_gram33_checked

private theorem box5498_2_gram34_run : box5498_2_gram28_right.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram28_right :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram28_right

private def box5498_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram28_right 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram34_left : Option (Grid 12) := box5498_2_gram34_leftRows.map Grid.ofRows
private theorem box5498_2_gram34_left_eq : splitChild? row5498Orientation.signs box5498_2_gram28_right 0 0 2 3 (78145238858513) false = box5498_2_gram34_left := by decide +kernel

private def box5498_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram28_right 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram34_right : Option (Grid 12) := box5498_2_gram34_rightRows.map Grid.ofRows
private theorem box5498_2_gram34_right_eq : splitChild? row5498Orientation.signs box5498_2_gram28_right 0 0 2 3 (78145238858513) true = box5498_2_gram34_right := by decide +kernel

private def box5498_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram34_left.bind (run row5498Orientation.signs 8 0x328772857231754074837183506281324031213065828632438132618132613260322130))).map Grid.toRows)
private def box5498_2_gram35_run0 : Option (Grid 12) := box5498_2_gram35_run0Rows.map Grid.ofRows
private theorem box5498_2_gram35_run0_eq : (box5498_2_gram34_left.bind (run row5498Orientation.signs 8 0x328772857231754074837183506281324031213065828632438132618132613260322130)) = box5498_2_gram35_run0 := by decide +kernel

private def box5498_2_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram35_run0.bind (run row5498Orientation.signs 8 0x3287728572317540748371835062813240312130))).map Grid.toRows)
private def box5498_2_gram35_run8 : Option (Grid 12) := box5498_2_gram35_run8Rows.map Grid.ofRows
private theorem box5498_2_gram35_run8_eq : (box5498_2_gram35_run0.bind (run row5498Orientation.signs 8 0x3287728572317540748371835062813240312130)) = box5498_2_gram35_run8 := by decide +kernel

private def box5498_2_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram35_run8.bind (run row5498Orientation.signs 2 0x32877285))).map Grid.toRows)
private def box5498_2_gram35_run16 : Option (Grid 12) := box5498_2_gram35_run16Rows.map Grid.ofRows
private theorem box5498_2_gram35_run16_eq : (box5498_2_gram35_run8.bind (run row5498Orientation.signs 2 0x32877285)) = box5498_2_gram35_run16 := by decide +kernel

private theorem box5498_2_gram35_run : box5498_2_gram34_left.bind (run row5498Orientation.signs 18 0x328772857231754074837183506281324031213065828632438132618132613260322130) = box5498_2_gram35_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x328772857231754074837183506281324031213065828632438132618132613260322130 box5498_2_gram35_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x3287728572317540748371835062813240312130 box5498_2_gram35_run8_eq (box5498_2_gram35_run16_eq))

def box5498_2_gram35 : Tree 12 := .close 18 0x328772857231754074837183506281324031213065828632438132618132613260322130
private theorem box5498_2_gram35_checked : box5498_2_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram35_run (by decide +kernel)

private def box5498_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram34_right.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b06380625062863281326032438121303210658281322130321081622130))).map Grid.toRows)
private def box5498_2_gram36_run0 : Option (Grid 12) := box5498_2_gram36_run0Rows.map Grid.ofRows
private theorem box5498_2_gram36_run0_eq : (box5498_2_gram34_right.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b06380625062863281326032438121303210658281322130321081622130)) = box5498_2_gram36_run0 := by decide +kernel

private def box5498_2_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram36_run0.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b063806250628632813260324381))).map Grid.toRows)
private def box5498_2_gram36_run8 : Option (Grid 12) := box5498_2_gram36_run8Rows.map Grid.ofRows
private theorem box5498_2_gram36_run8_eq : (box5498_2_gram36_run0.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b063806250628632813260324381)) = box5498_2_gram36_run8 := by decide +kernel

private def box5498_2_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram36_run8.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b47075404210748380324381723180314031))).map Grid.toRows)
private def box5498_2_gram36_run16 : Option (Grid 12) := box5498_2_gram36_run16Rows.map Grid.ofRows
private theorem box5498_2_gram36_run16_eq : (box5498_2_gram36_run8.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b47075404210748380324381723180314031)) = box5498_2_gram36_run16 := by decide +kernel

private def box5498_2_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram36_run16.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b470))).map Grid.toRows)
private def box5498_2_gram36_run24 : Option (Grid 12) := box5498_2_gram36_run24Rows.map Grid.ofRows
private theorem box5498_2_gram36_run24_eq : (box5498_2_gram36_run16.bind (run row5498Orientation.signs 8 0x54324321427042b85387b2857285b5747480b470)) = box5498_2_gram36_run24 := by decide +kernel

private def box5498_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram36_run24.bind (run row5498Orientation.signs 2 0x54324321))).map Grid.toRows)
private def box5498_2_gram36_run32 : Option (Grid 12) := box5498_2_gram36_run32Rows.map Grid.ofRows
private theorem box5498_2_gram36_run32_eq : (box5498_2_gram36_run24.bind (run row5498Orientation.signs 2 0x54324321)) = box5498_2_gram36_run32 := by decide +kernel

private theorem box5498_2_gram36_run : box5498_2_gram34_right.bind (run row5498Orientation.signs 34 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b06380625062863281326032438121303210658281322130321081622130) = box5498_2_gram36_run32 :=
  run_from_eq row5498Orientation.signs 8 26 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b06380625062863281326032438121303210658281322130321081622130 box5498_2_gram36_run0_eq (run_from_eq row5498Orientation.signs 8 18 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b063806250628632813260324381 box5498_2_gram36_run8_eq (run_from_eq row5498Orientation.signs 8 10 0x54324321427042b85387b2857285b5747480b47075404210748380324381723180314031 box5498_2_gram36_run16_eq (run_from_eq row5498Orientation.signs 8 2 0x54324321427042b85387b2857285b5747480b470 box5498_2_gram36_run24_eq (box5498_2_gram36_run32_eq))))

def box5498_2_gram36 : Tree 12 := .close 34 0x54324321427042b85387b2857285b5747480b470754042107483803243817231803140313210b06380625062863281326032438121303210658281322130321081622130
private theorem box5498_2_gram36_checked : box5498_2_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram36_run (by decide +kernel)

def box5498_2_gram34 : Tree 12 := .split 0 0x0 2 3 (78145238858513) box5498_2_gram35 box5498_2_gram36
private theorem box5498_2_gram34_checked : box5498_2_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram34_run box5498_2_gram34_left_eq box5498_2_gram34_right_eq box5498_2_gram35_checked box5498_2_gram36_checked

def box5498_2_gram28 : Tree 12 := .split 0 0x0 3 8 (63039195157742) box5498_2_gram29 box5498_2_gram34
private theorem box5498_2_gram28_checked : box5498_2_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram28_run box5498_2_gram28_left_eq box5498_2_gram28_right_eq box5498_2_gram29_checked box5498_2_gram34_checked

def box5498_2_gram2 : Tree 12 := .split 0 0x0 2 8 (-157610525625456) box5498_2_gram3 box5498_2_gram28
private theorem box5498_2_gram2_checked : box5498_2_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram2_run box5498_2_gram2_left_eq box5498_2_gram2_right_eq box5498_2_gram3_checked box5498_2_gram28_checked

private def box5498_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram1_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_2_gram37_run0 : Option (Grid 12) := box5498_2_gram37_run0Rows.map Grid.ofRows
private theorem box5498_2_gram37_run0_eq : (box5498_2_gram1_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_2_gram37_run0 := by decide +kernel

private theorem box5498_2_gram37_run : box5498_2_gram1_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_2_gram37_run0 :=
  box5498_2_gram37_run0_eq

private def box5498_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram37_run0 0 0 2 8 (-157610525625456) false).map Grid.toRows)
private def box5498_2_gram37_left : Option (Grid 12) := box5498_2_gram37_leftRows.map Grid.ofRows
private theorem box5498_2_gram37_left_eq : splitChild? row5498Orientation.signs box5498_2_gram37_run0 0 0 2 8 (-157610525625456) false = box5498_2_gram37_left := by decide +kernel

private def box5498_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram37_run0 0 0 2 8 (-157610525625456) true).map Grid.toRows)
private def box5498_2_gram37_right : Option (Grid 12) := box5498_2_gram37_rightRows.map Grid.ofRows
private theorem box5498_2_gram37_right_eq : splitChild? row5498Orientation.signs box5498_2_gram37_run0 0 0 2 8 (-157610525625456) true = box5498_2_gram37_right := by decide +kernel

private def box5498_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram37_left.bind (run row5498Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box5498_2_gram38_run0 : Option (Grid 12) := box5498_2_gram38_run0Rows.map Grid.ofRows
private theorem box5498_2_gram38_run0_eq : (box5498_2_gram37_left.bind (run row5498Orientation.signs 2 0x42858652)) = box5498_2_gram38_run0 := by decide +kernel

private theorem box5498_2_gram38_run : box5498_2_gram37_left.bind (run row5498Orientation.signs 2 0x42858652) = box5498_2_gram38_run0 :=
  box5498_2_gram38_run0_eq

private def box5498_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram38_run0 0 0 3 8 (157610525625455) false).map Grid.toRows)
private def box5498_2_gram38_left : Option (Grid 12) := box5498_2_gram38_leftRows.map Grid.ofRows
private theorem box5498_2_gram38_left_eq : splitChild? row5498Orientation.signs box5498_2_gram38_run0 0 0 3 8 (157610525625455) false = box5498_2_gram38_left := by decide +kernel

private def box5498_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram38_run0 0 0 3 8 (157610525625455) true).map Grid.toRows)
private def box5498_2_gram38_right : Option (Grid 12) := box5498_2_gram38_rightRows.map Grid.ofRows
private theorem box5498_2_gram38_right_eq : splitChild? row5498Orientation.signs box5498_2_gram38_run0 0 0 3 8 (157610525625455) true = box5498_2_gram38_right := by decide +kernel

private theorem box5498_2_gram39_run : box5498_2_gram38_left.bind (run row5498Orientation.signs 0 0x0) = box5498_2_gram38_left :=
  run_from_zero row5498Orientation.signs 0 box5498_2_gram38_left

private def box5498_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram38_left 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram39_left : Option (Grid 12) := box5498_2_gram39_leftRows.map Grid.ofRows
private theorem box5498_2_gram39_left_eq : splitChild? row5498Orientation.signs box5498_2_gram38_left 0 0 2 3 (78145238858513) false = box5498_2_gram39_left := by decide +kernel

private def box5498_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram38_left 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram39_right : Option (Grid 12) := box5498_2_gram39_rightRows.map Grid.ofRows
private theorem box5498_2_gram39_right_eq : splitChild? row5498Orientation.signs box5498_2_gram38_left 0 0 2 3 (78145238858513) true = box5498_2_gram39_right := by decide +kernel

private def box5498_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram39_left.bind (run row5498Orientation.signs 7 0x2130326161302130603232612130))).map Grid.toRows)
private def box5498_2_gram40_run0 : Option (Grid 12) := box5498_2_gram40_run0Rows.map Grid.ofRows
private theorem box5498_2_gram40_run0_eq : (box5498_2_gram39_left.bind (run row5498Orientation.signs 7 0x2130326161302130603232612130)) = box5498_2_gram40_run0 := by decide +kernel

private theorem box5498_2_gram40_run : box5498_2_gram39_left.bind (run row5498Orientation.signs 7 0x2130326161302130603232612130) = box5498_2_gram40_run0 :=
  box5498_2_gram40_run0_eq

private def box5498_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram40_run0 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram40_left : Option (Grid 12) := box5498_2_gram40_leftRows.map Grid.ofRows
private theorem box5498_2_gram40_left_eq : splitChild? row5498Orientation.signs box5498_2_gram40_run0 0 0 2 8 (-181253358242384) false = box5498_2_gram40_left := by decide +kernel

private def box5498_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram40_run0 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram40_right : Option (Grid 12) := box5498_2_gram40_rightRows.map Grid.ofRows
private theorem box5498_2_gram40_right_eq : splitChild? row5498Orientation.signs box5498_2_gram40_run0 0 0 2 8 (-181253358242384) true = box5498_2_gram40_right := by decide +kernel

private def box5498_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram40_left.bind (run row5498Orientation.signs 8 0x605265305063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_2_gram41_run0 : Option (Grid 12) := box5498_2_gram41_run0Rows.map Grid.ofRows
private theorem box5498_2_gram41_run0_eq : (box5498_2_gram40_left.bind (run row5498Orientation.signs 8 0x605265305063538775b0b5825362b0625062b283658286528632)) = box5498_2_gram41_run0 := by decide +kernel

private def box5498_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram41_run0.bind (run row5498Orientation.signs 5 0x605265305063538775b0))).map Grid.toRows)
private def box5498_2_gram41_run8 : Option (Grid 12) := box5498_2_gram41_run8Rows.map Grid.ofRows
private theorem box5498_2_gram41_run8_eq : (box5498_2_gram41_run0.bind (run row5498Orientation.signs 5 0x605265305063538775b0)) = box5498_2_gram41_run8 := by decide +kernel

private theorem box5498_2_gram41_run : box5498_2_gram40_left.bind (run row5498Orientation.signs 13 0x605265305063538775b0b5825362b0625062b283658286528632) = box5498_2_gram41_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x605265305063538775b0b5825362b0625062b283658286528632 box5498_2_gram41_run0_eq (box5498_2_gram41_run8_eq)

def box5498_2_gram41 : Tree 12 := .close 13 0x605265305063538775b0b5825362b0625062b283658286528632
private theorem box5498_2_gram41_checked : box5498_2_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram41_run (by decide +kernel)

private def box5498_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram40_right.bind (run row5498Orientation.signs 5 0x53625062658281628632))).map Grid.toRows)
private def box5498_2_gram42_run0 : Option (Grid 12) := box5498_2_gram42_run0Rows.map Grid.ofRows
private theorem box5498_2_gram42_run0_eq : (box5498_2_gram40_right.bind (run row5498Orientation.signs 5 0x53625062658281628632)) = box5498_2_gram42_run0 := by decide +kernel

private theorem box5498_2_gram42_run : box5498_2_gram40_right.bind (run row5498Orientation.signs 5 0x53625062658281628632) = box5498_2_gram42_run0 :=
  box5498_2_gram42_run0_eq

private def box5498_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram42_run0 0 0 3 8 (133967693008527) false).map Grid.toRows)
private def box5498_2_gram42_left : Option (Grid 12) := box5498_2_gram42_leftRows.map Grid.ofRows
private theorem box5498_2_gram42_left_eq : splitChild? row5498Orientation.signs box5498_2_gram42_run0 0 0 3 8 (133967693008527) false = box5498_2_gram42_left := by decide +kernel

private def box5498_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram42_run0 0 0 3 8 (133967693008527) true).map Grid.toRows)
private def box5498_2_gram42_right : Option (Grid 12) := box5498_2_gram42_rightRows.map Grid.ofRows
private theorem box5498_2_gram42_right_eq : splitChild? row5498Orientation.signs box5498_2_gram42_run0 0 0 3 8 (133967693008527) true = box5498_2_gram42_right := by decide +kernel

private def box5498_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram42_left.bind (run row5498Orientation.signs 8 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b2857584b574748342834381723171838132))).map Grid.toRows)
private def box5498_2_gram43_run0 : Option (Grid 12) := box5498_2_gram43_run0Rows.map Grid.ofRows
private theorem box5498_2_gram43_run0_eq : (box5498_2_gram42_left.bind (run row5498Orientation.signs 8 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b2857584b574748342834381723171838132)) = box5498_2_gram43_run0 := by decide +kernel

private def box5498_2_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram43_run0.bind (run row5498Orientation.signs 8 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b285))).map Grid.toRows)
private def box5498_2_gram43_run8 : Option (Grid 12) := box5498_2_gram43_run8Rows.map Grid.ofRows
private theorem box5498_2_gram43_run8_eq : (box5498_2_gram43_run0.bind (run row5498Orientation.signs 8 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b285)) = box5498_2_gram43_run8 := by decide +kernel

private def box5498_2_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram43_run8.bind (run row5498Orientation.signs 8 0x53215130213053205120538732877285507474837543))).map Grid.toRows)
private def box5498_2_gram43_run16 : Option (Grid 12) := box5498_2_gram43_run16Rows.map Grid.ofRows
private theorem box5498_2_gram43_run16_eq : (box5498_2_gram43_run8.bind (run row5498Orientation.signs 8 0x53215130213053205120538732877285507474837543)) = box5498_2_gram43_run16 := by decide +kernel

private def box5498_2_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram43_run16.bind (run row5498Orientation.signs 3 0x532151302130))).map Grid.toRows)
private def box5498_2_gram43_run24 : Option (Grid 12) := box5498_2_gram43_run24Rows.map Grid.ofRows
private theorem box5498_2_gram43_run24_eq : (box5498_2_gram43_run16.bind (run row5498Orientation.signs 3 0x532151302130)) = box5498_2_gram43_run24 := by decide +kernel

private theorem box5498_2_gram43_run : box5498_2_gram42_left.bind (run row5498Orientation.signs 27 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b2857584b574748342834381723171838132) = box5498_2_gram43_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b2857584b574748342834381723171838132 box5498_2_gram43_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b285 box5498_2_gram43_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x53215130213053205120538732877285507474837543 box5498_2_gram43_run16_eq (box5498_2_gram43_run24_eq)))

def box5498_2_gram43 : Tree 12 := .close 27 0x53215130213053205120538732877285507474837543514240714031432142b8b4875387b2857584b574748342834381723171838132
private theorem box5498_2_gram43_checked : box5498_2_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram43_run (by decide +kernel)

private def box5498_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram42_right.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b0624381723140314387b283718381628632))).map Grid.toRows)
private def box5498_2_gram44_run0 : Option (Grid 12) := box5498_2_gram44_run0Rows.map Grid.ofRows
private theorem box5498_2_gram44_run0_eq : (box5498_2_gram42_right.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b0624381723140314387b283718381628632)) = box5498_2_gram44_run0 := by decide +kernel

private def box5498_2_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram44_run0.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b062))).map Grid.toRows)
private def box5498_2_gram44_run8 : Option (Grid 12) := box5498_2_gram44_run8Rows.map Grid.ofRows
private theorem box5498_2_gram44_run8_eq : (box5498_2_gram44_run0.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b062)) = box5498_2_gram44_run8 := by decide +kernel

private def box5498_2_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram44_run8.bind (run row5498Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box5498_2_gram44_run16 : Option (Grid 12) := box5498_2_gram44_run16Rows.map Grid.ofRows
private theorem box5498_2_gram44_run16_eq : (box5498_2_gram44_run8.bind (run row5498Orientation.signs 1 0x21b7)) = box5498_2_gram44_run16 := by decide +kernel

private theorem box5498_2_gram44_run : box5498_2_gram42_right.bind (run row5498Orientation.signs 17 0x21b721b67285b184b47075407483b162b0624381723140314387b283718381628632) = box5498_2_gram44_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x21b721b67285b184b47075407483b162b0624381723140314387b283718381628632 box5498_2_gram44_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x21b721b67285b184b47075407483b162b062 box5498_2_gram44_run8_eq (box5498_2_gram44_run16_eq))

def box5498_2_gram44 : Tree 12 := .close 17 0x21b721b67285b184b47075407483b162b0624381723140314387b283718381628632
private theorem box5498_2_gram44_checked : box5498_2_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram44_run (by decide +kernel)

def box5498_2_gram42 : Tree 12 := .split 5 0x53625062658281628632 3 8 (133967693008527) box5498_2_gram43 box5498_2_gram44
private theorem box5498_2_gram42_checked : box5498_2_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram42_run box5498_2_gram42_left_eq box5498_2_gram42_right_eq box5498_2_gram43_checked box5498_2_gram44_checked

def box5498_2_gram40 : Tree 12 := .split 7 0x2130326161302130603232612130 2 8 (-181253358242384) box5498_2_gram41 box5498_2_gram42
private theorem box5498_2_gram40_checked : box5498_2_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram40_run box5498_2_gram40_left_eq box5498_2_gram40_right_eq box5498_2_gram41_checked box5498_2_gram42_checked

private def box5498_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram39_right.bind (run row5498Orientation.signs 8 0x21303210b162b06260322130321021303210b2832130))).map Grid.toRows)
private def box5498_2_gram45_run0 : Option (Grid 12) := box5498_2_gram45_run0Rows.map Grid.ofRows
private theorem box5498_2_gram45_run0_eq : (box5498_2_gram39_right.bind (run row5498Orientation.signs 8 0x21303210b162b06260322130321021303210b2832130)) = box5498_2_gram45_run0 := by decide +kernel

private def box5498_2_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram45_run0.bind (run row5498Orientation.signs 3 0x21303210b162))).map Grid.toRows)
private def box5498_2_gram45_run8 : Option (Grid 12) := box5498_2_gram45_run8Rows.map Grid.ofRows
private theorem box5498_2_gram45_run8_eq : (box5498_2_gram45_run0.bind (run row5498Orientation.signs 3 0x21303210b162)) = box5498_2_gram45_run8 := by decide +kernel

private theorem box5498_2_gram45_run : box5498_2_gram39_right.bind (run row5498Orientation.signs 11 0x21303210b162b06260322130321021303210b2832130) = box5498_2_gram45_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x21303210b162b06260322130321021303210b2832130 box5498_2_gram45_run0_eq (box5498_2_gram45_run8_eq)

private def box5498_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram45_run8 0 0 2 8 (-181253358242384) false).map Grid.toRows)
private def box5498_2_gram45_left : Option (Grid 12) := box5498_2_gram45_leftRows.map Grid.ofRows
private theorem box5498_2_gram45_left_eq : splitChild? row5498Orientation.signs box5498_2_gram45_run8 0 0 2 8 (-181253358242384) false = box5498_2_gram45_left := by decide +kernel

private def box5498_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram45_run8 0 0 2 8 (-181253358242384) true).map Grid.toRows)
private def box5498_2_gram45_right : Option (Grid 12) := box5498_2_gram45_rightRows.map Grid.ofRows
private theorem box5498_2_gram45_right_eq : splitChild? row5498Orientation.signs box5498_2_gram45_run8 0 0 2 8 (-181253358242384) true = box5498_2_gram45_right := by decide +kernel

private def box5498_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram45_left.bind (run row5498Orientation.signs 8 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b06250624381b28365828162806286528632))).map Grid.toRows)
private def box5498_2_gram46_run0 : Option (Grid 12) := box5498_2_gram46_run0Rows.map Grid.ofRows
private theorem box5498_2_gram46_run0_eq : (box5498_2_gram45_left.bind (run row5498Orientation.signs 8 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b06250624381b28365828162806286528632)) = box5498_2_gram46_run0 := by decide +kernel

private def box5498_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram46_run0.bind (run row5498Orientation.signs 8 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b062))).map Grid.toRows)
private def box5498_2_gram46_run8 : Option (Grid 12) := box5498_2_gram46_run8Rows.map Grid.ofRows
private theorem box5498_2_gram46_run8_eq : (box5498_2_gram46_run0.bind (run row5498Orientation.signs 8 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b062)) = box5498_2_gram46_run8 := by decide +kernel

private def box5498_2_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram46_run8.bind (run row5498Orientation.signs 8 0xb184b4534351532051205387508751424251))).map Grid.toRows)
private def box5498_2_gram46_run16 : Option (Grid 12) := box5498_2_gram46_run16Rows.map Grid.ofRows
private theorem box5498_2_gram46_run16_eq : (box5498_2_gram46_run8.bind (run row5498Orientation.signs 8 0xb184b4534351532051205387508751424251)) = box5498_2_gram46_run16 := by decide +kernel

private def box5498_2_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram46_run16.bind (run row5498Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5498_2_gram46_run24 : Option (Grid 12) := box5498_2_gram46_run24Rows.map Grid.ofRows
private theorem box5498_2_gram46_run24_eq : (box5498_2_gram46_run16.bind (run row5498Orientation.signs 1 0xb184)) = box5498_2_gram46_run24 := by decide +kernel

private theorem box5498_2_gram46_run : box5498_2_gram45_left.bind (run row5498Orientation.signs 25 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b06250624381b28365828162806286528632) = box5498_2_gram46_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b06250624381b28365828162806286528632 box5498_2_gram46_run0_eq (run_from_eq row5498Orientation.signs 8 9 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b062 box5498_2_gram46_run8_eq (run_from_eq row5498Orientation.signs 8 1 0xb184b4534351532051205387508751424251 box5498_2_gram46_run16_eq (box5498_2_gram46_run24_eq)))

def box5498_2_gram46 : Tree 12 := .close 25 0xb184b453435153205120538750875142425175b0512042b850b7b485b582b162b06250624381b28365828162806286528632
private theorem box5498_2_gram46_checked : box5498_2_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram46_run (by decide +kernel)

private def box5498_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram45_right.bind (run row5498Orientation.signs 8 0xb184b162b241b470423042b8b285b57474834031432142b8b184b470403174834381b58281628632))).map Grid.toRows)
private def box5498_2_gram47_run0 : Option (Grid 12) := box5498_2_gram47_run0Rows.map Grid.ofRows
private theorem box5498_2_gram47_run0_eq : (box5498_2_gram45_right.bind (run row5498Orientation.signs 8 0xb184b162b241b470423042b8b285b57474834031432142b8b184b470403174834381b58281628632)) = box5498_2_gram47_run0 := by decide +kernel

private def box5498_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram47_run0.bind (run row5498Orientation.signs 8 0xb184b162b241b470423042b8b285b57474834031432142b8))).map Grid.toRows)
private def box5498_2_gram47_run8 : Option (Grid 12) := box5498_2_gram47_run8Rows.map Grid.ofRows
private theorem box5498_2_gram47_run8_eq : (box5498_2_gram47_run0.bind (run row5498Orientation.signs 8 0xb184b162b241b470423042b8b285b57474834031432142b8)) = box5498_2_gram47_run8 := by decide +kernel

private def box5498_2_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram47_run8.bind (run row5498Orientation.signs 4 0xb184b162b241b470))).map Grid.toRows)
private def box5498_2_gram47_run16 : Option (Grid 12) := box5498_2_gram47_run16Rows.map Grid.ofRows
private theorem box5498_2_gram47_run16_eq : (box5498_2_gram47_run8.bind (run row5498Orientation.signs 4 0xb184b162b241b470)) = box5498_2_gram47_run16 := by decide +kernel

private theorem box5498_2_gram47_run : box5498_2_gram45_right.bind (run row5498Orientation.signs 20 0xb184b162b241b470423042b8b285b57474834031432142b8b184b470403174834381b58281628632) = box5498_2_gram47_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0xb184b162b241b470423042b8b285b57474834031432142b8b184b470403174834381b58281628632 box5498_2_gram47_run0_eq (run_from_eq row5498Orientation.signs 8 4 0xb184b162b241b470423042b8b285b57474834031432142b8 box5498_2_gram47_run8_eq (box5498_2_gram47_run16_eq))

def box5498_2_gram47 : Tree 12 := .close 20 0xb184b162b241b470423042b8b285b57474834031432142b8b184b470403174834381b58281628632
private theorem box5498_2_gram47_checked : box5498_2_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram47_run (by decide +kernel)

def box5498_2_gram45 : Tree 12 := .split 11 0x21303210b162b06260322130321021303210b2832130 2 8 (-181253358242384) box5498_2_gram46 box5498_2_gram47
private theorem box5498_2_gram45_checked : box5498_2_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram45_run box5498_2_gram45_left_eq box5498_2_gram45_right_eq box5498_2_gram46_checked box5498_2_gram47_checked

def box5498_2_gram39 : Tree 12 := .split 0 0x0 2 3 (78145238858513) box5498_2_gram40 box5498_2_gram45
private theorem box5498_2_gram39_checked : box5498_2_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram39_run box5498_2_gram39_left_eq box5498_2_gram39_right_eq box5498_2_gram40_checked box5498_2_gram45_checked

private def box5498_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram38_right.bind (run row5498Orientation.signs 8 0x718474b0b06240314387b28371838163))).map Grid.toRows)
private def box5498_2_gram48_run0 : Option (Grid 12) := box5498_2_gram48_run0Rows.map Grid.ofRows
private theorem box5498_2_gram48_run0_eq : (box5498_2_gram38_right.bind (run row5498Orientation.signs 8 0x718474b0b06240314387b28371838163)) = box5498_2_gram48_run0 := by decide +kernel

private theorem box5498_2_gram48_run : box5498_2_gram38_right.bind (run row5498Orientation.signs 8 0x718474b0b06240314387b28371838163) = box5498_2_gram48_run0 :=
  box5498_2_gram48_run0_eq

def box5498_2_gram48 : Tree 12 := .close 8 0x718474b0b06240314387b28371838163
private theorem box5498_2_gram48_checked : box5498_2_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram48_run (by decide +kernel)

def box5498_2_gram38 : Tree 12 := .split 2 0x42858652 3 8 (157610525625455) box5498_2_gram39 box5498_2_gram48
private theorem box5498_2_gram38_checked : box5498_2_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram38_run box5498_2_gram38_left_eq box5498_2_gram38_right_eq box5498_2_gram39_checked box5498_2_gram48_checked

private def box5498_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram37_right.bind (run row5498Orientation.signs 2 0x42858162))).map Grid.toRows)
private def box5498_2_gram49_run0 : Option (Grid 12) := box5498_2_gram49_run0Rows.map Grid.ofRows
private theorem box5498_2_gram49_run0_eq : (box5498_2_gram37_right.bind (run row5498Orientation.signs 2 0x42858162)) = box5498_2_gram49_run0 := by decide +kernel

private theorem box5498_2_gram49_run : box5498_2_gram37_right.bind (run row5498Orientation.signs 2 0x42858162) = box5498_2_gram49_run0 :=
  box5498_2_gram49_run0_eq

private def box5498_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram49_run0 0 0 3 8 (157610525625455) false).map Grid.toRows)
private def box5498_2_gram49_left : Option (Grid 12) := box5498_2_gram49_leftRows.map Grid.ofRows
private theorem box5498_2_gram49_left_eq : splitChild? row5498Orientation.signs box5498_2_gram49_run0 0 0 3 8 (157610525625455) false = box5498_2_gram49_left := by decide +kernel

private def box5498_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram49_run0 0 0 3 8 (157610525625455) true).map Grid.toRows)
private def box5498_2_gram49_right : Option (Grid 12) := box5498_2_gram49_rightRows.map Grid.ofRows
private theorem box5498_2_gram49_right_eq : splitChild? row5498Orientation.signs box5498_2_gram49_run0 0 0 3 8 (157610525625455) true = box5498_2_gram49_right := by decide +kernel

private def box5498_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram49_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_2_gram50_run0 : Option (Grid 12) := box5498_2_gram50_run0Rows.map Grid.ofRows
private theorem box5498_2_gram50_run0_eq : (box5498_2_gram49_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_2_gram50_run0 := by decide +kernel

private theorem box5498_2_gram50_run : box5498_2_gram49_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_2_gram50_run0 :=
  box5498_2_gram50_run0_eq

private def box5498_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram50_run0 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram50_left : Option (Grid 12) := box5498_2_gram50_leftRows.map Grid.ofRows
private theorem box5498_2_gram50_left_eq : splitChild? row5498Orientation.signs box5498_2_gram50_run0 0 0 2 3 (78145238858513) false = box5498_2_gram50_left := by decide +kernel

private def box5498_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram50_run0 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram50_right : Option (Grid 12) := box5498_2_gram50_rightRows.map Grid.ofRows
private theorem box5498_2_gram50_right_eq : splitChild? row5498Orientation.signs box5498_2_gram50_run0 0 0 2 3 (78145238858513) true = box5498_2_gram50_right := by decide +kernel

private def box5498_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram50_left.bind (run row5498Orientation.signs 8 0xb173b372b1727132b27172312130328772857231754021307483506260324381326140316130213065828632813260324381326161302130b19491848132603232612130))).map Grid.toRows)
private def box5498_2_gram51_run0 : Option (Grid 12) := box5498_2_gram51_run0Rows.map Grid.ofRows
private theorem box5498_2_gram51_run0_eq : (box5498_2_gram50_left.bind (run row5498Orientation.signs 8 0xb173b372b1727132b27172312130328772857231754021307483506260324381326140316130213065828632813260324381326161302130b19491848132603232612130)) = box5498_2_gram51_run0 := by decide +kernel

private def box5498_2_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram51_run0.bind (run row5498Orientation.signs 8 0xb173b372b1727132b271723121303287728572317540213074835062603243813261403161302130658286328132603243813261))).map Grid.toRows)
private def box5498_2_gram51_run8 : Option (Grid 12) := box5498_2_gram51_run8Rows.map Grid.ofRows
private theorem box5498_2_gram51_run8_eq : (box5498_2_gram51_run0.bind (run row5498Orientation.signs 8 0xb173b372b1727132b271723121303287728572317540213074835062603243813261403161302130658286328132603243813261)) = box5498_2_gram51_run8 := by decide +kernel

private def box5498_2_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram51_run8.bind (run row5498Orientation.signs 8 0xb173b372b1727132b2717231213032877285723175402130748350626032438132614031))).map Grid.toRows)
private def box5498_2_gram51_run16 : Option (Grid 12) := box5498_2_gram51_run16Rows.map Grid.ofRows
private theorem box5498_2_gram51_run16_eq : (box5498_2_gram51_run8.bind (run row5498Orientation.signs 8 0xb173b372b1727132b2717231213032877285723175402130748350626032438132614031)) = box5498_2_gram51_run16 := by decide +kernel

private def box5498_2_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram51_run16.bind (run row5498Orientation.signs 8 0xb173b372b1727132b27172312130328772857231))).map Grid.toRows)
private def box5498_2_gram51_run24 : Option (Grid 12) := box5498_2_gram51_run24Rows.map Grid.ofRows
private theorem box5498_2_gram51_run24_eq : (box5498_2_gram51_run16.bind (run row5498Orientation.signs 8 0xb173b372b1727132b27172312130328772857231)) = box5498_2_gram51_run24 := by decide +kernel

private def box5498_2_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram51_run24.bind (run row5498Orientation.signs 2 0xb173b372))).map Grid.toRows)
private def box5498_2_gram51_run32 : Option (Grid 12) := box5498_2_gram51_run32Rows.map Grid.ofRows
private theorem box5498_2_gram51_run32_eq : (box5498_2_gram51_run24.bind (run row5498Orientation.signs 2 0xb173b372)) = box5498_2_gram51_run32 := by decide +kernel

private theorem box5498_2_gram51_run : box5498_2_gram50_left.bind (run row5498Orientation.signs 34 0xb173b372b1727132b27172312130328772857231754021307483506260324381326140316130213065828632813260324381326161302130b19491848132603232612130) = box5498_2_gram51_run32 :=
  run_from_eq row5498Orientation.signs 8 26 0xb173b372b1727132b27172312130328772857231754021307483506260324381326140316130213065828632813260324381326161302130b19491848132603232612130 box5498_2_gram51_run0_eq (run_from_eq row5498Orientation.signs 8 18 0xb173b372b1727132b271723121303287728572317540213074835062603243813261403161302130658286328132603243813261 box5498_2_gram51_run8_eq (run_from_eq row5498Orientation.signs 8 10 0xb173b372b1727132b2717231213032877285723175402130748350626032438132614031 box5498_2_gram51_run16_eq (run_from_eq row5498Orientation.signs 8 2 0xb173b372b1727132b27172312130328772857231 box5498_2_gram51_run24_eq (box5498_2_gram51_run32_eq))))

def box5498_2_gram51 : Tree 12 := .close 34 0xb173b372b1727132b27172312130328772857231754021307483506260324381326140316130213065828632813260324381326161302130b19491848132603232612130
private theorem box5498_2_gram51_checked : box5498_2_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram51_run (by decide +kernel)

private def box5498_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram50_right.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062613260327261803140317540213032107483438140316582816280625062863260324381213032106582816286322130))).map Grid.toRows)
private def box5498_2_gram52_run0 : Option (Grid 12) := box5498_2_gram52_run0Rows.map Grid.ofRows
private theorem box5498_2_gram52_run0_eq : (box5498_2_gram50_right.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062613260327261803140317540213032107483438140316582816280625062863260324381213032106582816286322130)) = box5498_2_gram52_run0 := by decide +kernel

private def box5498_2_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram52_run0.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b0637063806286327132762174807540213042103210728550626132603272618031403175402130321074834381403165828162806250628632))).map Grid.toRows)
private def box5498_2_gram52_run8 : Option (Grid 12) := box5498_2_gram52_run8Rows.map Grid.ofRows
private theorem box5498_2_gram52_run8_eq : (box5498_2_gram52_run0.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b0637063806286327132762174807540213042103210728550626132603272618031403175402130321074834381403165828162806250628632)) = box5498_2_gram52_run8 := by decide +kernel

private def box5498_2_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram52_run8.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b06370638062863271327621748075402130421032107285506261326032726180314031754021303210))).map Grid.toRows)
private def box5498_2_gram52_run16 : Option (Grid 12) := box5498_2_gram52_run16Rows.map Grid.ofRows
private theorem box5498_2_gram52_run16_eq : (box5498_2_gram52_run8.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b06370638062863271327621748075402130421032107285506261326032726180314031754021303210)) = box5498_2_gram52_run16 := by decide +kernel

private def box5498_2_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram52_run16.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062))).map Grid.toRows)
private def box5498_2_gram52_run24 : Option (Grid 12) := box5498_2_gram52_run24Rows.map Grid.ofRows
private theorem box5498_2_gram52_run24_eq : (box5498_2_gram52_run16.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062)) = box5498_2_gram52_run24 := by decide +kernel

private def box5498_2_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram52_run24.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b0637063806286327132))).map Grid.toRows)
private def box5498_2_gram52_run32 : Option (Grid 12) := box5498_2_gram52_run32Rows.map Grid.ofRows
private theorem box5498_2_gram52_run32_eq : (box5498_2_gram52_run24.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b0637063806286327132)) = box5498_2_gram52_run32 := by decide +kernel

private def box5498_2_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram52_run32.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b470))).map Grid.toRows)
private def box5498_2_gram52_run40 : Option (Grid 12) := box5498_2_gram52_run40Rows.map Grid.ofRows
private theorem box5498_2_gram52_run40_eq : (box5498_2_gram52_run32.bind (run row5498Orientation.signs 8 0xb074706374b27482b472b072b062b27142714071726176217480b470)) = box5498_2_gram52_run40 := by decide +kernel

private def box5498_2_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram52_run40.bind (run row5498Orientation.signs 6 0xb074706374b27482b472b072))).map Grid.toRows)
private def box5498_2_gram52_run48 : Option (Grid 12) := box5498_2_gram52_run48Rows.map Grid.ofRows
private theorem box5498_2_gram52_run48_eq : (box5498_2_gram52_run40.bind (run row5498Orientation.signs 6 0xb074706374b27482b472b072)) = box5498_2_gram52_run48 := by decide +kernel

private theorem box5498_2_gram52_run : box5498_2_gram50_right.bind (run row5498Orientation.signs 54 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062613260327261803140317540213032107483438140316582816280625062863260324381213032106582816286322130) = box5498_2_gram52_run48 :=
  run_from_eq row5498Orientation.signs 8 46 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062613260327261803140317540213032107483438140316582816280625062863260324381213032106582816286322130 box5498_2_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 38 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b0637063806286327132762174807540213042103210728550626132603272618031403175402130321074834381403165828162806250628632 box5498_2_gram52_run8_eq (run_from_eq row5498Orientation.signs 8 30 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b06370638062863271327621748075402130421032107285506261326032726180314031754021303210 box5498_2_gram52_run16_eq (run_from_eq row5498Orientation.signs 8 22 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062 box5498_2_gram52_run24_eq (run_from_eq row5498Orientation.signs 8 14 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b0637063806286327132 box5498_2_gram52_run32_eq (run_from_eq row5498Orientation.signs 8 6 0xb074706374b27482b472b072b062b27142714071726176217480b470 box5498_2_gram52_run40_eq (box5498_2_gram52_run48_eq))))))

def box5498_2_gram52 : Tree 12 := .close 54 0xb074706374b27482b472b072b062b27142714071726176217480b4707285b1736173b063706380628632713276217480754021304210321072855062613260327261803140317540213032107483438140316582816280625062863260324381213032106582816286322130
private theorem box5498_2_gram52_checked : box5498_2_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram52_run (by decide +kernel)

def box5498_2_gram50 : Tree 12 := .split 1 0x7183 2 3 (78145238858513) box5498_2_gram51 box5498_2_gram52
private theorem box5498_2_gram50_checked : box5498_2_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram50_run box5498_2_gram50_left_eq box5498_2_gram50_right_eq box5498_2_gram51_checked box5498_2_gram52_checked

private def box5498_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram49_right.bind (run row5498Orientation.signs 8 0x74807420421042b8728574838062603272614031b47075404310b083b062803140314387b283718386738173))).map Grid.toRows)
private def box5498_2_gram53_run0 : Option (Grid 12) := box5498_2_gram53_run0Rows.map Grid.ofRows
private theorem box5498_2_gram53_run0_eq : (box5498_2_gram49_right.bind (run row5498Orientation.signs 8 0x74807420421042b8728574838062603272614031b47075404310b083b062803140314387b283718386738173)) = box5498_2_gram53_run0 := by decide +kernel

private def box5498_2_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram53_run0.bind (run row5498Orientation.signs 8 0x74807420421042b8728574838062603272614031b47075404310b083))).map Grid.toRows)
private def box5498_2_gram53_run8 : Option (Grid 12) := box5498_2_gram53_run8Rows.map Grid.ofRows
private theorem box5498_2_gram53_run8_eq : (box5498_2_gram53_run0.bind (run row5498Orientation.signs 8 0x74807420421042b8728574838062603272614031b47075404310b083)) = box5498_2_gram53_run8 := by decide +kernel

private def box5498_2_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram53_run8.bind (run row5498Orientation.signs 6 0x74807420421042b872857483))).map Grid.toRows)
private def box5498_2_gram53_run16 : Option (Grid 12) := box5498_2_gram53_run16Rows.map Grid.ofRows
private theorem box5498_2_gram53_run16_eq : (box5498_2_gram53_run8.bind (run row5498Orientation.signs 6 0x74807420421042b872857483)) = box5498_2_gram53_run16 := by decide +kernel

private theorem box5498_2_gram53_run : box5498_2_gram49_right.bind (run row5498Orientation.signs 22 0x74807420421042b8728574838062603272614031b47075404310b083b062803140314387b283718386738173) = box5498_2_gram53_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x74807420421042b8728574838062603272614031b47075404310b083b062803140314387b283718386738173 box5498_2_gram53_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x74807420421042b8728574838062603272614031b47075404310b083 box5498_2_gram53_run8_eq (box5498_2_gram53_run16_eq))

def box5498_2_gram53 : Tree 12 := .close 22 0x74807420421042b8728574838062603272614031b47075404310b083b062803140314387b283718386738173
private theorem box5498_2_gram53_checked : box5498_2_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram53_run (by decide +kernel)

def box5498_2_gram49 : Tree 12 := .split 2 0x42858162 3 8 (157610525625455) box5498_2_gram50 box5498_2_gram53
private theorem box5498_2_gram49_checked : box5498_2_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram49_run box5498_2_gram49_left_eq box5498_2_gram49_right_eq box5498_2_gram50_checked box5498_2_gram53_checked

def box5498_2_gram37 : Tree 12 := .split 1 0x8673 2 8 (-157610525625456) box5498_2_gram38 box5498_2_gram49
private theorem box5498_2_gram37_checked : box5498_2_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram37_run box5498_2_gram37_left_eq box5498_2_gram37_right_eq box5498_2_gram38_checked box5498_2_gram49_checked

def box5498_2_gram1 : Tree 12 := .split 10 0x3261213032107263506232612130603232613210 3 8 (110324860391599) box5498_2_gram2 box5498_2_gram37
theorem box5498_2_gram1_checked : box5498_2_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram1_run box5498_2_gram1_left_eq box5498_2_gram1_right_eq box5498_2_gram2_checked box5498_2_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
