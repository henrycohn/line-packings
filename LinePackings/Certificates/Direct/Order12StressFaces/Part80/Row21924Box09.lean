module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21924_9_start : Option (Grid 12) := box21924_9_startRows.map Grid.ofRows
private theorem box21924_9_start_eq : (some (angleStart row21924Pattern row21924Cuts (208959985835573, 209329421742506))) = box21924_9_start := by decide +kernel

private def box21924_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_start.bind (run row21924Orientation.signs 20 0xb4a153715031b17571a4a184502121303210a587a18742a686a42153857153717351325185312130))).map Grid.toRows)
private def box21924_9_gram0_run0 : Option (Grid 12) := box21924_9_gram0_run0Rows.map Grid.ofRows
private theorem box21924_9_gram0_run0_eq : (box21924_9_start.bind (run row21924Orientation.signs 20 0xb4a153715031b17571a4a184502121303210a587a18742a686a42153857153717351325185312130)) = box21924_9_gram0_run0 := by decide +kernel

private theorem box21924_9_gram0_run : box21924_9_start.bind (run row21924Orientation.signs 20 0xb4a153715031b17571a4a184502121303210a587a18742a686a42153857153717351325185312130) = box21924_9_gram0_run0 :=
  box21924_9_gram0_run0_eq

private def box21924_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram0_run0 0 0 3 4 (117929211075023) false).map Grid.toRows)
private def box21924_9_gram0_left : Option (Grid 12) := box21924_9_gram0_leftRows.map Grid.ofRows
private theorem box21924_9_gram0_left_eq : splitChild? row21924Orientation.signs box21924_9_gram0_run0 0 0 3 4 (117929211075023) false = box21924_9_gram0_left := by decide +kernel

private def box21924_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram0_run0 0 0 3 4 (117929211075023) true).map Grid.toRows)
private def box21924_9_gram0_right : Option (Grid 12) := box21924_9_gram0_rightRows.map Grid.ofRows
private theorem box21924_9_gram0_right_eq : splitChild? row21924Orientation.signs box21924_9_gram0_run0 0 0 3 4 (117929211075023) true = box21924_9_gram0_right := by decide +kernel

private def box21924_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram0_left.bind (run row21924Orientation.signs 25 0xb4a89043b87194603210b1757532a0518051403121303210857421534351b0512130321054872153a5418541543121303210))).map Grid.toRows)
private def box21924_9_gram1_run0 : Option (Grid 12) := box21924_9_gram1_run0Rows.map Grid.ofRows
private theorem box21924_9_gram1_run0_eq : (box21924_9_gram0_left.bind (run row21924Orientation.signs 25 0xb4a89043b87194603210b1757532a0518051403121303210857421534351b0512130321054872153a5418541543121303210)) = box21924_9_gram1_run0 := by decide +kernel

private theorem box21924_9_gram1_run : box21924_9_gram0_left.bind (run row21924Orientation.signs 25 0xb4a89043b87194603210b1757532a0518051403121303210857421534351b0512130321054872153a5418541543121303210) = box21924_9_gram1_run0 :=
  box21924_9_gram1_run0_eq

private def box21924_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram1_run0 0 0 3 4 (96188248389966) false).map Grid.toRows)
private def box21924_9_gram1_left : Option (Grid 12) := box21924_9_gram1_leftRows.map Grid.ofRows
private theorem box21924_9_gram1_left_eq : splitChild? row21924Orientation.signs box21924_9_gram1_run0 0 0 3 4 (96188248389966) false = box21924_9_gram1_left := by decide +kernel

private def box21924_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram1_run0 0 0 3 4 (96188248389966) true).map Grid.toRows)
private def box21924_9_gram1_right : Option (Grid 12) := box21924_9_gram1_rightRows.map Grid.ofRows
private theorem box21924_9_gram1_right_eq : splitChild? row21924Orientation.signs box21924_9_gram1_run0 0 0 3 4 (96188248389966) true = box21924_9_gram1_right := by decide +kernel

private def box21924_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram1_left.bind (run row21924Orientation.signs 1 0x8543))).map Grid.toRows)
private def box21924_9_gram2_run0 : Option (Grid 12) := box21924_9_gram2_run0Rows.map Grid.ofRows
private theorem box21924_9_gram2_run0_eq : (box21924_9_gram1_left.bind (run row21924Orientation.signs 1 0x8543)) = box21924_9_gram2_run0 := by decide +kernel

private theorem box21924_9_gram2_run : box21924_9_gram1_left.bind (run row21924Orientation.signs 1 0x8543) = box21924_9_gram2_run0 :=
  box21924_9_gram2_run0_eq

def box21924_9_gram2 : Tree 12 := .close 1 0x8543
private theorem box21924_9_gram2_checked : box21924_9_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21924_9_gram2_run (by decide +kernel)

private def box21924_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram1_right.bind (run row21924Orientation.signs 32 0xb495b47595b47584b4935483954385434351534194b09460b4a85487b375758453848574b854b054548385439043607276425481735185417031b4a0946071a4a184a084b05442538143904340319460))).map Grid.toRows)
private def box21924_9_gram3_run0 : Option (Grid 12) := box21924_9_gram3_run0Rows.map Grid.ofRows
private theorem box21924_9_gram3_run0_eq : (box21924_9_gram1_right.bind (run row21924Orientation.signs 32 0xb495b47595b47584b4935483954385434351534194b09460b4a85487b375758453848574b854b054548385439043607276425481735185417031b4a0946071a4a184a084b05442538143904340319460)) = box21924_9_gram3_run0 := by decide +kernel

private def box21924_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram3_run0.bind (run row21924Orientation.signs 8 0xb495b47595b47584b493548395438543))).map Grid.toRows)
private def box21924_9_gram3_run32 : Option (Grid 12) := box21924_9_gram3_run32Rows.map Grid.ofRows
private theorem box21924_9_gram3_run32_eq : (box21924_9_gram3_run0.bind (run row21924Orientation.signs 8 0xb495b47595b47584b493548395438543)) = box21924_9_gram3_run32 := by decide +kernel

private theorem box21924_9_gram3_run : box21924_9_gram1_right.bind (run row21924Orientation.signs 40 0xb495b47595b47584b4935483954385434351534194b09460b4a85487b375758453848574b854b054548385439043607276425481735185417031b4a0946071a4a184a084b05442538143904340319460) = box21924_9_gram3_run32 :=
  run_from_eq row21924Orientation.signs 32 8 0xb495b47595b47584b4935483954385434351534194b09460b4a85487b375758453848574b854b054548385439043607276425481735185417031b4a0946071a4a184a084b05442538143904340319460 box21924_9_gram3_run0_eq (box21924_9_gram3_run32_eq)

def box21924_9_gram3 : Tree 12 := .close 40 0xb495b47595b47584b4935483954385434351534194b09460b4a85487b375758453848574b854b054548385439043607276425481735185417031b4a0946071a4a184a084b05442538143904340319460
private theorem box21924_9_gram3_checked : box21924_9_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box21924_9_gram3_run (by decide +kernel)

def box21924_9_gram1 : Tree 12 := .split 25 0xb4a89043b87194603210b1757532a0518051403121303210857421534351b0512130321054872153a5418541543121303210 3 4 (96188248389966) box21924_9_gram2 box21924_9_gram3
private theorem box21924_9_gram1_checked : box21924_9_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21924_9_gram1_run box21924_9_gram1_left_eq box21924_9_gram1_right_eq box21924_9_gram2_checked box21924_9_gram3_checked

private def box21924_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram0_right.bind (run row21924Orientation.signs 17 0x213032102153213032102153213032102153213032102153213032102153a0513210))).map Grid.toRows)
private def box21924_9_gram4_run0 : Option (Grid 12) := box21924_9_gram4_run0Rows.map Grid.ofRows
private theorem box21924_9_gram4_run0_eq : (box21924_9_gram0_right.bind (run row21924Orientation.signs 17 0x213032102153213032102153213032102153213032102153213032102153a0513210)) = box21924_9_gram4_run0 := by decide +kernel

private theorem box21924_9_gram4_run : box21924_9_gram0_right.bind (run row21924Orientation.signs 17 0x213032102153213032102153213032102153213032102153213032102153a0513210) = box21924_9_gram4_run0 :=
  box21924_9_gram4_run0_eq

private def box21924_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram4_run0 0 0 3 4 (140714566598727) false).map Grid.toRows)
private def box21924_9_gram4_left : Option (Grid 12) := box21924_9_gram4_leftRows.map Grid.ofRows
private theorem box21924_9_gram4_left_eq : splitChild? row21924Orientation.signs box21924_9_gram4_run0 0 0 3 4 (140714566598727) false = box21924_9_gram4_left := by decide +kernel

private def box21924_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram4_run0 0 0 3 4 (140714566598727) true).map Grid.toRows)
private def box21924_9_gram4_right : Option (Grid 12) := box21924_9_gram4_rightRows.map Grid.ofRows
private theorem box21924_9_gram4_right_eq : splitChild? row21924Orientation.signs box21924_9_gram4_run0 0 0 3 4 (140714566598727) true = box21924_9_gram4_right := by decide +kernel

private def box21924_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram4_left.bind (run row21924Orientation.signs 20 0x9781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a3414031))).map Grid.toRows)
private def box21924_9_gram5_run0 : Option (Grid 12) := box21924_9_gram5_run0Rows.map Grid.ofRows
private theorem box21924_9_gram5_run0_eq : (box21924_9_gram4_left.bind (run row21924Orientation.signs 20 0x9781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a3414031)) = box21924_9_gram5_run0 := by decide +kernel

private theorem box21924_9_gram5_run : box21924_9_gram4_left.bind (run row21924Orientation.signs 20 0x9781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a3414031) = box21924_9_gram5_run0 :=
  box21924_9_gram5_run0_eq

private def box21924_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram5_run0 0 0 3 4 (129321888836875) false).map Grid.toRows)
private def box21924_9_gram5_left : Option (Grid 12) := box21924_9_gram5_leftRows.map Grid.ofRows
private theorem box21924_9_gram5_left_eq : splitChild? row21924Orientation.signs box21924_9_gram5_run0 0 0 3 4 (129321888836875) false = box21924_9_gram5_left := by decide +kernel

private def box21924_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_9_gram5_run0 0 0 3 4 (129321888836875) true).map Grid.toRows)
private def box21924_9_gram5_right : Option (Grid 12) := box21924_9_gram5_rightRows.map Grid.ofRows
private theorem box21924_9_gram5_right_eq : splitChild? row21924Orientation.signs box21924_9_gram5_run0 0 0 3 4 (129321888836875) true = box21924_9_gram5_right := by decide +kernel

private def box21924_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram5_left.bind (run row21924Orientation.signs 32 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5b3759784b054a2732153954360a2a53275325371b4a0a9609460984095b797b571a47384a184a084b054a273974395438143b04390438043a541a34154314031))).map Grid.toRows)
private def box21924_9_gram6_run0 : Option (Grid 12) := box21924_9_gram6_run0Rows.map Grid.ofRows
private theorem box21924_9_gram6_run0_eq : (box21924_9_gram5_left.bind (run row21924Orientation.signs 32 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5b3759784b054a2732153954360a2a53275325371b4a0a9609460984095b797b571a47384a184a084b054a273974395438143b04390438043a541a34154314031)) = box21924_9_gram6_run0 := by decide +kernel

private def box21924_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram6_run0.bind (run row21924Orientation.signs 32 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5))).map Grid.toRows)
private def box21924_9_gram6_run32 : Option (Grid 12) := box21924_9_gram6_run32Rows.map Grid.ofRows
private theorem box21924_9_gram6_run32_eq : (box21924_9_gram6_run0.bind (run row21924Orientation.signs 32 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5)) = box21924_9_gram6_run32 := by decide +kernel

private def box21924_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram6_run32.bind (run row21924Orientation.signs 19 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b493))).map Grid.toRows)
private def box21924_9_gram6_run64 : Option (Grid 12) := box21924_9_gram6_run64Rows.map Grid.ofRows
private theorem box21924_9_gram6_run64_eq : (box21924_9_gram6_run32.bind (run row21924Orientation.signs 19 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b493)) = box21924_9_gram6_run64 := by decide +kernel

private theorem box21924_9_gram6_run : box21924_9_gram5_left.bind (run row21924Orientation.signs 83 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5b3759784b054a2732153954360a2a53275325371b4a0a9609460984095b797b571a47384a184a084b054a273974395438143b04390438043a541a34154314031) = box21924_9_gram6_run64 :=
  run_from_eq row21924Orientation.signs 32 51 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5b3759784b054a2732153954360a2a53275325371b4a0a9609460984095b797b571a47384a184a084b054a273974395438143b04390438043a541a34154314031 box21924_9_gram6_run0_eq (run_from_eq row21924Orientation.signs 32 19 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5 box21924_9_gram6_run32_eq (box21924_9_gram6_run64_eq))

def box21924_9_gram6 : Tree 12 := .close 83 0x63a9a9b5a674a5b3954354819460a940634095ba85baa5b9a3b9b3a9a9b5b8a47684b893b4939543a04360a2b4a09460a9409840864095baa5b9a3b9b3a995b7a9b5b3759784b054b493a273954360a2a53275325431b4a09460a94098403210b3a995b7a9b5b3759784b054a2732153954360a2a53275325371b4a0a9609460984095b797b571a47384a184a084b054a273974395438143b04390438043a541a34154314031
private theorem box21924_9_gram6_checked : box21924_9_gram6.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21924_9_gram6_run (by decide +kernel)

private def box21924_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram5_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_9_gram7_run0 : Option (Grid 12) := box21924_9_gram7_run0Rows.map Grid.ofRows
private theorem box21924_9_gram7_run0_eq : (box21924_9_gram5_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_9_gram7_run0 := by decide +kernel

private theorem box21924_9_gram7_run : box21924_9_gram5_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_9_gram7_run0 :=
  box21924_9_gram7_run0_eq

def box21924_9_gram7 : Tree 12 := .close 1 0x8043
private theorem box21924_9_gram7_checked : box21924_9_gram7.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21924_9_gram7_run (by decide +kernel)

def box21924_9_gram5 : Tree 12 := .split 20 0x9781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a3414031 3 4 (129321888836875) box21924_9_gram6 box21924_9_gram7
private theorem box21924_9_gram5_checked : box21924_9_gram5.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21924_9_gram5_run box21924_9_gram5_left_eq box21924_9_gram5_right_eq box21924_9_gram6_checked box21924_9_gram7_checked

private def box21924_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_9_gram4_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_9_gram8_run0 : Option (Grid 12) := box21924_9_gram8_run0Rows.map Grid.ofRows
private theorem box21924_9_gram8_run0_eq : (box21924_9_gram4_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_9_gram8_run0 := by decide +kernel

private theorem box21924_9_gram8_run : box21924_9_gram4_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_9_gram8_run0 :=
  box21924_9_gram8_run0_eq

def box21924_9_gram8 : Tree 12 := .close 1 0x8043
private theorem box21924_9_gram8_checked : box21924_9_gram8.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box21924_9_gram8_run (by decide +kernel)

def box21924_9_gram4 : Tree 12 := .split 17 0x213032102153213032102153213032102153213032102153213032102153a0513210 3 4 (140714566598727) box21924_9_gram5 box21924_9_gram8
private theorem box21924_9_gram4_checked : box21924_9_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_9_gram4_run box21924_9_gram4_left_eq box21924_9_gram4_right_eq box21924_9_gram5_checked box21924_9_gram8_checked

def box21924_9_gram0 : Tree 12 := .split 20 0xb4a153715031b17571a4a184502121303210a587a18742a686a42153857153717351325185312130 3 4 (117929211075023) box21924_9_gram1 box21924_9_gram4
private theorem box21924_9_gram0_checked : box21924_9_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_9_start = true :=
  Tree.checkToFrom_split_eq box21924_9_gram0_run box21924_9_gram0_left_eq box21924_9_gram0_right_eq box21924_9_gram1_checked box21924_9_gram4_checked

def box21924_9 : CoherenceTree 12 := .box box21924_9_gram0

theorem box21924_9_checked : box21924_9.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21924_9_gram0)
    box21924_9_start_eq box21924_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
