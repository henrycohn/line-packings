module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box11714_10_start : Option (Grid 12) := box11714_10_startRows.map Grid.ofRows
private theorem box11714_10_start_eq : (some (angleStart row11714Pattern row11714Cuts (207482242207841, 208221114021707))) = box11714_10_start := by decide +kernel

private def box11714_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_10_start.bind (run row11714Orientation.signs 32 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b582b574a5b2a582a5a0733241403121304320321087ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7ba87a387a4b5a083708340312130321087baba87b26487a3))).map Grid.toRows)
private def box11714_10_gram0_run0 : Option (Grid 12) := box11714_10_gram0_run0Rows.map Grid.ofRows
private theorem box11714_10_gram0_run0_eq : (box11714_10_start.bind (run row11714Orientation.signs 32 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b582b574a5b2a582a5a0733241403121304320321087ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7ba87a387a4b5a083708340312130321087baba87b26487a3)) = box11714_10_gram0_run0 := by decide +kernel

private def box11714_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_10_gram0_run0.bind (run row11714Orientation.signs 32 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b5))).map Grid.toRows)
private def box11714_10_gram0_run32 : Option (Grid 12) := box11714_10_gram0_run32Rows.map Grid.ofRows
private theorem box11714_10_gram0_run32_eq : (box11714_10_gram0_run0.bind (run row11714Orientation.signs 32 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b5)) = box11714_10_gram0_run32 := by decide +kernel

private def box11714_10_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_10_gram0_run32.bind (run row11714Orientation.signs 14 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b7))).map Grid.toRows)
private def box11714_10_gram0_run64 : Option (Grid 12) := box11714_10_gram0_run64Rows.map Grid.ofRows
private theorem box11714_10_gram0_run64_eq : (box11714_10_gram0_run32.bind (run row11714Orientation.signs 14 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b7)) = box11714_10_gram0_run64 := by decide +kernel

private theorem box11714_10_gram0_run : box11714_10_start.bind (run row11714Orientation.signs 78 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b582b574a5b2a582a5a0733241403121304320321087ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7ba87a387a4b5a083708340312130321087baba87b26487a3) = box11714_10_gram0_run64 :=
  run_from_eq row11714Orientation.signs 32 46 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b582b574a5b2a582a5a0733241403121304320321087ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7ba87a387a4b5a083708340312130321087baba87b26487a3 box11714_10_gram0_run0_eq (run_from_eq row11714Orientation.signs 32 14 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b5 box11714_10_gram0_run32_eq (box11714_10_gram0_run64_eq))

private def box11714_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_10_gram0_run64 0 0 5 9 (81974367416365) false).map Grid.toRows)
private def box11714_10_gram0_left : Option (Grid 12) := box11714_10_gram0_leftRows.map Grid.ofRows
private theorem box11714_10_gram0_left_eq : splitChild? row11714Orientation.signs box11714_10_gram0_run64 0 0 5 9 (81974367416365) false = box11714_10_gram0_left := by decide +kernel

private def box11714_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_10_gram0_run64 0 0 5 9 (81974367416365) true).map Grid.toRows)
private def box11714_10_gram0_right : Option (Grid 12) := box11714_10_gram0_rightRows.map Grid.ofRows
private theorem box11714_10_gram0_right_eq : splitChild? row11714Orientation.signs box11714_10_gram0_run64 0 0 5 9 (81974367416365) true = box11714_10_gram0_right := by decide +kernel

private def box11714_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_10_gram0_left.bind (run row11714Orientation.signs 28 0xb1a7ba87b18771b4a194b783b183b3a29132813287a1b2a182312130321074bab1a871a821a881a7a495a1b495a4a1542130a49532412130))).map Grid.toRows)
private def box11714_10_gram1_run0 : Option (Grid 12) := box11714_10_gram1_run0Rows.map Grid.ofRows
private theorem box11714_10_gram1_run0_eq : (box11714_10_gram0_left.bind (run row11714Orientation.signs 28 0xb1a7ba87b18771b4a194b783b183b3a29132813287a1b2a182312130321074bab1a871a821a881a7a495a1b495a4a1542130a49532412130)) = box11714_10_gram1_run0 := by decide +kernel

private theorem box11714_10_gram1_run : box11714_10_gram0_left.bind (run row11714Orientation.signs 28 0xb1a7ba87b18771b4a194b783b183b3a29132813287a1b2a182312130321074bab1a871a821a881a7a495a1b495a4a1542130a49532412130) = box11714_10_gram1_run0 :=
  box11714_10_gram1_run0_eq

def box11714_10_gram1 : Tree 12 := .close 28 0xb1a7ba87b18771b4a194b783b183b3a29132813287a1b2a182312130321074bab1a871a821a881a7a495a1b495a4a1542130a49532412130
private theorem box11714_10_gram1_checked : box11714_10_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box11714_10_gram1_run (by decide +kernel)

private def box11714_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_10_gram0_right.bind (run row11714Orientation.signs 32 0xa873a871a32187b02130321021a880b7a1b470b4a194b0a2b0629132321021a840b760b4a194b062403121304320b2a891b7829560a29582a082324140312130432097b8b987a6878695b9523241403121304320))).map Grid.toRows)
private def box11714_10_gram2_run0 : Option (Grid 12) := box11714_10_gram2_run0Rows.map Grid.ofRows
private theorem box11714_10_gram2_run0_eq : (box11714_10_gram0_right.bind (run row11714Orientation.signs 32 0xa873a871a32187b02130321021a880b7a1b470b4a194b0a2b0629132321021a840b760b4a194b062403121304320b2a891b7829560a29582a082324140312130432097b8b987a6878695b9523241403121304320)) = box11714_10_gram2_run0 := by decide +kernel

private def box11714_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_10_gram2_run0.bind (run row11714Orientation.signs 10 0xa873a871a32187b02130321021a880b7a1b470b4))).map Grid.toRows)
private def box11714_10_gram2_run32 : Option (Grid 12) := box11714_10_gram2_run32Rows.map Grid.ofRows
private theorem box11714_10_gram2_run32_eq : (box11714_10_gram2_run0.bind (run row11714Orientation.signs 10 0xa873a871a32187b02130321021a880b7a1b470b4)) = box11714_10_gram2_run32 := by decide +kernel

private theorem box11714_10_gram2_run : box11714_10_gram0_right.bind (run row11714Orientation.signs 42 0xa873a871a32187b02130321021a880b7a1b470b4a194b0a2b0629132321021a840b760b4a194b062403121304320b2a891b7829560a29582a082324140312130432097b8b987a6878695b9523241403121304320) = box11714_10_gram2_run32 :=
  run_from_eq row11714Orientation.signs 32 10 0xa873a871a32187b02130321021a880b7a1b470b4a194b0a2b0629132321021a840b760b4a194b062403121304320b2a891b7829560a29582a082324140312130432097b8b987a6878695b9523241403121304320 box11714_10_gram2_run0_eq (box11714_10_gram2_run32_eq)

def box11714_10_gram2 : Tree 12 := .close 42 0xa873a871a32187b02130321021a880b7a1b470b4a194b0a2b0629132321021a840b760b4a194b062403121304320b2a891b7829560a29582a082324140312130432097b8b987a6878695b9523241403121304320
private theorem box11714_10_gram2_checked : box11714_10_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11714_10_gram2_run (by decide +kernel)

def box11714_10_gram0 : Tree 12 := .split 78 0x324140312130432032414031213082baa187b087b0a8a8b785b7a1b781b751b7ba87a387b187a087b0a5b174b183a1837083b173817393a2a08232412130432087ba74ba82ba42bab7a875a8b3a8a8b785b7a3b7ba87b387a4b574b582b574a5b2a582a5a0733241403121304320321087ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7ba87a387a4b5a083708340312130321087baba87b26487a3 5 9 (81974367416365) box11714_10_gram1 box11714_10_gram2
private theorem box11714_10_gram0_checked : box11714_10_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_10_start = true :=
  Tree.checkToFrom_split_eq box11714_10_gram0_run box11714_10_gram0_left_eq box11714_10_gram0_right_eq box11714_10_gram1_checked box11714_10_gram2_checked

def box11714_10 : CoherenceTree 12 := .box box11714_10_gram0

theorem box11714_10_checked : box11714_10.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box11714_10_gram0)
    box11714_10_start_eq box11714_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
