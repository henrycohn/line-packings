module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21991_6_start : Option (Grid 12) := box21991_6_startRows.map Grid.ofRows
private theorem box21991_6_start_eq : (some (angleStart row21991Pattern row21991Cuts (206373934487043, 206743370393976))) = box21991_6_start := by decide +kernel

private def box21991_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_start.bind (run row21991Orientation.signs 25 0x82a7b375a273a2538051502121303210b4a57385438597a3215354812130321097baa5b785b7a58773852153325194602130))).map Grid.toRows)
private def box21991_6_gram0_run0 : Option (Grid 12) := box21991_6_gram0_run0Rows.map Grid.ofRows
private theorem box21991_6_gram0_run0_eq : (box21991_6_start.bind (run row21991Orientation.signs 25 0x82a7b375a273a2538051502121303210b4a57385438597a3215354812130321097baa5b785b7a58773852153325194602130)) = box21991_6_gram0_run0 := by decide +kernel

private theorem box21991_6_gram0_run : box21991_6_start.bind (run row21991Orientation.signs 25 0x82a7b375a273a2538051502121303210b4a57385438597a3215354812130321097baa5b785b7a58773852153325194602130) = box21991_6_gram0_run0 :=
  box21991_6_gram0_run0_eq

private def box21991_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram0_run0 0 0 0 7 (130517382798786) false).map Grid.toRows)
private def box21991_6_gram0_left : Option (Grid 12) := box21991_6_gram0_leftRows.map Grid.ofRows
private theorem box21991_6_gram0_left_eq : splitChild? row21991Orientation.signs box21991_6_gram0_run0 0 0 0 7 (130517382798786) false = box21991_6_gram0_left := by decide +kernel

private def box21991_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram0_run0 0 0 0 7 (130517382798786) true).map Grid.toRows)
private def box21991_6_gram0_right : Option (Grid 12) := box21991_6_gram0_rightRows.map Grid.ofRows
private theorem box21991_6_gram0_right_eq : splitChild? row21991Orientation.signs box21991_6_gram0_run0 0 0 0 7 (130517382798786) true = box21991_6_gram0_right := by decide +kernel

private def box21991_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram0_left.bind (run row21991Orientation.signs 18 0xb08492a38072b4a782a7a2732153a07274903210b073703221303210b083215380723210))).map Grid.toRows)
private def box21991_6_gram1_run0 : Option (Grid 12) := box21991_6_gram1_run0Rows.map Grid.ofRows
private theorem box21991_6_gram1_run0_eq : (box21991_6_gram0_left.bind (run row21991Orientation.signs 18 0xb08492a38072b4a782a7a2732153a07274903210b073703221303210b083215380723210)) = box21991_6_gram1_run0 := by decide +kernel

private theorem box21991_6_gram1_run : box21991_6_gram0_left.bind (run row21991Orientation.signs 18 0xb08492a38072b4a782a7a2732153a07274903210b073703221303210b083215380723210) = box21991_6_gram1_run0 :=
  box21991_6_gram1_run0_eq

private def box21991_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram1_run0 0 0 0 8 (149721452527920) false).map Grid.toRows)
private def box21991_6_gram1_left : Option (Grid 12) := box21991_6_gram1_leftRows.map Grid.ofRows
private theorem box21991_6_gram1_left_eq : splitChild? row21991Orientation.signs box21991_6_gram1_run0 0 0 0 8 (149721452527920) false = box21991_6_gram1_left := by decide +kernel

private def box21991_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram1_run0 0 0 0 8 (149721452527920) true).map Grid.toRows)
private def box21991_6_gram1_right : Option (Grid 12) := box21991_6_gram1_rightRows.map Grid.ofRows
private theorem box21991_6_gram1_right_eq : splitChild? row21991Orientation.signs box21991_6_gram1_run0 0 0 0 8 (149721452527920) true = box21991_6_gram1_right := by decide +kernel

private def box21991_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram1_left.bind (run row21991Orientation.signs 25 0x80b4b0a480a4a094a0848051b4a094a0b4909460813040b7b4a7a087b075b084a08490837082508180517480984081308210))).map Grid.toRows)
private def box21991_6_gram2_run0 : Option (Grid 12) := box21991_6_gram2_run0Rows.map Grid.ofRows
private theorem box21991_6_gram2_run0_eq : (box21991_6_gram1_left.bind (run row21991Orientation.signs 25 0x80b4b0a480a4a094a0848051b4a094a0b4909460813040b7b4a7a087b075b084a08490837082508180517480984081308210)) = box21991_6_gram2_run0 := by decide +kernel

private theorem box21991_6_gram2_run : box21991_6_gram1_left.bind (run row21991Orientation.signs 25 0x80b4b0a480a4a094a0848051b4a094a0b4909460813040b7b4a7a087b075b084a08490837082508180517480984081308210) = box21991_6_gram2_run0 :=
  box21991_6_gram2_run0_eq

def box21991_6_gram2 : Tree 12 := .close 25 0x80b4b0a480a4a094a0848051b4a094a0b4909460813040b7b4a7a087b075b084a08490837082508180517480984081308210
private theorem box21991_6_gram2_checked : box21991_6_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21991_6_gram2_run (by decide +kernel)

private def box21991_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram1_right.bind (run row21991Orientation.signs 15 0x8043431040b7b4a7b097976276b074b0b4a092a0b690b640b087a0847083))).map Grid.toRows)
private def box21991_6_gram3_run0 : Option (Grid 12) := box21991_6_gram3_run0Rows.map Grid.ofRows
private theorem box21991_6_gram3_run0_eq : (box21991_6_gram1_right.bind (run row21991Orientation.signs 15 0x8043431040b7b4a7b097976276b074b0b4a092a0b690b640b087a0847083)) = box21991_6_gram3_run0 := by decide +kernel

private theorem box21991_6_gram3_run : box21991_6_gram1_right.bind (run row21991Orientation.signs 15 0x8043431040b7b4a7b097976276b074b0b4a092a0b690b640b087a0847083) = box21991_6_gram3_run0 :=
  box21991_6_gram3_run0_eq

def box21991_6_gram3 : Tree 12 := .close 15 0x8043431040b7b4a7b097976276b074b0b4a092a0b690b640b087a0847083
private theorem box21991_6_gram3_checked : box21991_6_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21991_6_gram3_run (by decide +kernel)

def box21991_6_gram1 : Tree 12 := .split 18 0xb08492a38072b4a782a7a2732153a07274903210b073703221303210b083215380723210 0 8 (149721452527920) box21991_6_gram2 box21991_6_gram3
private theorem box21991_6_gram1_checked : box21991_6_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21991_6_gram1_run box21991_6_gram1_left_eq box21991_6_gram1_right_eq box21991_6_gram2_checked box21991_6_gram3_checked

private def box21991_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram0_right.bind (run row21991Orientation.signs 2 0x32102153))).map Grid.toRows)
private def box21991_6_gram4_run0 : Option (Grid 12) := box21991_6_gram4_run0Rows.map Grid.ofRows
private theorem box21991_6_gram4_run0_eq : (box21991_6_gram0_right.bind (run row21991Orientation.signs 2 0x32102153)) = box21991_6_gram4_run0 := by decide +kernel

private theorem box21991_6_gram4_run : box21991_6_gram0_right.bind (run row21991Orientation.signs 2 0x32102153) = box21991_6_gram4_run0 :=
  box21991_6_gram4_run0_eq

private def box21991_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram4_run0 0 0 0 8 (151973857297452) false).map Grid.toRows)
private def box21991_6_gram4_left : Option (Grid 12) := box21991_6_gram4_leftRows.map Grid.ofRows
private theorem box21991_6_gram4_left_eq : splitChild? row21991Orientation.signs box21991_6_gram4_run0 0 0 0 8 (151973857297452) false = box21991_6_gram4_left := by decide +kernel

private def box21991_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram4_run0 0 0 0 8 (151973857297452) true).map Grid.toRows)
private def box21991_6_gram4_right : Option (Grid 12) := box21991_6_gram4_rightRows.map Grid.ofRows
private theorem box21991_6_gram4_right_eq : splitChild? row21991Orientation.signs box21991_6_gram4_run0 0 0 0 8 (151973857297452) true = box21991_6_gram4_right := by decide +kernel

private def box21991_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram4_left.bind (run row21991Orientation.signs 32 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940431040a995b7a0945081435194a09460a940813040a997b8a087908321535481438180519460984081309083805194a0946098408130a0879083805198408130))).map Grid.toRows)
private def box21991_6_gram5_run0 : Option (Grid 12) := box21991_6_gram5_run0Rows.map Grid.ofRows
private theorem box21991_6_gram5_run0_eq : (box21991_6_gram4_left.bind (run row21991Orientation.signs 32 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940431040a995b7a0945081435194a09460a940813040a997b8a087908321535481438180519460984081309083805194a0946098408130a0879083805198408130)) = box21991_6_gram5_run0 := by decide +kernel

private def box21991_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram5_run0.bind (run row21991Orientation.signs 14 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940))).map Grid.toRows)
private def box21991_6_gram5_run32 : Option (Grid 12) := box21991_6_gram5_run32Rows.map Grid.ofRows
private theorem box21991_6_gram5_run32_eq : (box21991_6_gram5_run0.bind (run row21991Orientation.signs 14 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940)) = box21991_6_gram5_run32 := by decide +kernel

private theorem box21991_6_gram5_run : box21991_6_gram4_left.bind (run row21991Orientation.signs 46 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940431040a995b7a0945081435194a09460a940813040a997b8a087908321535481438180519460984081309083805194a0946098408130a0879083805198408130) = box21991_6_gram5_run32 :=
  run_from_eq row21991Orientation.signs 32 14 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940431040a995b7a0945081435194a09460a940813040a997b8a087908321535481438180519460984081309083805194a0946098408130a0879083805198408130 box21991_6_gram5_run0_eq (box21991_6_gram5_run32_eq)

def box21991_6_gram5 : Tree 12 := .close 46 0x20a5a594a094a26495834231403198a094a032a0a69054902180a940431040a995b7a0945081435194a09460a940813040a997b8a087908321535481438180519460984081309083805194a0946098408130a0879083805198408130
private theorem box21991_6_gram5_checked : box21991_6_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21991_6_gram5_run (by decide +kernel)

private def box21991_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram4_right.bind (run row21991Orientation.signs 1 0xb083))).map Grid.toRows)
private def box21991_6_gram6_run0 : Option (Grid 12) := box21991_6_gram6_run0Rows.map Grid.ofRows
private theorem box21991_6_gram6_run0_eq : (box21991_6_gram4_right.bind (run row21991Orientation.signs 1 0xb083)) = box21991_6_gram6_run0 := by decide +kernel

private theorem box21991_6_gram6_run : box21991_6_gram4_right.bind (run row21991Orientation.signs 1 0xb083) = box21991_6_gram6_run0 :=
  box21991_6_gram6_run0_eq

private def box21991_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram6_run0 0 0 0 7 (168630376596381) false).map Grid.toRows)
private def box21991_6_gram6_left : Option (Grid 12) := box21991_6_gram6_leftRows.map Grid.ofRows
private theorem box21991_6_gram6_left_eq : splitChild? row21991Orientation.signs box21991_6_gram6_run0 0 0 0 7 (168630376596381) false = box21991_6_gram6_left := by decide +kernel

private def box21991_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram6_run0 0 0 0 7 (168630376596381) true).map Grid.toRows)
private def box21991_6_gram6_right : Option (Grid 12) := box21991_6_gram6_rightRows.map Grid.ofRows
private theorem box21991_6_gram6_right_eq : splitChild? row21991Orientation.signs box21991_6_gram6_run0 0 0 0 7 (168630376596381) true = box21991_6_gram6_right := by decide +kernel

private def box21991_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram6_left.bind (run row21991Orientation.signs 14 0xa96494a0a6909460a640a06490a3607276b0b690b6a9a690b087a087))).map Grid.toRows)
private def box21991_6_gram7_run0 : Option (Grid 12) := box21991_6_gram7_run0Rows.map Grid.ofRows
private theorem box21991_6_gram7_run0_eq : (box21991_6_gram6_left.bind (run row21991Orientation.signs 14 0xa96494a0a6909460a640a06490a3607276b0b690b6a9a690b087a087)) = box21991_6_gram7_run0 := by decide +kernel

private theorem box21991_6_gram7_run : box21991_6_gram6_left.bind (run row21991Orientation.signs 14 0xa96494a0a6909460a640a06490a3607276b0b690b6a9a690b087a087) = box21991_6_gram7_run0 :=
  box21991_6_gram7_run0_eq

def box21991_6_gram7 : Tree 12 := .close 14 0xa96494a0a6909460a640a06490a3607276b0b690b6a9a690b087a087
private theorem box21991_6_gram7_checked : box21991_6_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21991_6_gram7_run (by decide +kernel)

private def box21991_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram6_right.bind (run row21991Orientation.signs 7 0xb37573b8b37573b8b37571307320))).map Grid.toRows)
private def box21991_6_gram8_run0 : Option (Grid 12) := box21991_6_gram8_run0Rows.map Grid.ofRows
private theorem box21991_6_gram8_run0_eq : (box21991_6_gram6_right.bind (run row21991Orientation.signs 7 0xb37573b8b37573b8b37571307320)) = box21991_6_gram8_run0 := by decide +kernel

private theorem box21991_6_gram8_run : box21991_6_gram6_right.bind (run row21991Orientation.signs 7 0xb37573b8b37573b8b37571307320) = box21991_6_gram8_run0 :=
  box21991_6_gram8_run0_eq

private def box21991_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram8_run0 0 0 0 8 (179358613845714) false).map Grid.toRows)
private def box21991_6_gram8_left : Option (Grid 12) := box21991_6_gram8_leftRows.map Grid.ofRows
private theorem box21991_6_gram8_left_eq : splitChild? row21991Orientation.signs box21991_6_gram8_run0 0 0 0 8 (179358613845714) false = box21991_6_gram8_left := by decide +kernel

private def box21991_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram8_run0 0 0 0 8 (179358613845714) true).map Grid.toRows)
private def box21991_6_gram8_right : Option (Grid 12) := box21991_6_gram8_rightRows.map Grid.ofRows
private theorem box21991_6_gram8_right_eq : splitChild? row21991Orientation.signs box21991_6_gram8_run0 0 0 0 8 (179358613845714) true = box21991_6_gram8_right := by decide +kernel

private def box21991_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram8_left.bind (run row21991Orientation.signs 32 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094a2738253215394a092a032a0a690a940a13074ba54ba40a9a094a96494a0b690a690b4909460a640b4a7b087a087b4a574857185b0839083a273548198408130))).map Grid.toRows)
private def box21991_6_gram9_run0 : Option (Grid 12) := box21991_6_gram9_run0Rows.map Grid.ofRows
private theorem box21991_6_gram9_run0_eq : (box21991_6_gram8_left.bind (run row21991Orientation.signs 32 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094a2738253215394a092a032a0a690a940a13074ba54ba40a9a094a96494a0b690a690b4909460a640b4a7b087a087b4a574857185b0839083a273548198408130)) = box21991_6_gram9_run0 := by decide +kernel

private def box21991_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram9_run0.bind (run row21991Orientation.signs 32 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094))).map Grid.toRows)
private def box21991_6_gram9_run32 : Option (Grid 12) := box21991_6_gram9_run32Rows.map Grid.ofRows
private theorem box21991_6_gram9_run32_eq : (box21991_6_gram9_run0.bind (run row21991Orientation.signs 32 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094)) = box21991_6_gram9_run32 := by decide +kernel

private def box21991_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram9_run32.bind (run row21991Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box21991_6_gram9_run64 : Option (Grid 12) := box21991_6_gram9_run64Rows.map Grid.ofRows
private theorem box21991_6_gram9_run64_eq : (box21991_6_gram9_run32.bind (run row21991Orientation.signs 2 0x31202196)) = box21991_6_gram9_run64 := by decide +kernel

private theorem box21991_6_gram9_run : box21991_6_gram8_left.bind (run row21991Orientation.signs 66 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094a2738253215394a092a032a0a690a940a13074ba54ba40a9a094a96494a0b690a690b4909460a640b4a7b087a087b4a574857185b0839083a273548198408130) = box21991_6_gram9_run64 :=
  run_from_eq row21991Orientation.signs 32 34 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094a2738253215394a092a032a0a690a940a13074ba54ba40a9a094a96494a0b690a690b4909460a640b4a7b087a087b4a574857185b0839083a273548198408130 box21991_6_gram9_run0_eq (run_from_eq row21991Orientation.signs 32 2 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094 box21991_6_gram9_run32_eq (box21991_6_gram9_run64_eq))

def box21991_6_gram9 : Tree 12 := .close 66 0x3120219691a461a49264a164916492a3a273a3827382618286b142818241862132a0a690b160b64086408240a1302130b0a886a74296b475b17576a471a461a460a4a094a2738253215394a092a032a0a690a940a13074ba54ba40a9a094a96494a0b690a690b4909460a640b4a7b087a087b4a574857185b0839083a273548198408130
private theorem box21991_6_gram9_checked : box21991_6_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box21991_6_gram9_run (by decide +kernel)

private def box21991_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram8_right.bind (run row21991Orientation.signs 11 0x4281b6902130a28790a382a7a287b087a08782308130))).map Grid.toRows)
private def box21991_6_gram10_run0 : Option (Grid 12) := box21991_6_gram10_run0Rows.map Grid.ofRows
private theorem box21991_6_gram10_run0_eq : (box21991_6_gram8_right.bind (run row21991Orientation.signs 11 0x4281b6902130a28790a382a7a287b087a08782308130)) = box21991_6_gram10_run0 := by decide +kernel

private theorem box21991_6_gram10_run : box21991_6_gram8_right.bind (run row21991Orientation.signs 11 0x4281b6902130a28790a382a7a287b087a08782308130) = box21991_6_gram10_run0 :=
  box21991_6_gram10_run0_eq

private def box21991_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram10_run0 0 0 0 7 (187686873495178) false).map Grid.toRows)
private def box21991_6_gram10_left : Option (Grid 12) := box21991_6_gram10_leftRows.map Grid.ofRows
private theorem box21991_6_gram10_left_eq : splitChild? row21991Orientation.signs box21991_6_gram10_run0 0 0 0 7 (187686873495178) false = box21991_6_gram10_left := by decide +kernel

private def box21991_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_6_gram10_run0 0 0 0 7 (187686873495178) true).map Grid.toRows)
private def box21991_6_gram10_right : Option (Grid 12) := box21991_6_gram10_rightRows.map Grid.ofRows
private theorem box21991_6_gram10_right_eq : splitChild? row21991Orientation.signs box21991_6_gram10_run0 0 0 0 7 (187686873495178) true = box21991_6_gram10_right := by decide +kernel

private def box21991_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram10_left.bind (run row21991Orientation.signs 8 0xa09690a4a0949460a640a087607276b0))).map Grid.toRows)
private def box21991_6_gram11_run0 : Option (Grid 12) := box21991_6_gram11_run0Rows.map Grid.ofRows
private theorem box21991_6_gram11_run0_eq : (box21991_6_gram10_left.bind (run row21991Orientation.signs 8 0xa09690a4a0949460a640a087607276b0)) = box21991_6_gram11_run0 := by decide +kernel

private theorem box21991_6_gram11_run : box21991_6_gram10_left.bind (run row21991Orientation.signs 8 0xa09690a4a0949460a640a087607276b0) = box21991_6_gram11_run0 :=
  box21991_6_gram11_run0_eq

def box21991_6_gram11 : Tree 12 := .close 8 0xa09690a4a0949460a640a087607276b0
private theorem box21991_6_gram11_checked : box21991_6_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box21991_6_gram11_run (by decide +kernel)

private def box21991_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_6_gram10_right.bind (run row21991Orientation.signs 22 0xa342432132a02130a3b8b387a2874296b37592a38273215343a2753294a032a0a3b873b8b387a087b3757320))).map Grid.toRows)
private def box21991_6_gram12_run0 : Option (Grid 12) := box21991_6_gram12_run0Rows.map Grid.ofRows
private theorem box21991_6_gram12_run0_eq : (box21991_6_gram10_right.bind (run row21991Orientation.signs 22 0xa342432132a02130a3b8b387a2874296b37592a38273215343a2753294a032a0a3b873b8b387a087b3757320)) = box21991_6_gram12_run0 := by decide +kernel

private theorem box21991_6_gram12_run : box21991_6_gram10_right.bind (run row21991Orientation.signs 22 0xa342432132a02130a3b8b387a2874296b37592a38273215343a2753294a032a0a3b873b8b387a087b3757320) = box21991_6_gram12_run0 :=
  box21991_6_gram12_run0_eq

def box21991_6_gram12 : Tree 12 := .close 22 0xa342432132a02130a3b8b387a2874296b37592a38273215343a2753294a032a0a3b873b8b387a087b3757320
private theorem box21991_6_gram12_checked : box21991_6_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box21991_6_gram12_run (by decide +kernel)

def box21991_6_gram10 : Tree 12 := .split 11 0x4281b6902130a28790a382a7a287b087a08782308130 0 7 (187686873495178) box21991_6_gram11 box21991_6_gram12
private theorem box21991_6_gram10_checked : box21991_6_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box21991_6_gram10_run box21991_6_gram10_left_eq box21991_6_gram10_right_eq box21991_6_gram11_checked box21991_6_gram12_checked

def box21991_6_gram8 : Tree 12 := .split 7 0xb37573b8b37573b8b37571307320 0 8 (179358613845714) box21991_6_gram9 box21991_6_gram10
private theorem box21991_6_gram8_checked : box21991_6_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box21991_6_gram8_run box21991_6_gram8_left_eq box21991_6_gram8_right_eq box21991_6_gram9_checked box21991_6_gram10_checked

def box21991_6_gram6 : Tree 12 := .split 1 0xb083 0 7 (168630376596381) box21991_6_gram7 box21991_6_gram8
private theorem box21991_6_gram6_checked : box21991_6_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_6_gram6_run box21991_6_gram6_left_eq box21991_6_gram6_right_eq box21991_6_gram7_checked box21991_6_gram8_checked

def box21991_6_gram4 : Tree 12 := .split 2 0x32102153 0 8 (151973857297452) box21991_6_gram5 box21991_6_gram6
private theorem box21991_6_gram4_checked : box21991_6_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_6_gram4_run box21991_6_gram4_left_eq box21991_6_gram4_right_eq box21991_6_gram5_checked box21991_6_gram6_checked

def box21991_6_gram0 : Tree 12 := .split 25 0x82a7b375a273a2538051502121303210b4a57385438597a3215354812130321097baa5b785b7a58773852153325194602130 0 7 (130517382798786) box21991_6_gram1 box21991_6_gram4
private theorem box21991_6_gram0_checked : box21991_6_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_6_start = true :=
  Tree.checkToFrom_split_eq box21991_6_gram0_run box21991_6_gram0_left_eq box21991_6_gram0_right_eq box21991_6_gram1_checked box21991_6_gram4_checked

def box21991_6 : CoherenceTree 12 := .box box21991_6_gram0

theorem box21991_6_checked : box21991_6.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21991_6_gram0)
    box21991_6_start_eq box21991_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
