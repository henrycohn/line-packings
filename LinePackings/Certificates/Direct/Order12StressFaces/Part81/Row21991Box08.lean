module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21991_8_start : Option (Grid 12) := box21991_8_startRows.map Grid.ofRows
private theorem box21991_8_start_eq : (some (angleStart row21991Pattern row21991Cuts (207112806300908, 207482242207841))) = box21991_8_start := by decide +kernel

private def box21991_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_start.bind (run row21991Orientation.signs 17 0x805150212130321073857185b375a25321532130321097baa5b785b7a58773852153))).map Grid.toRows)
private def box21991_8_gram0_run0 : Option (Grid 12) := box21991_8_gram0_run0Rows.map Grid.ofRows
private theorem box21991_8_gram0_run0_eq : (box21991_8_start.bind (run row21991Orientation.signs 17 0x805150212130321073857185b375a25321532130321097baa5b785b7a58773852153)) = box21991_8_gram0_run0 := by decide +kernel

private theorem box21991_8_gram0_run : box21991_8_start.bind (run row21991Orientation.signs 17 0x805150212130321073857185b375a25321532130321097baa5b785b7a58773852153) = box21991_8_gram0_run0 :=
  box21991_8_gram0_run0_eq

private def box21991_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram0_run0 0 0 0 7 (132086893732100) false).map Grid.toRows)
private def box21991_8_gram0_left : Option (Grid 12) := box21991_8_gram0_leftRows.map Grid.ofRows
private theorem box21991_8_gram0_left_eq : splitChild? row21991Orientation.signs box21991_8_gram0_run0 0 0 0 7 (132086893732100) false = box21991_8_gram0_left := by decide +kernel

private def box21991_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram0_run0 0 0 0 7 (132086893732100) true).map Grid.toRows)
private def box21991_8_gram0_right : Option (Grid 12) := box21991_8_gram0_rightRows.map Grid.ofRows
private theorem box21991_8_gram0_right_eq : splitChild? row21991Orientation.signs box21991_8_gram0_run0 0 0 0 7 (132086893732100) true = box21991_8_gram0_right := by decide +kernel

private def box21991_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram0_left.bind (run row21991Orientation.signs 19 0x8271713070323210b087a2732153a0722130321082a7a2732153213032102153213032102153))).map Grid.toRows)
private def box21991_8_gram1_run0 : Option (Grid 12) := box21991_8_gram1_run0Rows.map Grid.ofRows
private theorem box21991_8_gram1_run0_eq : (box21991_8_gram0_left.bind (run row21991Orientation.signs 19 0x8271713070323210b087a2732153a0722130321082a7a2732153213032102153213032102153)) = box21991_8_gram1_run0 := by decide +kernel

private theorem box21991_8_gram1_run : box21991_8_gram0_left.bind (run row21991Orientation.signs 19 0x8271713070323210b087a2732153a0722130321082a7a2732153213032102153213032102153) = box21991_8_gram1_run0 :=
  box21991_8_gram1_run0_eq

private def box21991_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram1_run0 0 0 0 8 (150636476857777) false).map Grid.toRows)
private def box21991_8_gram1_left : Option (Grid 12) := box21991_8_gram1_leftRows.map Grid.ofRows
private theorem box21991_8_gram1_left_eq : splitChild? row21991Orientation.signs box21991_8_gram1_run0 0 0 0 8 (150636476857777) false = box21991_8_gram1_left := by decide +kernel

private def box21991_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram1_run0 0 0 0 8 (150636476857777) true).map Grid.toRows)
private def box21991_8_gram1_right : Option (Grid 12) := box21991_8_gram1_rightRows.map Grid.ofRows
private theorem box21991_8_gram1_right_eq : splitChild? row21991Orientation.signs box21991_8_gram1_run0 0 0 0 8 (150636476857777) true = box21991_8_gram1_right := by decide +kernel

private def box21991_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram1_left.bind (run row21991Orientation.signs 32 0xa362a632a640321063a940b7a087b07570b4a273215363a0a64040b7b4a7a087b07570b4b084a032805174b0a69081303210b4a7b087a087b4a5b075548150818051748021808130))).map Grid.toRows)
private def box21991_8_gram2_run0 : Option (Grid 12) := box21991_8_gram2_run0Rows.map Grid.ofRows
private theorem box21991_8_gram2_run0_eq : (box21991_8_gram1_left.bind (run row21991Orientation.signs 32 0xa362a632a640321063a940b7a087b07570b4a273215363a0a64040b7b4a7a087b07570b4b084a032805174b0a69081303210b4a7b087a087b4a5b075548150818051748021808130)) = box21991_8_gram2_run0 := by decide +kernel

private def box21991_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram2_run0.bind (run row21991Orientation.signs 4 0xa362a632a6403210))).map Grid.toRows)
private def box21991_8_gram2_run32 : Option (Grid 12) := box21991_8_gram2_run32Rows.map Grid.ofRows
private theorem box21991_8_gram2_run32_eq : (box21991_8_gram2_run0.bind (run row21991Orientation.signs 4 0xa362a632a6403210)) = box21991_8_gram2_run32 := by decide +kernel

private theorem box21991_8_gram2_run : box21991_8_gram1_left.bind (run row21991Orientation.signs 36 0xa362a632a640321063a940b7a087b07570b4a273215363a0a64040b7b4a7a087b07570b4b084a032805174b0a69081303210b4a7b087a087b4a5b075548150818051748021808130) = box21991_8_gram2_run32 :=
  run_from_eq row21991Orientation.signs 32 4 0xa362a632a640321063a940b7a087b07570b4a273215363a0a64040b7b4a7a087b07570b4b084a032805174b0a69081303210b4a7b087a087b4a5b075548150818051748021808130 box21991_8_gram2_run0_eq (box21991_8_gram2_run32_eq)

def box21991_8_gram2 : Tree 12 := .close 36 0xa362a632a640321063a940b7a087b07570b4a273215363a0a64040b7b4a7a087b07570b4b084a032805174b0a69081303210b4a7b087a087b4a5b075548150818051748021808130
private theorem box21991_8_gram2_checked : box21991_8_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21991_8_gram2_run (by decide +kernel)

private def box21991_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram1_right.bind (run row21991Orientation.signs 32 0x824182302130321032a9a28792a6429621a492a394a092a042a08270a640a1b782a7a287b1874296b17592a3a072807294a08270713082a7a287a1877083a0728072a6908270713082a7a287a08470838270))).map Grid.toRows)
private def box21991_8_gram3_run0 : Option (Grid 12) := box21991_8_gram3_run0Rows.map Grid.ofRows
private theorem box21991_8_gram3_run0_eq : (box21991_8_gram1_right.bind (run row21991Orientation.signs 32 0x824182302130321032a9a28792a6429621a492a394a092a042a08270a640a1b782a7a287b1874296b17592a3a072807294a08270713082a7a287a1877083a0728072a6908270713082a7a287a08470838270)) = box21991_8_gram3_run0 := by decide +kernel

private def box21991_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram3_run0.bind (run row21991Orientation.signs 9 0x824182302130321032a9a28792a6429621a4))).map Grid.toRows)
private def box21991_8_gram3_run32 : Option (Grid 12) := box21991_8_gram3_run32Rows.map Grid.ofRows
private theorem box21991_8_gram3_run32_eq : (box21991_8_gram3_run0.bind (run row21991Orientation.signs 9 0x824182302130321032a9a28792a6429621a4)) = box21991_8_gram3_run32 := by decide +kernel

private theorem box21991_8_gram3_run : box21991_8_gram1_right.bind (run row21991Orientation.signs 41 0x824182302130321032a9a28792a6429621a492a394a092a042a08270a640a1b782a7a287b1874296b17592a3a072807294a08270713082a7a287a1877083a0728072a6908270713082a7a287a08470838270) = box21991_8_gram3_run32 :=
  run_from_eq row21991Orientation.signs 32 9 0x824182302130321032a9a28792a6429621a492a394a092a042a08270a640a1b782a7a287b1874296b17592a3a072807294a08270713082a7a287a1877083a0728072a6908270713082a7a287a08470838270 box21991_8_gram3_run0_eq (box21991_8_gram3_run32_eq)

def box21991_8_gram3 : Tree 12 := .close 41 0x824182302130321032a9a28792a6429621a492a394a092a042a08270a640a1b782a7a287b1874296b17592a3a072807294a08270713082a7a287a1877083a0728072a6908270713082a7a287a08470838270
private theorem box21991_8_gram3_checked : box21991_8_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box21991_8_gram3_run (by decide +kernel)

def box21991_8_gram1 : Tree 12 := .split 19 0x8271713070323210b087a2732153a0722130321082a7a2732153213032102153213032102153 0 8 (150636476857777) box21991_8_gram2 box21991_8_gram3
private theorem box21991_8_gram1_checked : box21991_8_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21991_8_gram1_run box21991_8_gram1_left_eq box21991_8_gram1_right_eq box21991_8_gram2_checked box21991_8_gram3_checked

private def box21991_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram0_right.bind (run row21991Orientation.signs 3 0x321082a72153))).map Grid.toRows)
private def box21991_8_gram4_run0 : Option (Grid 12) := box21991_8_gram4_run0Rows.map Grid.ofRows
private theorem box21991_8_gram4_run0_eq : (box21991_8_gram0_right.bind (run row21991Orientation.signs 3 0x321082a72153)) = box21991_8_gram4_run0 := by decide +kernel

private theorem box21991_8_gram4_run : box21991_8_gram0_right.bind (run row21991Orientation.signs 3 0x321082a72153) = box21991_8_gram4_run0 :=
  box21991_8_gram4_run0_eq

private def box21991_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram4_run0 0 0 0 8 (150921106361207) false).map Grid.toRows)
private def box21991_8_gram4_left : Option (Grid 12) := box21991_8_gram4_leftRows.map Grid.ofRows
private theorem box21991_8_gram4_left_eq : splitChild? row21991Orientation.signs box21991_8_gram4_run0 0 0 0 8 (150921106361207) false = box21991_8_gram4_left := by decide +kernel

private def box21991_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram4_run0 0 0 0 8 (150921106361207) true).map Grid.toRows)
private def box21991_8_gram4_right : Option (Grid 12) := box21991_8_gram4_rightRows.map Grid.ofRows
private theorem box21991_8_gram4_right_eq : splitChild? row21991Orientation.signs box21991_8_gram4_run0 0 0 0 8 (150921106361207) true = box21991_8_gram4_right := by decide +kernel

private def box21991_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram4_left.bind (run row21991Orientation.signs 32 0xa087908350818051218094609840813090832153805194a0946098408130321097b8908321538051946098408130531090835081805121809460984081309083805194a0813080519460984081309083805198408130a08780519460813080518130))).map Grid.toRows)
private def box21991_8_gram5_run0 : Option (Grid 12) := box21991_8_gram5_run0Rows.map Grid.ofRows
private theorem box21991_8_gram5_run0_eq : (box21991_8_gram4_left.bind (run row21991Orientation.signs 32 0xa087908350818051218094609840813090832153805194a0946098408130321097b8908321538051946098408130531090835081805121809460984081309083805194a0813080519460984081309083805198408130a08780519460813080518130)) = box21991_8_gram5_run0 := by decide +kernel

private def box21991_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram5_run0.bind (run row21991Orientation.signs 17 0xa087908350818051218094609840813090832153805194a0946098408130321097b8))).map Grid.toRows)
private def box21991_8_gram5_run32 : Option (Grid 12) := box21991_8_gram5_run32Rows.map Grid.ofRows
private theorem box21991_8_gram5_run32_eq : (box21991_8_gram5_run0.bind (run row21991Orientation.signs 17 0xa087908350818051218094609840813090832153805194a0946098408130321097b8)) = box21991_8_gram5_run32 := by decide +kernel

private theorem box21991_8_gram5_run : box21991_8_gram4_left.bind (run row21991Orientation.signs 49 0xa087908350818051218094609840813090832153805194a0946098408130321097b8908321538051946098408130531090835081805121809460984081309083805194a0813080519460984081309083805198408130a08780519460813080518130) = box21991_8_gram5_run32 :=
  run_from_eq row21991Orientation.signs 32 17 0xa087908350818051218094609840813090832153805194a0946098408130321097b8908321538051946098408130531090835081805121809460984081309083805194a0813080519460984081309083805198408130a08780519460813080518130 box21991_8_gram5_run0_eq (box21991_8_gram5_run32_eq)

private def box21991_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram5_run32 0 0 0 7 (169784567969970) false).map Grid.toRows)
private def box21991_8_gram5_left : Option (Grid 12) := box21991_8_gram5_leftRows.map Grid.ofRows
private theorem box21991_8_gram5_left_eq : splitChild? row21991Orientation.signs box21991_8_gram5_run32 0 0 0 7 (169784567969970) false = box21991_8_gram5_left := by decide +kernel

private def box21991_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram5_run32 0 0 0 7 (169784567969970) true).map Grid.toRows)
private def box21991_8_gram5_right : Option (Grid 12) := box21991_8_gram5_rightRows.map Grid.ofRows
private theorem box21991_8_gram5_right_eq : splitChild? row21991Orientation.signs box21991_8_gram5_run32 0 0 0 7 (169784567969970) true = box21991_8_gram5_right := by decide +kernel

private def box21991_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram5_left.bind (run row21991Orientation.signs 10 0x841040a980a7a087a094a0646072a69076909460))).map Grid.toRows)
private def box21991_8_gram6_run0 : Option (Grid 12) := box21991_8_gram6_run0Rows.map Grid.ofRows
private theorem box21991_8_gram6_run0_eq : (box21991_8_gram5_left.bind (run row21991Orientation.signs 10 0x841040a980a7a087a094a0646072a69076909460)) = box21991_8_gram6_run0 := by decide +kernel

private theorem box21991_8_gram6_run : box21991_8_gram5_left.bind (run row21991Orientation.signs 10 0x841040a980a7a087a094a0646072a69076909460) = box21991_8_gram6_run0 :=
  box21991_8_gram6_run0_eq

def box21991_8_gram6 : Tree 12 := .close 10 0x841040a980a7a087a094a0646072a69076909460
private theorem box21991_8_gram6_checked : box21991_8_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21991_8_gram6_run (by decide +kernel)

private def box21991_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram5_right.bind (run row21991Orientation.signs 32 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a9408130321073b8a087b375a09490832153805194a0738021809460984081305310321073b8a087b375908321535081805194a07380218094609840813053103210))).map Grid.toRows)
private def box21991_8_gram7_run0 : Option (Grid 12) := box21991_8_gram7_run0Rows.map Grid.ofRows
private theorem box21991_8_gram7_run0_eq : (box21991_8_gram5_right.bind (run row21991Orientation.signs 32 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a9408130321073b8a087b375a09490832153805194a0738021809460984081305310321073b8a087b375908321535081805194a07380218094609840813053103210)) = box21991_8_gram7_run0 := by decide +kernel

private def box21991_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram7_run0.bind (run row21991Orientation.signs 32 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a940))).map Grid.toRows)
private def box21991_8_gram7_run32 : Option (Grid 12) := box21991_8_gram7_run32Rows.map Grid.ofRows
private theorem box21991_8_gram7_run32_eq : (box21991_8_gram7_run0.bind (run row21991Orientation.signs 32 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a940)) = box21991_8_gram7_run32 := by decide +kernel

private def box21991_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram7_run32.bind (run row21991Orientation.signs 32 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a0874296))).map Grid.toRows)
private def box21991_8_gram7_run64 : Option (Grid 12) := box21991_8_gram7_run64Rows.map Grid.ofRows
private theorem box21991_8_gram7_run64_eq : (box21991_8_gram7_run32.bind (run row21991Orientation.signs 32 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a0874296)) = box21991_8_gram7_run64 := by decide +kernel

private def box21991_8_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram7_run64.bind (run row21991Orientation.signs 8 0x403143212130431032104296409621a4))).map Grid.toRows)
private def box21991_8_gram7_run96 : Option (Grid 12) := box21991_8_gram7_run96Rows.map Grid.ofRows
private theorem box21991_8_gram7_run96_eq : (box21991_8_gram7_run64.bind (run row21991Orientation.signs 8 0x403143212130431032104296409621a4)) = box21991_8_gram7_run96 := by decide +kernel

private theorem box21991_8_gram7_run : box21991_8_gram5_right.bind (run row21991Orientation.signs 104 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a9408130321073b8a087b375a09490832153805194a0738021809460984081305310321073b8a087b375908321535081805194a07380218094609840813053103210) = box21991_8_gram7_run96 :=
  run_from_eq row21991Orientation.signs 32 72 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a9408130321073b8a087b375a09490832153805194a0738021809460984081305310321073b8a087b375908321535081805194a07380218094609840813053103210 box21991_8_gram7_run0_eq (run_from_eq row21991Orientation.signs 32 40 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a940 box21991_8_gram7_run32_eq (run_from_eq row21991Orientation.signs 32 8 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a0874296 box21991_8_gram7_run64_eq (box21991_8_gram7_run96_eq)))

def box21991_8_gram7 : Tree 12 := .close 104 0x403143212130431032104296409621a492a390a343a2a382428194a02180a940a2408240a1303210a087429640962184a06492a390a3a2734281805194a0a6909460a94082408130321073b8a08742964096b37560a42184a06490a34281805194a092a0a690738021809460a9408240813073b8a08742964096b375a06492a390a3a273805194a0a69073809460a9408130321073b8a087b375a09490832153805194a0738021809460984081305310321073b8a087b375908321535081805194a07380218094609840813053103210
private theorem box21991_8_gram7_checked : box21991_8_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21991_8_gram7_run (by decide +kernel)

def box21991_8_gram5 : Tree 12 := .split 49 0xa087908350818051218094609840813090832153805194a0946098408130321097b8908321538051946098408130531090835081805121809460984081309083805194a0813080519460984081309083805198408130a08780519460813080518130 0 7 (169784567969970) box21991_8_gram6 box21991_8_gram7
private theorem box21991_8_gram5_checked : box21991_8_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_8_gram5_run box21991_8_gram5_left_eq box21991_8_gram5_right_eq box21991_8_gram6_checked box21991_8_gram7_checked

private def box21991_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram4_right.bind (run row21991Orientation.signs 1 0xb083))).map Grid.toRows)
private def box21991_8_gram8_run0 : Option (Grid 12) := box21991_8_gram8_run0Rows.map Grid.ofRows
private theorem box21991_8_gram8_run0_eq : (box21991_8_gram4_right.bind (run row21991Orientation.signs 1 0xb083)) = box21991_8_gram8_run0 := by decide +kernel

private theorem box21991_8_gram8_run : box21991_8_gram4_right.bind (run row21991Orientation.signs 1 0xb083) = box21991_8_gram8_run0 :=
  box21991_8_gram8_run0_eq

private def box21991_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram8_run0 0 0 0 7 (169784567969970) false).map Grid.toRows)
private def box21991_8_gram8_left : Option (Grid 12) := box21991_8_gram8_leftRows.map Grid.ofRows
private theorem box21991_8_gram8_left_eq : splitChild? row21991Orientation.signs box21991_8_gram8_run0 0 0 0 7 (169784567969970) false = box21991_8_gram8_left := by decide +kernel

private def box21991_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram8_run0 0 0 0 7 (169784567969970) true).map Grid.toRows)
private def box21991_8_gram8_right : Option (Grid 12) := box21991_8_gram8_rightRows.map Grid.ofRows
private theorem box21991_8_gram8_right_eq : splitChild? row21991Orientation.signs box21991_8_gram8_run0 0 0 0 7 (169784567969970) true = box21991_8_gram8_right := by decide +kernel

private def box21991_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram8_left.bind (run row21991Orientation.signs 13 0xa09690a4a0949460a640607276b0b690b6a990a3a690b087a087))).map Grid.toRows)
private def box21991_8_gram9_run0 : Option (Grid 12) := box21991_8_gram9_run0Rows.map Grid.ofRows
private theorem box21991_8_gram9_run0_eq : (box21991_8_gram8_left.bind (run row21991Orientation.signs 13 0xa09690a4a0949460a640607276b0b690b6a990a3a690b087a087)) = box21991_8_gram9_run0 := by decide +kernel

private theorem box21991_8_gram9_run : box21991_8_gram8_left.bind (run row21991Orientation.signs 13 0xa09690a4a0949460a640607276b0b690b6a990a3a690b087a087) = box21991_8_gram9_run0 :=
  box21991_8_gram9_run0_eq

def box21991_8_gram9 : Tree 12 := .close 13 0xa09690a4a0949460a640607276b0b690b6a990a3a690b087a087
private theorem box21991_8_gram9_checked : box21991_8_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box21991_8_gram9_run (by decide +kernel)

private def box21991_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram8_right.bind (run row21991Orientation.signs 1 0x9460))).map Grid.toRows)
private def box21991_8_gram10_run0 : Option (Grid 12) := box21991_8_gram10_run0Rows.map Grid.ofRows
private theorem box21991_8_gram10_run0_eq : (box21991_8_gram8_right.bind (run row21991Orientation.signs 1 0x9460)) = box21991_8_gram10_run0 := by decide +kernel

private theorem box21991_8_gram10_run : box21991_8_gram8_right.bind (run row21991Orientation.signs 1 0x9460) = box21991_8_gram10_run0 :=
  box21991_8_gram10_run0_eq

private def box21991_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram10_run0 0 0 0 8 (179201674284524) false).map Grid.toRows)
private def box21991_8_gram10_left : Option (Grid 12) := box21991_8_gram10_leftRows.map Grid.ofRows
private theorem box21991_8_gram10_left_eq : splitChild? row21991Orientation.signs box21991_8_gram10_run0 0 0 0 8 (179201674284524) false = box21991_8_gram10_left := by decide +kernel

private def box21991_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram10_run0 0 0 0 8 (179201674284524) true).map Grid.toRows)
private def box21991_8_gram10_right : Option (Grid 12) := box21991_8_gram10_rightRows.map Grid.ofRows
private theorem box21991_8_gram10_right_eq : splitChild? row21991Orientation.signs box21991_8_gram10_run0 0 0 0 8 (179201674284524) true = box21991_8_gram10_right := by decide +kernel

private def box21991_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram10_left.bind (run row21991Orientation.signs 6 0xb6909460b087b08390839840))).map Grid.toRows)
private def box21991_8_gram11_run0 : Option (Grid 12) := box21991_8_gram11_run0Rows.map Grid.ofRows
private theorem box21991_8_gram11_run0_eq : (box21991_8_gram10_left.bind (run row21991Orientation.signs 6 0xb6909460b087b08390839840)) = box21991_8_gram11_run0 := by decide +kernel

private theorem box21991_8_gram11_run : box21991_8_gram10_left.bind (run row21991Orientation.signs 6 0xb6909460b087b08390839840) = box21991_8_gram11_run0 :=
  box21991_8_gram11_run0_eq

private def box21991_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram11_run0 0 0 0 7 (188633405088905) false).map Grid.toRows)
private def box21991_8_gram11_left : Option (Grid 12) := box21991_8_gram11_leftRows.map Grid.ofRows
private theorem box21991_8_gram11_left_eq : splitChild? row21991Orientation.signs box21991_8_gram11_run0 0 0 0 7 (188633405088905) false = box21991_8_gram11_left := by decide +kernel

private def box21991_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram11_run0 0 0 0 7 (188633405088905) true).map Grid.toRows)
private def box21991_8_gram11_right : Option (Grid 12) := box21991_8_gram11_rightRows.map Grid.ofRows
private theorem box21991_8_gram11_right_eq : splitChild? row21991Orientation.signs box21991_8_gram11_run0 0 0 0 7 (188633405088905) true = box21991_8_gram11_right := by decide +kernel

private def box21991_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram11_left.bind (run row21991Orientation.signs 10 0x409690a4607276b094a09460b087a087607276b0))).map Grid.toRows)
private def box21991_8_gram12_run0 : Option (Grid 12) := box21991_8_gram12_run0Rows.map Grid.ofRows
private theorem box21991_8_gram12_run0_eq : (box21991_8_gram11_left.bind (run row21991Orientation.signs 10 0x409690a4607276b094a09460b087a087607276b0)) = box21991_8_gram12_run0 := by decide +kernel

private theorem box21991_8_gram12_run : box21991_8_gram11_left.bind (run row21991Orientation.signs 10 0x409690a4607276b094a09460b087a087607276b0) = box21991_8_gram12_run0 :=
  box21991_8_gram12_run0_eq

def box21991_8_gram12 : Tree 12 := .close 10 0x409690a4607276b094a09460b087a087607276b0
private theorem box21991_8_gram12_checked : box21991_8_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box21991_8_gram12_run (by decide +kernel)

private def box21991_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram11_right.bind (run row21991Orientation.signs 32 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a6909460a940a13071302130a3b873b8b38742964096b375b17561a492a390a3a273215394a032a0a690a940a1307130a3b873b8b387b087a087b375a27382707320))).map Grid.toRows)
private def box21991_8_gram13_run0 : Option (Grid 12) := box21991_8_gram13_run0Rows.map Grid.ofRows
private theorem box21991_8_gram13_run0_eq : (box21991_8_gram11_right.bind (run row21991Orientation.signs 32 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a6909460a940a13071302130a3b873b8b38742964096b375b17561a492a390a3a273215394a032a0a690a940a1307130a3b873b8b387b087a087b375a27382707320)) = box21991_8_gram13_run0 := by decide +kernel

private def box21991_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram13_run0.bind (run row21991Orientation.signs 28 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a690))).map Grid.toRows)
private def box21991_8_gram13_run32 : Option (Grid 12) := box21991_8_gram13_run32Rows.map Grid.ofRows
private theorem box21991_8_gram13_run32_eq : (box21991_8_gram13_run0.bind (run row21991Orientation.signs 28 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a690)) = box21991_8_gram13_run32 := by decide +kernel

private theorem box21991_8_gram13_run : box21991_8_gram11_right.bind (run row21991Orientation.signs 60 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a6909460a940a13071302130a3b873b8b38742964096b375b17561a492a390a3a273215394a032a0a690a940a1307130a3b873b8b387b087a087b375a27382707320) = box21991_8_gram13_run32 :=
  run_from_eq row21991Orientation.signs 32 28 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a6909460a940a13071302130a3b873b8b38742964096b375b17561a492a390a3a273215394a032a0a690a940a1307130a3b873b8b387b087a087b375a27382707320 box21991_8_gram13_run0_eq (box21991_8_gram13_run32_eq)

def box21991_8_gram13 : Tree 12 := .close 60 0x94329261432161b094a0b6909160a9402130321040a94296b17561a421a4a094916492a390a3a27343a24281b06161b094a032a0b690a6909460a940a13071302130a3b873b8b38742964096b375b17561a492a390a3a273215394a032a0a690a940a1307130a3b873b8b387b087a087b375a27382707320
private theorem box21991_8_gram13_checked : box21991_8_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box21991_8_gram13_run (by decide +kernel)

def box21991_8_gram11 : Tree 12 := .split 6 0xb6909460b087b08390839840 0 7 (188633405088905) box21991_8_gram12 box21991_8_gram13
private theorem box21991_8_gram11_checked : box21991_8_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box21991_8_gram11_run box21991_8_gram11_left_eq box21991_8_gram11_right_eq box21991_8_gram12_checked box21991_8_gram13_checked

private def box21991_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram10_right.bind (run row21991Orientation.signs 16 0x9762a28792a376b094a032a0b69082a7a28790a382a7a287b087a08782308130))).map Grid.toRows)
private def box21991_8_gram14_run0 : Option (Grid 12) := box21991_8_gram14_run0Rows.map Grid.ofRows
private theorem box21991_8_gram14_run0_eq : (box21991_8_gram10_right.bind (run row21991Orientation.signs 16 0x9762a28792a376b094a032a0b69082a7a28790a382a7a287b087a08782308130)) = box21991_8_gram14_run0 := by decide +kernel

private theorem box21991_8_gram14_run : box21991_8_gram10_right.bind (run row21991Orientation.signs 16 0x9762a28792a376b094a032a0b69082a7a28790a382a7a287b087a08782308130) = box21991_8_gram14_run0 :=
  box21991_8_gram14_run0_eq

private def box21991_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram14_run0 0 0 0 7 (188633405088905) false).map Grid.toRows)
private def box21991_8_gram14_left : Option (Grid 12) := box21991_8_gram14_leftRows.map Grid.ofRows
private theorem box21991_8_gram14_left_eq : splitChild? row21991Orientation.signs box21991_8_gram14_run0 0 0 0 7 (188633405088905) false = box21991_8_gram14_left := by decide +kernel

private def box21991_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_8_gram14_run0 0 0 0 7 (188633405088905) true).map Grid.toRows)
private def box21991_8_gram14_right : Option (Grid 12) := box21991_8_gram14_rightRows.map Grid.ofRows
private theorem box21991_8_gram14_right_eq : splitChild? row21991Orientation.signs box21991_8_gram14_run0 0 0 0 7 (188633405088905) true = box21991_8_gram14_right := by decide +kernel

private def box21991_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram14_left.bind (run row21991Orientation.signs 32 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a19491849164753274b094a032a0b690a690b490a96094609840a13084ba74ba98b761a4a09490a397b0b4a094a0a690b4909460a640a1307130b087a08760727380))).map Grid.toRows)
private def box21991_8_gram15_run0 : Option (Grid 12) := box21991_8_gram15_run0Rows.map Grid.ofRows
private theorem box21991_8_gram15_run0_eq : (box21991_8_gram14_left.bind (run row21991Orientation.signs 32 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a19491849164753274b094a032a0b690a690b490a96094609840a13084ba74ba98b761a4a09490a397b0b4a094a0a690b4909460a640a1307130b087a08760727380)) = box21991_8_gram15_run0 := by decide +kernel

private def box21991_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram15_run0.bind (run row21991Orientation.signs 11 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a194))).map Grid.toRows)
private def box21991_8_gram15_run32 : Option (Grid 12) := box21991_8_gram15_run32Rows.map Grid.ofRows
private theorem box21991_8_gram15_run32_eq : (box21991_8_gram15_run0.bind (run row21991Orientation.signs 11 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a194)) = box21991_8_gram15_run32 := by decide +kernel

private theorem box21991_8_gram15_run : box21991_8_gram14_left.bind (run row21991Orientation.signs 43 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a19491849164753274b094a032a0b690a690b490a96094609840a13084ba74ba98b761a4a09490a397b0b4a094a0a690b4909460a640a1307130b087a08760727380) = box21991_8_gram15_run32 :=
  run_from_eq row21991Orientation.signs 32 11 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a19491849164753274b094a032a0b690a690b490a96094609840a13084ba74ba98b761a4a09490a397b0b4a094a0a690b4909460a640a1307130b087a08760727380 box21991_8_gram15_run0_eq (box21991_8_gram15_run32_eq)

def box21991_8_gram15 : Tree 12 := .close 43 0x61baa1b8b1a881b7a18771b6b175b6a471a461a4a19491849164753274b094a032a0b690a690b490a96094609840a13084ba74ba98b761a4a09490a397b0b4a094a0a690b4909460a640a1307130b087a08760727380
private theorem box21991_8_gram15_checked : box21991_8_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box21991_8_gram15_run (by decide +kernel)

private def box21991_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram14_right.bind (run row21991Orientation.signs 32 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296b37592a343a282714231403194a032a0712021a490a343a2a132428171302130a3b873b8b3874296b37592a394a032a0a3b873b8b387b087a087b37573807320))).map Grid.toRows)
private def box21991_8_gram16_run0 : Option (Grid 12) := box21991_8_gram16_run0Rows.map Grid.ofRows
private theorem box21991_8_gram16_run0_eq : (box21991_8_gram14_right.bind (run row21991Orientation.signs 32 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296b37592a343a282714231403194a032a0712021a490a343a2a132428171302130a3b873b8b3874296b37592a394a032a0a3b873b8b387b087a087b37573807320)) = box21991_8_gram16_run0 := by decide +kernel

private def box21991_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_8_gram16_run0.bind (run row21991Orientation.signs 29 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296))).map Grid.toRows)
private def box21991_8_gram16_run32 : Option (Grid 12) := box21991_8_gram16_run32Rows.map Grid.ofRows
private theorem box21991_8_gram16_run32_eq : (box21991_8_gram16_run0.bind (run row21991Orientation.signs 29 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296)) = box21991_8_gram16_run32 := by decide +kernel

private theorem box21991_8_gram16_run : box21991_8_gram14_right.bind (run row21991Orientation.signs 61 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296b37592a343a282714231403194a032a0712021a490a343a2a132428171302130a3b873b8b3874296b37592a394a032a0a3b873b8b387b087a087b37573807320) = box21991_8_gram16_run32 :=
  run_from_eq row21991Orientation.signs 32 29 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296b37592a343a282714231403194a032a0712021a490a343a2a132428171302130a3b873b8b3874296b37592a394a032a0a3b873b8b387b087a087b37573807320 box21991_8_gram16_run0_eq (box21991_8_gram16_run32_eq)

def box21991_8_gram16 : Tree 12 := .close 61 0xa783a3827382a342734282414231432132a0213084ba74ba429621a4a094926492a343a2a1324031b4a094a032a0b4909460a3b8b387a2874296b37592a343a282714231403194a032a0712021a490a343a2a132428171302130a3b873b8b3874296b37592a394a032a0a3b873b8b387b087a087b37573807320
private theorem box21991_8_gram16_checked : box21991_8_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box21991_8_gram16_run (by decide +kernel)

def box21991_8_gram14 : Tree 12 := .split 16 0x9762a28792a376b094a032a0b69082a7a28790a382a7a287b087a08782308130 0 7 (188633405088905) box21991_8_gram15 box21991_8_gram16
private theorem box21991_8_gram14_checked : box21991_8_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box21991_8_gram14_run box21991_8_gram14_left_eq box21991_8_gram14_right_eq box21991_8_gram15_checked box21991_8_gram16_checked

def box21991_8_gram10 : Tree 12 := .split 1 0x9460 0 8 (179201674284524) box21991_8_gram11 box21991_8_gram14
private theorem box21991_8_gram10_checked : box21991_8_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box21991_8_gram10_run box21991_8_gram10_left_eq box21991_8_gram10_right_eq box21991_8_gram11_checked box21991_8_gram14_checked

def box21991_8_gram8 : Tree 12 := .split 1 0xb083 0 7 (169784567969970) box21991_8_gram9 box21991_8_gram10
private theorem box21991_8_gram8_checked : box21991_8_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_8_gram8_run box21991_8_gram8_left_eq box21991_8_gram8_right_eq box21991_8_gram9_checked box21991_8_gram10_checked

def box21991_8_gram4 : Tree 12 := .split 3 0x321082a72153 0 8 (150921106361207) box21991_8_gram5 box21991_8_gram8
private theorem box21991_8_gram4_checked : box21991_8_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_8_gram4_run box21991_8_gram4_left_eq box21991_8_gram4_right_eq box21991_8_gram5_checked box21991_8_gram8_checked

def box21991_8_gram0 : Tree 12 := .split 17 0x805150212130321073857185b375a25321532130321097baa5b785b7a58773852153 0 7 (132086893732100) box21991_8_gram1 box21991_8_gram4
private theorem box21991_8_gram0_checked : box21991_8_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_8_start = true :=
  Tree.checkToFrom_split_eq box21991_8_gram0_run box21991_8_gram0_left_eq box21991_8_gram0_right_eq box21991_8_gram1_checked box21991_8_gram4_checked

def box21991_8 : CoherenceTree 12 := .box box21991_8_gram0

theorem box21991_8_checked : box21991_8.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21991_8_gram0)
    box21991_8_start_eq box21991_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
