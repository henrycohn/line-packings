module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26070_4_start : Option (Grid 12) := box26070_4_startRows.map Grid.ofRows
private theorem box26070_4_start_eq : (some (angleStart row26070Pattern row26070Cuts (205635062673177, 206004498580110))) = box26070_4_start := by decide +kernel

private def box26070_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_start.bind (run row26070Orientation.signs 9 0x327121303210a19482735073327195412130))).map Grid.toRows)
private def box26070_4_gram0_run0 : Option (Grid 12) := box26070_4_gram0_run0Rows.map Grid.ofRows
private theorem box26070_4_gram0_run0_eq : (box26070_4_start.bind (run row26070Orientation.signs 9 0x327121303210a19482735073327195412130)) = box26070_4_gram0_run0 := by decide +kernel

private theorem box26070_4_gram0_run : box26070_4_start.bind (run row26070Orientation.signs 9 0x327121303210a19482735073327195412130) = box26070_4_gram0_run0 :=
  box26070_4_gram0_run0_eq

private def box26070_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram0_run0 0 0 1 10 (96504662743532) false).map Grid.toRows)
private def box26070_4_gram0_left : Option (Grid 12) := box26070_4_gram0_leftRows.map Grid.ofRows
private theorem box26070_4_gram0_left_eq : splitChild? row26070Orientation.signs box26070_4_gram0_run0 0 0 1 10 (96504662743532) false = box26070_4_gram0_left := by decide +kernel

private def box26070_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram0_run0 0 0 1 10 (96504662743532) true).map Grid.toRows)
private def box26070_4_gram0_right : Option (Grid 12) := box26070_4_gram0_rightRows.map Grid.ofRows
private theorem box26070_4_gram0_right_eq : splitChild? row26070Orientation.signs box26070_4_gram0_run0 0 0 1 10 (96504662743532) true = box26070_4_gram0_right := by decide +kernel

private def box26070_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram0_left.bind (run row26070Orientation.signs 4 0x97a4a971745154a1))).map Grid.toRows)
private def box26070_4_gram1_run0 : Option (Grid 12) := box26070_4_gram1_run0Rows.map Grid.ofRows
private theorem box26070_4_gram1_run0_eq : (box26070_4_gram0_left.bind (run row26070Orientation.signs 4 0x97a4a971745154a1)) = box26070_4_gram1_run0 := by decide +kernel

private theorem box26070_4_gram1_run : box26070_4_gram0_left.bind (run row26070Orientation.signs 4 0x97a4a971745154a1) = box26070_4_gram1_run0 :=
  box26070_4_gram1_run0_eq

def box26070_4_gram1 : Tree 12 := .close 4 0x97a4a971745154a1
private theorem box26070_4_gram1_checked : box26070_4_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box26070_4_gram1_run (by decide +kernel)

private def box26070_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram0_right.bind (run row26070Orientation.signs 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210))).map Grid.toRows)
private def box26070_4_gram2_run0 : Option (Grid 12) := box26070_4_gram2_run0Rows.map Grid.ofRows
private theorem box26070_4_gram2_run0_eq : (box26070_4_gram0_right.bind (run row26070Orientation.signs 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210)) = box26070_4_gram2_run0 := by decide +kernel

private theorem box26070_4_gram2_run : box26070_4_gram0_right.bind (run row26070Orientation.signs 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210) = box26070_4_gram2_run0 :=
  box26070_4_gram2_run0_eq

private def box26070_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram2_run0 0 0 3 10 (-92191331836699) false).map Grid.toRows)
private def box26070_4_gram2_left : Option (Grid 12) := box26070_4_gram2_leftRows.map Grid.ofRows
private theorem box26070_4_gram2_left_eq : splitChild? row26070Orientation.signs box26070_4_gram2_run0 0 0 3 10 (-92191331836699) false = box26070_4_gram2_left := by decide +kernel

private def box26070_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram2_run0 0 0 3 10 (-92191331836699) true).map Grid.toRows)
private def box26070_4_gram2_right : Option (Grid 12) := box26070_4_gram2_rightRows.map Grid.ofRows
private theorem box26070_4_gram2_right_eq : splitChild? row26070Orientation.signs box26070_4_gram2_run0 0 0 3 10 (-92191331836699) true = box26070_4_gram2_right := by decide +kernel

private def box26070_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram2_left.bind (run row26070Orientation.signs 24 0x4051978354a1b281a19454a381934390a9409840a073827140515097a39595a354a354a195714390a19491a3a093a983))).map Grid.toRows)
private def box26070_4_gram3_run0 : Option (Grid 12) := box26070_4_gram3_run0Rows.map Grid.ofRows
private theorem box26070_4_gram3_run0_eq : (box26070_4_gram2_left.bind (run row26070Orientation.signs 24 0x4051978354a1b281a19454a381934390a9409840a073827140515097a39595a354a354a195714390a19491a3a093a983)) = box26070_4_gram3_run0 := by decide +kernel

private theorem box26070_4_gram3_run : box26070_4_gram2_left.bind (run row26070Orientation.signs 24 0x4051978354a1b281a19454a381934390a9409840a073827140515097a39595a354a354a195714390a19491a3a093a983) = box26070_4_gram3_run0 :=
  box26070_4_gram3_run0_eq

private def box26070_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram3_run0 0 0 3 10 (-120613141189774) false).map Grid.toRows)
private def box26070_4_gram3_left : Option (Grid 12) := box26070_4_gram3_leftRows.map Grid.ofRows
private theorem box26070_4_gram3_left_eq : splitChild? row26070Orientation.signs box26070_4_gram3_run0 0 0 3 10 (-120613141189774) false = box26070_4_gram3_left := by decide +kernel

private def box26070_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram3_run0 0 0 3 10 (-120613141189774) true).map Grid.toRows)
private def box26070_4_gram3_right : Option (Grid 12) := box26070_4_gram3_rightRows.map Grid.ofRows
private theorem box26070_4_gram3_right_eq : splitChild? row26070Orientation.signs box26070_4_gram3_run0 0 0 3 10 (-120613141189774) true = box26070_4_gram3_right := by decide +kernel

private def box26070_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram3_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_4_gram4_run0 : Option (Grid 12) := box26070_4_gram4_run0Rows.map Grid.ofRows
private theorem box26070_4_gram4_run0_eq : (box26070_4_gram3_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_4_gram4_run0 := by decide +kernel

private theorem box26070_4_gram4_run : box26070_4_gram3_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_4_gram4_run0 :=
  box26070_4_gram4_run0_eq

def box26070_4_gram4 : Tree 12 := .close 1 0xa031
private theorem box26070_4_gram4_checked : box26070_4_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box26070_4_gram4_run (by decide +kernel)

private def box26070_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram3_right.bind (run row26070Orientation.signs 32 0xb29792b6b796b296b976b97597837692b962b781b28195718271b72198a092a082a0a290a94075a9a29792b6b296819397838073b2814081b971827198a084a092a0a940b7a8a29787a395a390a381939783a273a0739271b7219840))).map Grid.toRows)
private def box26070_4_gram5_run0 : Option (Grid 12) := box26070_4_gram5_run0Rows.map Grid.ofRows
private theorem box26070_4_gram5_run0_eq : (box26070_4_gram3_right.bind (run row26070Orientation.signs 32 0xb29792b6b796b296b976b97597837692b962b781b28195718271b72198a092a082a0a290a94075a9a29792b6b296819397838073b2814081b971827198a084a092a0a940b7a8a29787a395a390a381939783a273a0739271b7219840)) = box26070_4_gram5_run0 := by decide +kernel

private def box26070_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram5_run0.bind (run row26070Orientation.signs 14 0xb29792b6b796b296b976b97597837692b962b781b28195718271b721))).map Grid.toRows)
private def box26070_4_gram5_run32 : Option (Grid 12) := box26070_4_gram5_run32Rows.map Grid.ofRows
private theorem box26070_4_gram5_run32_eq : (box26070_4_gram5_run0.bind (run row26070Orientation.signs 14 0xb29792b6b796b296b976b97597837692b962b781b28195718271b721)) = box26070_4_gram5_run32 := by decide +kernel

private theorem box26070_4_gram5_run : box26070_4_gram3_right.bind (run row26070Orientation.signs 46 0xb29792b6b796b296b976b97597837692b962b781b28195718271b72198a092a082a0a290a94075a9a29792b6b296819397838073b2814081b971827198a084a092a0a940b7a8a29787a395a390a381939783a273a0739271b7219840) = box26070_4_gram5_run32 :=
  run_from_eq row26070Orientation.signs 32 14 0xb29792b6b796b296b976b97597837692b962b781b28195718271b72198a092a082a0a290a94075a9a29792b6b296819397838073b2814081b971827198a084a092a0a940b7a8a29787a395a390a381939783a273a0739271b7219840 box26070_4_gram5_run0_eq (box26070_4_gram5_run32_eq)

def box26070_4_gram5 : Tree 12 := .close 46 0xb29792b6b796b296b976b97597837692b962b781b28195718271b72198a092a082a0a290a94075a9a29792b6b296819397838073b2814081b971827198a084a092a0a940b7a8a29787a395a390a381939783a273a0739271b7219840
private theorem box26070_4_gram5_checked : box26070_4_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box26070_4_gram5_run (by decide +kernel)

def box26070_4_gram3 : Tree 12 := .split 24 0x4051978354a1b281a19454a381934390a9409840a073827140515097a39595a354a354a195714390a19491a3a093a983 3 10 (-120613141189774) box26070_4_gram4 box26070_4_gram5
private theorem box26070_4_gram3_checked : box26070_4_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box26070_4_gram3_run box26070_4_gram3_left_eq box26070_4_gram3_right_eq box26070_4_gram4_checked box26070_4_gram5_checked

private theorem box26070_4_gram6_run : box26070_4_gram2_right.bind (run row26070Orientation.signs 0 0x0) = box26070_4_gram2_right :=
  run_from_zero row26070Orientation.signs 0 box26070_4_gram2_right

private def box26070_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram2_right 0 0 1 10 (135229492424058) false).map Grid.toRows)
private def box26070_4_gram6_left : Option (Grid 12) := box26070_4_gram6_leftRows.map Grid.ofRows
private theorem box26070_4_gram6_left_eq : splitChild? row26070Orientation.signs box26070_4_gram2_right 0 0 1 10 (135229492424058) false = box26070_4_gram6_left := by decide +kernel

private def box26070_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram2_right 0 0 1 10 (135229492424058) true).map Grid.toRows)
private def box26070_4_gram6_right : Option (Grid 12) := box26070_4_gram6_rightRows.map Grid.ofRows
private theorem box26070_4_gram6_right_eq : splitChild? row26070Orientation.signs box26070_4_gram2_right 0 0 1 10 (135229492424058) true = box26070_4_gram6_right := by decide +kernel

private def box26070_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram6_left.bind (run row26070Orientation.signs 3 0x405154a1a051))).map Grid.toRows)
private def box26070_4_gram7_run0 : Option (Grid 12) := box26070_4_gram7_run0Rows.map Grid.ofRows
private theorem box26070_4_gram7_run0_eq : (box26070_4_gram6_left.bind (run row26070Orientation.signs 3 0x405154a1a051)) = box26070_4_gram7_run0 := by decide +kernel

private theorem box26070_4_gram7_run : box26070_4_gram6_left.bind (run row26070Orientation.signs 3 0x405154a1a051) = box26070_4_gram7_run0 :=
  box26070_4_gram7_run0_eq

private def box26070_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram7_run0 0 0 3 10 (-55587443037193) false).map Grid.toRows)
private def box26070_4_gram7_left : Option (Grid 12) := box26070_4_gram7_leftRows.map Grid.ofRows
private theorem box26070_4_gram7_left_eq : splitChild? row26070Orientation.signs box26070_4_gram7_run0 0 0 3 10 (-55587443037193) false = box26070_4_gram7_left := by decide +kernel

private def box26070_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram7_run0 0 0 3 10 (-55587443037193) true).map Grid.toRows)
private def box26070_4_gram7_right : Option (Grid 12) := box26070_4_gram7_rightRows.map Grid.ofRows
private theorem box26070_4_gram7_right_eq : splitChild? row26070Orientation.signs box26070_4_gram7_run0 0 0 3 10 (-55587443037193) true = box26070_4_gram7_right := by decide +kernel

private def box26070_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram7_left.bind (run row26070Orientation.signs 32 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b2969173b781b971957192718271b7212180b2968193709397839173b9719271827121809840b781b28182714051509787a395a3819370939783a073957195419840))).map Grid.toRows)
private def box26070_4_gram8_run0 : Option (Grid 12) := box26070_4_gram8_run0Rows.map Grid.ofRows
private theorem box26070_4_gram8_run0_eq : (box26070_4_gram7_left.bind (run row26070Orientation.signs 32 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b2969173b781b971957192718271b7212180b2968193709397839173b9719271827121809840b781b28182714051509787a395a3819370939783a073957195419840)) = box26070_4_gram8_run0 := by decide +kernel

private def box26070_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram8_run0.bind (run row26070Orientation.signs 32 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b296))).map Grid.toRows)
private def box26070_4_gram8_run32 : Option (Grid 12) := box26070_4_gram8_run32Rows.map Grid.ofRows
private theorem box26070_4_gram8_run32_eq : (box26070_4_gram8_run0.bind (run row26070Orientation.signs 32 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b296)) = box26070_4_gram8_run32 := by decide +kernel

private def box26070_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram8_run32.bind (run row26070Orientation.signs 23 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721))).map Grid.toRows)
private def box26070_4_gram8_run64 : Option (Grid 12) := box26070_4_gram8_run64Rows.map Grid.ofRows
private theorem box26070_4_gram8_run64_eq : (box26070_4_gram8_run32.bind (run row26070Orientation.signs 23 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721)) = box26070_4_gram8_run64 := by decide +kernel

private theorem box26070_4_gram8_run : box26070_4_gram7_left.bind (run row26070Orientation.signs 87 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b2969173b781b971957192718271b7212180b2968193709397839173b9719271827121809840b781b28182714051509787a395a3819370939783a073957195419840) = box26070_4_gram8_run64 :=
  run_from_eq row26070Orientation.signs 32 55 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b2969173b781b971957192718271b7212180b2968193709397839173b9719271827121809840b781b28182714051509787a395a3819370939783a073957195419840 box26070_4_gram8_run0_eq (run_from_eq row26070Orientation.signs 32 23 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b296 box26070_4_gram8_run32_eq (box26070_4_gram8_run64_eq))

private def box26070_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram8_run64 0 0 1 10 (115867077583795) false).map Grid.toRows)
private def box26070_4_gram8_left : Option (Grid 12) := box26070_4_gram8_leftRows.map Grid.ofRows
private theorem box26070_4_gram8_left_eq : splitChild? row26070Orientation.signs box26070_4_gram8_run64 0 0 1 10 (115867077583795) false = box26070_4_gram8_left := by decide +kernel

private def box26070_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_4_gram8_run64 0 0 1 10 (115867077583795) true).map Grid.toRows)
private def box26070_4_gram8_right : Option (Grid 12) := box26070_4_gram8_rightRows.map Grid.ofRows
private theorem box26070_4_gram8_right_eq : splitChild? row26070Orientation.signs box26070_4_gram8_run64 0 0 1 10 (115867077583795) true = box26070_4_gram8_right := by decide +kernel

private def box26070_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram8_left.bind (run row26070Orientation.signs 10 0x21b8b296b975b17592a1b781a2718271b7212180))).map Grid.toRows)
private def box26070_4_gram9_run0 : Option (Grid 12) := box26070_4_gram9_run0Rows.map Grid.ofRows
private theorem box26070_4_gram9_run0_eq : (box26070_4_gram8_left.bind (run row26070Orientation.signs 10 0x21b8b296b975b17592a1b781a2718271b7212180)) = box26070_4_gram9_run0 := by decide +kernel

private theorem box26070_4_gram9_run : box26070_4_gram8_left.bind (run row26070Orientation.signs 10 0x21b8b296b975b17592a1b781a2718271b7212180) = box26070_4_gram9_run0 :=
  box26070_4_gram9_run0_eq

def box26070_4_gram9 : Tree 12 := .close 10 0x21b8b296b975b17592a1b781a2718271b7212180
private theorem box26070_4_gram9_checked : box26070_4_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box26070_4_gram9_run (by decide +kernel)

private def box26070_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram8_right.bind (run row26070Orientation.signs 23 0x21b882a7a297219792b6b296b1a5b97595a491a49283b96254a1ba81b781b28192718271b721a290829092802180))).map Grid.toRows)
private def box26070_4_gram10_run0 : Option (Grid 12) := box26070_4_gram10_run0Rows.map Grid.ofRows
private theorem box26070_4_gram10_run0_eq : (box26070_4_gram8_right.bind (run row26070Orientation.signs 23 0x21b882a7a297219792b6b296b1a5b97595a491a49283b96254a1ba81b781b28192718271b721a290829092802180)) = box26070_4_gram10_run0 := by decide +kernel

private theorem box26070_4_gram10_run : box26070_4_gram8_right.bind (run row26070Orientation.signs 23 0x21b882a7a297219792b6b296b1a5b97595a491a49283b96254a1ba81b781b28192718271b721a290829092802180) = box26070_4_gram10_run0 :=
  box26070_4_gram10_run0_eq

def box26070_4_gram10 : Tree 12 := .close 23 0x21b882a7a297219792b6b296b1a5b97595a491a49283b96254a1ba81b781b28192718271b721a290829092802180
private theorem box26070_4_gram10_checked : box26070_4_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box26070_4_gram10_run (by decide +kernel)

def box26070_4_gram8 : Tree 12 := .split 87 0x92b6b296b975b17582b1b781b281b721b296b975b175b781b2819271b72121803210a29792b6b296b975b175b721b296b975957192718271b7212180a940b296b97581939783b7219840b296b975b7212180b296b9754051b721b296b281b971957192718271b72121805097b2969173b781b971957192718271b7212180b2968193709397839173b9719271827121809840b781b28182714051509787a395a3819370939783a073957195419840 1 10 (115867077583795) box26070_4_gram9 box26070_4_gram10
private theorem box26070_4_gram8_checked : box26070_4_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box26070_4_gram8_run box26070_4_gram8_left_eq box26070_4_gram8_right_eq box26070_4_gram9_checked box26070_4_gram10_checked

private def box26070_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram7_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_4_gram11_run0 : Option (Grid 12) := box26070_4_gram11_run0Rows.map Grid.ofRows
private theorem box26070_4_gram11_run0_eq : (box26070_4_gram7_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_4_gram11_run0 := by decide +kernel

private theorem box26070_4_gram11_run : box26070_4_gram7_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_4_gram11_run0 :=
  box26070_4_gram11_run0_eq

def box26070_4_gram11 : Tree 12 := .close 1 0x87a3
private theorem box26070_4_gram11_checked : box26070_4_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box26070_4_gram11_run (by decide +kernel)

def box26070_4_gram7 : Tree 12 := .split 3 0x405154a1a051 3 10 (-55587443037193) box26070_4_gram8 box26070_4_gram11
private theorem box26070_4_gram7_checked : box26070_4_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box26070_4_gram7_run box26070_4_gram7_left_eq box26070_4_gram7_right_eq box26070_4_gram8_checked box26070_4_gram11_checked

private def box26070_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_4_gram6_right.bind (run row26070Orientation.signs 8 0xb296b281b97192718271b1a591a4ba81))).map Grid.toRows)
private def box26070_4_gram12_run0 : Option (Grid 12) := box26070_4_gram12_run0Rows.map Grid.ofRows
private theorem box26070_4_gram12_run0_eq : (box26070_4_gram6_right.bind (run row26070Orientation.signs 8 0xb296b281b97192718271b1a591a4ba81)) = box26070_4_gram12_run0 := by decide +kernel

private theorem box26070_4_gram12_run : box26070_4_gram6_right.bind (run row26070Orientation.signs 8 0xb296b281b97192718271b1a591a4ba81) = box26070_4_gram12_run0 :=
  box26070_4_gram12_run0_eq

def box26070_4_gram12 : Tree 12 := .close 8 0xb296b281b97192718271b1a591a4ba81
private theorem box26070_4_gram12_checked : box26070_4_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box26070_4_gram12_run (by decide +kernel)

def box26070_4_gram6 : Tree 12 := .split 0 0x0 1 10 (135229492424058) box26070_4_gram7 box26070_4_gram12
private theorem box26070_4_gram6_checked : box26070_4_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26070_4_gram6_run box26070_4_gram6_left_eq box26070_4_gram6_right_eq box26070_4_gram7_checked box26070_4_gram12_checked

def box26070_4_gram2 : Tree 12 := .split 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210 3 10 (-92191331836699) box26070_4_gram3 box26070_4_gram6
private theorem box26070_4_gram2_checked : box26070_4_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_4_gram2_run box26070_4_gram2_left_eq box26070_4_gram2_right_eq box26070_4_gram3_checked box26070_4_gram6_checked

def box26070_4_gram0 : Tree 12 := .split 9 0x327121303210a19482735073327195412130 1 10 (96504662743532) box26070_4_gram1 box26070_4_gram2
private theorem box26070_4_gram0_checked : box26070_4_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_4_start = true :=
  Tree.checkToFrom_split_eq box26070_4_gram0_run box26070_4_gram0_left_eq box26070_4_gram0_right_eq box26070_4_gram1_checked box26070_4_gram2_checked

def box26070_4 : CoherenceTree 12 := .box box26070_4_gram0

theorem box26070_4_checked : box26070_4.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26070_4_gram0)
    box26070_4_start_eq box26070_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
