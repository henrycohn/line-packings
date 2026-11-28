module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram213_run : box21995_10_gram212_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram212_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram212_left

private def box21995_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram212_left 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram213_left : Option (Grid 12) := box21995_10_gram213_leftRows.map Grid.ofRows
private theorem box21995_10_gram213_left_eq : splitChild? row21995Orientation.signs box21995_10_gram212_left 0 0 0 5 (197108018355788) false = box21995_10_gram213_left := by decide +kernel

private def box21995_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram212_left 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram213_right : Option (Grid 12) := box21995_10_gram213_rightRows.map Grid.ofRows
private theorem box21995_10_gram213_right_eq : splitChild? row21995Orientation.signs box21995_10_gram212_left 0 0 0 5 (197108018355788) true = box21995_10_gram213_right := by decide +kernel

private def box21995_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram213_left.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_10_gram214_run0 : Option (Grid 12) := box21995_10_gram214_run0Rows.map Grid.ofRows
private theorem box21995_10_gram214_run0_eq : (box21995_10_gram213_left.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_10_gram214_run0 := by decide +kernel

private theorem box21995_10_gram214_run : box21995_10_gram213_left.bind (run row21995Orientation.signs 2 0x73855310) = box21995_10_gram214_run0 :=
  box21995_10_gram214_run0_eq

private def box21995_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram214_run0 0 0 1 11 (120625149446872) false).map Grid.toRows)
private def box21995_10_gram214_left : Option (Grid 12) := box21995_10_gram214_leftRows.map Grid.ofRows
private theorem box21995_10_gram214_left_eq : splitChild? row21995Orientation.signs box21995_10_gram214_run0 0 0 1 11 (120625149446872) false = box21995_10_gram214_left := by decide +kernel

private def box21995_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram214_run0 0 0 1 11 (120625149446872) true).map Grid.toRows)
private def box21995_10_gram214_right : Option (Grid 12) := box21995_10_gram214_rightRows.map Grid.ofRows
private theorem box21995_10_gram214_right_eq : splitChild? row21995Orientation.signs box21995_10_gram214_run0 0 0 1 11 (120625149446872) true = box21995_10_gram214_right := by decide +kernel

private def box21995_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram214_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_10_gram215_run0 : Option (Grid 12) := box21995_10_gram215_run0Rows.map Grid.ofRows
private theorem box21995_10_gram215_run0_eq : (box21995_10_gram214_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_10_gram215_run0 := by decide +kernel

private theorem box21995_10_gram215_run : box21995_10_gram214_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_10_gram215_run0 :=
  box21995_10_gram215_run0_eq

private def box21995_10_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram215_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram215_left : Option (Grid 12) := box21995_10_gram215_leftRows.map Grid.ofRows
private theorem box21995_10_gram215_left_eq : splitChild? row21995Orientation.signs box21995_10_gram215_run0 0 0 0 5 (191736188476295) false = box21995_10_gram215_left := by decide +kernel

private def box21995_10_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram215_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram215_right : Option (Grid 12) := box21995_10_gram215_rightRows.map Grid.ofRows
private theorem box21995_10_gram215_right_eq : splitChild? row21995Orientation.signs box21995_10_gram215_run0 0 0 0 5 (191736188476295) true = box21995_10_gram215_right := by decide +kernel

private def box21995_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram215_left.bind (run row21995Orientation.signs 32 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460946074ba97b8738560b2b7327532b690b460738560b2753291b0b690b72071203210a0b9738598b390838053a0b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram216_run0 : Option (Grid 12) := box21995_10_gram216_run0Rows.map Grid.ofRows
private theorem box21995_10_gram216_run0_eq : (box21995_10_gram215_left.bind (run row21995Orientation.signs 32 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460946074ba97b8738560b2b7327532b690b460738560b2753291b0b690b72071203210a0b9738598b390838053a0b260b275327032b351b251b051325021505310)) = box21995_10_gram216_run0 := by decide +kernel

private def box21995_10_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram216_run0.bind (run row21995Orientation.signs 32 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460))).map Grid.toRows)
private def box21995_10_gram216_run32 : Option (Grid 12) := box21995_10_gram216_run32Rows.map Grid.ofRows
private theorem box21995_10_gram216_run32_eq : (box21995_10_gram216_run0.bind (run row21995Orientation.signs 32 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460)) = box21995_10_gram216_run32 := by decide +kernel

private def box21995_10_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram216_run32.bind (run row21995Orientation.signs 18 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097))).map Grid.toRows)
private def box21995_10_gram216_run64 : Option (Grid 12) := box21995_10_gram216_run64Rows.map Grid.ofRows
private theorem box21995_10_gram216_run64_eq : (box21995_10_gram216_run32.bind (run row21995Orientation.signs 18 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097)) = box21995_10_gram216_run64 := by decide +kernel

private theorem box21995_10_gram216_run : box21995_10_gram215_left.bind (run row21995Orientation.signs 82 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460946074ba97b8738560b2b7327532b690b460738560b2753291b0b690b72071203210a0b9738598b390838053a0b260b275327032b351b251b051325021505310) = box21995_10_gram216_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460946074ba97b8738560b2b7327532b690b460738560b2753291b0b690b72071203210a0b9738598b390838053a0b260b275327032b351b251b051325021505310 box21995_10_gram216_run0_eq (run_from_eq row21995Orientation.signs 32 18 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460 box21995_10_gram216_run32_eq (box21995_10_gram216_run64_eq))

def box21995_10_gram216 : Tree 12 := .close 82 0xb470b760b460764074ba70b4b7a4764242b140b174919781b741b4a0b460946074baa097719440b197819471b4519741b721b690b460946074ba719460b240b1a091978194715471b690b460946074baa197719460b2b732753254b140b17491b690b460946074ba97b8738560b2b7327532b690b460738560b2753291b0b690b72071203210a0b9738598b390838053a0b260b275327032b351b251b051325021505310
private theorem box21995_10_gram216_checked : box21995_10_gram216.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram215_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram216_run (by decide +kernel)

private def box21995_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram215_right.bind (run row21995Orientation.signs 32 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194753240b1b690b460946074ba97b860b2b73240b1b690b46060b291b0b690b72071203210738598b385b39083805360b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram217_run0 : Option (Grid 12) := box21995_10_gram217_run0Rows.map Grid.ofRows
private theorem box21995_10_gram217_run0_eq : (box21995_10_gram215_right.bind (run row21995Orientation.signs 32 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194753240b1b690b460946074ba97b860b2b73240b1b690b46060b291b0b690b72071203210738598b385b39083805360b275327032b351b251b051325021505310)) = box21995_10_gram217_run0 := by decide +kernel

private def box21995_10_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram217_run0.bind (run row21995Orientation.signs 32 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194))).map Grid.toRows)
private def box21995_10_gram217_run32 : Option (Grid 12) := box21995_10_gram217_run32Rows.map Grid.ofRows
private theorem box21995_10_gram217_run32_eq : (box21995_10_gram217_run0.bind (run row21995Orientation.signs 32 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194)) = box21995_10_gram217_run32 := by decide +kernel

private def box21995_10_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram217_run32.bind (run row21995Orientation.signs 11 0x91a797a4a19471949174749197819871947197419460))).map Grid.toRows)
private def box21995_10_gram217_run64 : Option (Grid 12) := box21995_10_gram217_run64Rows.map Grid.ofRows
private theorem box21995_10_gram217_run64_eq : (box21995_10_gram217_run32.bind (run row21995Orientation.signs 11 0x91a797a4a19471949174749197819871947197419460)) = box21995_10_gram217_run64 := by decide +kernel

private theorem box21995_10_gram217_run : box21995_10_gram215_right.bind (run row21995Orientation.signs 75 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194753240b1b690b460946074ba97b860b2b73240b1b690b46060b291b0b690b72071203210738598b385b39083805360b275327032b351b251b051325021505310) = box21995_10_gram217_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194753240b1b690b460946074ba97b860b2b73240b1b690b46060b291b0b690b72071203210738598b385b39083805360b275327032b351b251b051325021505310 box21995_10_gram217_run0_eq (run_from_eq row21995Orientation.signs 32 11 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194 box21995_10_gram217_run32_eq (box21995_10_gram217_run64_eq))

def box21995_10_gram217 : Tree 12 := .close 75 0x91a797a4a1947194917474919781987194719741946074baa1b4719440b197819471b451b721b460946074ba719460b297815471b721b690b460946074ba719460b2b732753254b140b19781b460946074ba73857194753240b1b690b460946074ba97b860b2b73240b1b690b46060b291b0b690b72071203210738598b385b39083805360b275327032b351b251b051325021505310
private theorem box21995_10_gram217_checked : box21995_10_gram217.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram215_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram217_run (by decide +kernel)

def box21995_10_gram215 : Tree 12 := .split 2 0xb690b051 0 5 (191736188476295) box21995_10_gram216 box21995_10_gram217
private theorem box21995_10_gram215_checked : box21995_10_gram215.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram214_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram215_run box21995_10_gram215_left_eq box21995_10_gram215_right_eq box21995_10_gram216_checked box21995_10_gram217_checked

private def box21995_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram214_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_10_gram218_run0 : Option (Grid 12) := box21995_10_gram218_run0Rows.map Grid.ofRows
private theorem box21995_10_gram218_run0_eq : (box21995_10_gram214_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_10_gram218_run0 := by decide +kernel

private theorem box21995_10_gram218_run : box21995_10_gram214_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_10_gram218_run0 :=
  box21995_10_gram218_run0_eq

private def box21995_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram218_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram218_left : Option (Grid 12) := box21995_10_gram218_leftRows.map Grid.ofRows
private theorem box21995_10_gram218_left_eq : splitChild? row21995Orientation.signs box21995_10_gram218_run0 0 0 0 5 (191736188476295) false = box21995_10_gram218_left := by decide +kernel

private def box21995_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram218_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram218_right : Option (Grid 12) := box21995_10_gram218_rightRows.map Grid.ofRows
private theorem box21995_10_gram218_right_eq : splitChild? row21995Orientation.signs box21995_10_gram218_run0 0 0 0 5 (191736188476295) true = box21995_10_gram218_right := by decide +kernel

private def box21995_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram218_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a47194749197819471b741b460946074ba60b2b73271324091b690b460946060b291b0b6907120321097b8738598b39083805360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram219_run0 : Option (Grid 12) := box21995_10_gram219_run0Rows.map Grid.ofRows
private theorem box21995_10_gram219_run0_eq : (box21995_10_gram218_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a47194749197819471b741b460946074ba60b2b73271324091b690b460946060b291b0b6907120321097b8738598b39083805360b2b7327032b351b251b051325021505310)) = box21995_10_gram219_run0 := by decide +kernel

private def box21995_10_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram219_run0.bind (run row21995Orientation.signs 6 0x974174ba97b8b7a471947491))).map Grid.toRows)
private def box21995_10_gram219_run32 : Option (Grid 12) := box21995_10_gram219_run32Rows.map Grid.ofRows
private theorem box21995_10_gram219_run32_eq : (box21995_10_gram219_run0.bind (run row21995Orientation.signs 6 0x974174ba97b8b7a471947491)) = box21995_10_gram219_run32 := by decide +kernel

private theorem box21995_10_gram219_run : box21995_10_gram218_left.bind (run row21995Orientation.signs 38 0x974174ba97b8b7a47194749197819471b741b460946074ba60b2b73271324091b690b460946060b291b0b6907120321097b8738598b39083805360b2b7327032b351b251b051325021505310) = box21995_10_gram219_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x974174ba97b8b7a47194749197819471b741b460946074ba60b2b73271324091b690b460946060b291b0b6907120321097b8738598b39083805360b2b7327032b351b251b051325021505310 box21995_10_gram219_run0_eq (box21995_10_gram219_run32_eq)

def box21995_10_gram219 : Tree 12 := .close 38 0x974174ba97b8b7a47194749197819471b741b460946074ba60b2b73271324091b690b460946060b291b0b6907120321097b8738598b39083805360b2b7327032b351b251b051325021505310
private theorem box21995_10_gram219_checked : box21995_10_gram219.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram218_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram219_run (by decide +kernel)

private def box21995_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram218_right.bind (run row21995Orientation.signs 32 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba97b8738560b2b7327532a091409184b091b0b690b4909460b72071203210a0b9738598b385b380b390838053a0b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram220_run0 : Option (Grid 12) := box21995_10_gram220_run0Rows.map Grid.ofRows
private theorem box21995_10_gram220_run0_eq : (box21995_10_gram218_right.bind (run row21995Orientation.signs 32 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba97b8738560b2b7327532a091409184b091b0b690b4909460b72071203210a0b9738598b385b380b390838053a0b260b275327032b351b251b051325021505310)) = box21995_10_gram220_run0 := by decide +kernel

private def box21995_10_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram220_run0.bind (run row21995Orientation.signs 32 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba))).map Grid.toRows)
private def box21995_10_gram220_run32 : Option (Grid 12) := box21995_10_gram220_run32Rows.map Grid.ofRows
private theorem box21995_10_gram220_run32_eq : (box21995_10_gram220_run0.bind (run row21995Orientation.signs 32 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba)) = box21995_10_gram220_run32 := by decide +kernel

private def box21995_10_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram220_run32.bind (run row21995Orientation.signs 21 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460))).map Grid.toRows)
private def box21995_10_gram220_run64 : Option (Grid 12) := box21995_10_gram220_run64Rows.map Grid.ofRows
private theorem box21995_10_gram220_run64_eq : (box21995_10_gram220_run32.bind (run row21995Orientation.signs 21 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460)) = box21995_10_gram220_run64 := by decide +kernel

private theorem box21995_10_gram220_run : box21995_10_gram218_right.bind (run row21995Orientation.signs 85 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba97b8738560b2b7327532a091409184b091b0b690b4909460b72071203210a0b9738598b385b380b390838053a0b260b275327032b351b251b051325021505310) = box21995_10_gram220_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba97b8738560b2b7327532a091409184b091b0b690b4909460b72071203210a0b9738598b385b380b390838053a0b260b275327032b351b251b051325021505310 box21995_10_gram220_run0_eq (run_from_eq row21995Orientation.signs 32 21 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba box21995_10_gram220_run32_eq (box21995_10_gram220_run64_eq))

def box21995_10_gram220 : Tree 12 := .close 85 0x8074706480b3845360b2764254b142b140b17691849174919781987194719741b34161b0b4a0b4609460b640b410431074ba40ba97b8a097b7a471947491a09140914351b7419741b690b460946074ba97b87194a16460b2b73254b1409161b0b690a690b460946074ba97b8738560b2b7327532a091409184b091b0b690b4909460b72071203210a0b9738598b385b380b390838053a0b260b275327032b351b251b051325021505310
private theorem box21995_10_gram220_checked : box21995_10_gram220.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram218_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram220_run (by decide +kernel)

def box21995_10_gram218 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (191736188476295) box21995_10_gram219 box21995_10_gram220
private theorem box21995_10_gram218_checked : box21995_10_gram218.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram214_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram218_run box21995_10_gram218_left_eq box21995_10_gram218_right_eq box21995_10_gram219_checked box21995_10_gram220_checked

def box21995_10_gram214 : Tree 12 := .split 2 0x73855310 1 11 (120625149446872) box21995_10_gram215 box21995_10_gram218
private theorem box21995_10_gram214_checked : box21995_10_gram214.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram213_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram214_run box21995_10_gram214_left_eq box21995_10_gram214_right_eq box21995_10_gram215_checked box21995_10_gram218_checked

private def box21995_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram213_right.bind (run row21995Orientation.signs 6 0x738590838053325021505310))).map Grid.toRows)
private def box21995_10_gram221_run0 : Option (Grid 12) := box21995_10_gram221_run0Rows.map Grid.ofRows
private theorem box21995_10_gram221_run0_eq : (box21995_10_gram213_right.bind (run row21995Orientation.signs 6 0x738590838053325021505310)) = box21995_10_gram221_run0 := by decide +kernel

private theorem box21995_10_gram221_run : box21995_10_gram213_right.bind (run row21995Orientation.signs 6 0x738590838053325021505310) = box21995_10_gram221_run0 :=
  box21995_10_gram221_run0_eq

private def box21995_10_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram221_run0 0 0 1 11 (120625149446872) false).map Grid.toRows)
private def box21995_10_gram221_left : Option (Grid 12) := box21995_10_gram221_leftRows.map Grid.ofRows
private theorem box21995_10_gram221_left_eq : splitChild? row21995Orientation.signs box21995_10_gram221_run0 0 0 1 11 (120625149446872) false = box21995_10_gram221_left := by decide +kernel

private def box21995_10_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram221_run0 0 0 1 11 (120625149446872) true).map Grid.toRows)
private def box21995_10_gram221_right : Option (Grid 12) := box21995_10_gram221_rightRows.map Grid.ofRows
private theorem box21995_10_gram221_right_eq : splitChild? row21995Orientation.signs box21995_10_gram221_run0 0 0 1 11 (120625149446872) true = box21995_10_gram221_right := by decide +kernel

private def box21995_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram221_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_10_gram222_run0 : Option (Grid 12) := box21995_10_gram222_run0Rows.map Grid.ofRows
private theorem box21995_10_gram222_run0_eq : (box21995_10_gram221_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_10_gram222_run0 := by decide +kernel

private theorem box21995_10_gram222_run : box21995_10_gram221_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_10_gram222_run0 :=
  box21995_10_gram222_run0_eq

private def box21995_10_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram222_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram222_left : Option (Grid 12) := box21995_10_gram222_leftRows.map Grid.ofRows
private theorem box21995_10_gram222_left_eq : splitChild? row21995Orientation.signs box21995_10_gram222_run0 0 0 0 5 (202479848235281) false = box21995_10_gram222_left := by decide +kernel

private def box21995_10_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram222_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram222_right : Option (Grid 12) := box21995_10_gram222_rightRows.map Grid.ofRows
private theorem box21995_10_gram222_right_eq : splitChild? row21995Orientation.signs box21995_10_gram222_run0 0 0 0 5 (202479848235281) true = box21995_10_gram222_right := by decide +kernel

private def box21995_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram222_left.bind (run row21995Orientation.signs 32 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1b690b460738560b2753240b1b690b46097b8815360b2409191b0b6909460b72071203210738598b385b39083805360b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram223_run0 : Option (Grid 12) := box21995_10_gram223_run0Rows.map Grid.ofRows
private theorem box21995_10_gram223_run0_eq : (box21995_10_gram222_left.bind (run row21995Orientation.signs 32 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1b690b460738560b2753240b1b690b46097b8815360b2409191b0b6909460b72071203210738598b385b39083805360b275327032b351b251b051325021505310)) = box21995_10_gram223_run0 := by decide +kernel

private def box21995_10_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram223_run0.bind (run row21995Orientation.signs 32 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1))).map Grid.toRows)
private def box21995_10_gram223_run32 : Option (Grid 12) := box21995_10_gram223_run32Rows.map Grid.ofRows
private theorem box21995_10_gram223_run32_eq : (box21995_10_gram223_run0.bind (run row21995Orientation.signs 32 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1)) = box21995_10_gram223_run32 := by decide +kernel

private def box21995_10_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram223_run32.bind (run row21995Orientation.signs 24 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781))).map Grid.toRows)
private def box21995_10_gram223_run64 : Option (Grid 12) := box21995_10_gram223_run64Rows.map Grid.ofRows
private theorem box21995_10_gram223_run64_eq : (box21995_10_gram223_run32.bind (run row21995Orientation.signs 24 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781)) = box21995_10_gram223_run64 := by decide +kernel

private theorem box21995_10_gram223_run : box21995_10_gram222_left.bind (run row21995Orientation.signs 88 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1b690b460738560b2753240b1b690b46097b8815360b2409191b0b6909460b72071203210738598b385b39083805360b275327032b351b251b051325021505310) = box21995_10_gram223_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1b690b460738560b2753240b1b690b46097b8815360b2409191b0b6909460b72071203210738598b385b39083805360b275327032b351b251b051325021505310 box21995_10_gram223_run0_eq (run_from_eq row21995Orientation.signs 32 24 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1 box21995_10_gram223_run32_eq (box21995_10_gram223_run64_eq))

private def box21995_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram223_run64 0 0 1 11 (117795166194442) false).map Grid.toRows)
private def box21995_10_gram223_left : Option (Grid 12) := box21995_10_gram223_leftRows.map Grid.ofRows
private theorem box21995_10_gram223_left_eq : splitChild? row21995Orientation.signs box21995_10_gram223_run64 0 0 1 11 (117795166194442) false = box21995_10_gram223_left := by decide +kernel

private def box21995_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram223_run64 0 0 1 11 (117795166194442) true).map Grid.toRows)
private def box21995_10_gram223_right : Option (Grid 12) := box21995_10_gram223_rightRows.map Grid.ofRows
private theorem box21995_10_gram223_right_eq : splitChild? row21995Orientation.signs box21995_10_gram223_run64 0 0 1 11 (117795166194442) true = box21995_10_gram223_right := by decide +kernel

private def box21995_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram223_left.bind (run row21995Orientation.signs 27 0x9264928342b1b47194718271b451974191b0946074ba97b842967194928360b2813240b1b7819781947154718271b451b251b051b741))).map Grid.toRows)
private def box21995_10_gram224_run0 : Option (Grid 12) := box21995_10_gram224_run0Rows.map Grid.ofRows
private theorem box21995_10_gram224_run0_eq : (box21995_10_gram223_left.bind (run row21995Orientation.signs 27 0x9264928342b1b47194718271b451974191b0946074ba97b842967194928360b2813240b1b7819781947154718271b451b251b051b741)) = box21995_10_gram224_run0 := by decide +kernel

private theorem box21995_10_gram224_run : box21995_10_gram223_left.bind (run row21995Orientation.signs 27 0x9264928342b1b47194718271b451974191b0946074ba97b842967194928360b2813240b1b7819781947154718271b451b251b051b741) = box21995_10_gram224_run0 :=
  box21995_10_gram224_run0_eq

def box21995_10_gram224 : Tree 12 := .close 27 0x9264928342b1b47194718271b451974191b0946074ba97b842967194928360b2813240b1b7819781947154718271b451b251b051b741
private theorem box21995_10_gram224_checked : box21995_10_gram224.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram223_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram224_run (by decide +kernel)

private def box21995_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram223_right.bind (run row21995Orientation.signs 13 0xb640b41040baa097a08760b240b1b451b251b0519741702191b0))).map Grid.toRows)
private def box21995_10_gram225_run0 : Option (Grid 12) := box21995_10_gram225_run0Rows.map Grid.ofRows
private theorem box21995_10_gram225_run0_eq : (box21995_10_gram223_right.bind (run row21995Orientation.signs 13 0xb640b41040baa097a08760b240b1b451b251b0519741702191b0)) = box21995_10_gram225_run0 := by decide +kernel

private theorem box21995_10_gram225_run : box21995_10_gram223_right.bind (run row21995Orientation.signs 13 0xb640b41040baa097a08760b240b1b451b251b0519741702191b0) = box21995_10_gram225_run0 :=
  box21995_10_gram225_run0_eq

def box21995_10_gram225 : Tree 12 := .close 13 0xb640b41040baa097a08760b240b1b451b251b0519741702191b0
private theorem box21995_10_gram225_checked : box21995_10_gram225.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram223_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram225_run (by decide +kernel)

def box21995_10_gram223 : Tree 12 := .split 88 0x74ba719497815471b72174ba71949781b72174ba719454b19781b72174ba71949781b721b460946074ba719440b19781b721b460946074ba719440b19781b690b460946074ba719460b2b73240b19781b690b460946074ba7385719440b19781b460946074ba60b2b7327532713240b1b690b460738560b2753240b1b690b46097b8815360b2409191b0b6909460b72071203210738598b385b39083805360b275327032b351b251b051325021505310 1 11 (117795166194442) box21995_10_gram224 box21995_10_gram225
private theorem box21995_10_gram223_checked : box21995_10_gram223.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram222_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram223_run box21995_10_gram223_left_eq box21995_10_gram223_right_eq box21995_10_gram224_checked box21995_10_gram225_checked

private def box21995_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram222_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690b4609460a1b997b8a3b87385a0b260b2409191b0b6909460b72071203210a0b985b382b39083b25381538053a8b260b27032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram226_run0 : Option (Grid 12) := box21995_10_gram226_run0Rows.map Grid.ofRows
private theorem box21995_10_gram226_run0_eq : (box21995_10_gram222_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690b4609460a1b997b8a3b87385a0b260b2409191b0b6909460b72071203210a0b985b382b39083b25381538053a8b260b27032a2b1b351b251b051325021505310)) = box21995_10_gram226_run0 := by decide +kernel

private def box21995_10_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram226_run0.bind (run row21995Orientation.signs 31 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690))).map Grid.toRows)
private def box21995_10_gram226_run32 : Option (Grid 12) := box21995_10_gram226_run32Rows.map Grid.ofRows
private theorem box21995_10_gram226_run32_eq : (box21995_10_gram226_run0.bind (run row21995Orientation.signs 31 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690)) = box21995_10_gram226_run32 := by decide +kernel

private theorem box21995_10_gram226_run : box21995_10_gram222_right.bind (run row21995Orientation.signs 63 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690b4609460a1b997b8a3b87385a0b260b2409191b0b6909460b72071203210a0b985b382b39083b25381538053a8b260b27032a2b1b351b251b051325021505310) = box21995_10_gram226_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690b4609460a1b997b8a3b87385a0b260b2409191b0b6909460b72071203210a0b985b382b39083b25381538053a8b260b27032a2b1b351b251b051325021505310 box21995_10_gram226_run0_eq (box21995_10_gram226_run32_eq)

def box21995_10_gram226 : Tree 12 := .close 63 0xa271a23171baa3b8a187a1947194a854a5b3b732a5b154b184919781b460946084ba74ba71ba7385a1648493a8b260b2b7327532409143b061b0b690a690b4609460a1b997b8a3b87385a0b260b2409191b0b6909460b72071203210a0b985b382b39083b25381538053a8b260b27032a2b1b351b251b051325021505310
private theorem box21995_10_gram226_checked : box21995_10_gram226.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram222_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram226_run (by decide +kernel)

def box21995_10_gram222 : Tree 12 := .split 2 0xb690b051 0 5 (202479848235281) box21995_10_gram223 box21995_10_gram226
private theorem box21995_10_gram222_checked : box21995_10_gram222.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram221_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram222_run box21995_10_gram222_left_eq box21995_10_gram222_right_eq box21995_10_gram223_checked box21995_10_gram226_checked

private def box21995_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram221_right.bind (run row21995Orientation.signs 12 0xb69060b2b69060b2b69060b2b69080b3b253b351b251b051))).map Grid.toRows)
private def box21995_10_gram227_run0 : Option (Grid 12) := box21995_10_gram227_run0Rows.map Grid.ofRows
private theorem box21995_10_gram227_run0_eq : (box21995_10_gram221_right.bind (run row21995Orientation.signs 12 0xb69060b2b69060b2b69060b2b69080b3b253b351b251b051)) = box21995_10_gram227_run0 := by decide +kernel

private theorem box21995_10_gram227_run : box21995_10_gram221_right.bind (run row21995Orientation.signs 12 0xb69060b2b69060b2b69060b2b69080b3b253b351b251b051) = box21995_10_gram227_run0 :=
  box21995_10_gram227_run0_eq

private def box21995_10_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram227_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram227_left : Option (Grid 12) := box21995_10_gram227_leftRows.map Grid.ofRows
private theorem box21995_10_gram227_left_eq : splitChild? row21995Orientation.signs box21995_10_gram227_run0 0 0 0 5 (202479848235281) false = box21995_10_gram227_left := by decide +kernel

private def box21995_10_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram227_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram227_right : Option (Grid 12) := box21995_10_gram227_rightRows.map Grid.ofRows
private theorem box21995_10_gram227_right_eq : splitChild? row21995Orientation.signs box21995_10_gram227_run0 0 0 0 5 (202479848235281) true = box21995_10_gram227_right := by decide +kernel

private def box21995_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram227_left.bind (run row21995Orientation.signs 32 0x91a7a19471949174978194719741946074baa1b47194b7324091b460946074ba97b8738560b24091b690b4609460815360b2b7327532409191b0b6909460b72071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram228_run0 : Option (Grid 12) := box21995_10_gram228_run0Rows.map Grid.ofRows
private theorem box21995_10_gram228_run0_eq : (box21995_10_gram227_left.bind (run row21995Orientation.signs 32 0x91a7a19471949174978194719741946074baa1b47194b7324091b460946074ba97b8738560b24091b690b4609460815360b2b7327532409191b0b6909460b72071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_10_gram228_run0 := by decide +kernel

private def box21995_10_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram228_run0.bind (run row21995Orientation.signs 15 0x91a7a19471949174978194719741946074baa1b47194b7324091b4609460))).map Grid.toRows)
private def box21995_10_gram228_run32 : Option (Grid 12) := box21995_10_gram228_run32Rows.map Grid.ofRows
private theorem box21995_10_gram228_run32_eq : (box21995_10_gram228_run0.bind (run row21995Orientation.signs 15 0x91a7a19471949174978194719741946074baa1b47194b7324091b4609460)) = box21995_10_gram228_run32 := by decide +kernel

private theorem box21995_10_gram228_run : box21995_10_gram227_left.bind (run row21995Orientation.signs 47 0x91a7a19471949174978194719741946074baa1b47194b7324091b460946074ba97b8738560b24091b690b4609460815360b2b7327532409191b0b6909460b72071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_10_gram228_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x91a7a19471949174978194719741946074baa1b47194b7324091b460946074ba97b8738560b24091b690b4609460815360b2b7327532409191b0b6909460b72071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_10_gram228_run0_eq (box21995_10_gram228_run32_eq)

def box21995_10_gram228 : Tree 12 := .close 47 0x91a7a19471949174978194719741946074baa1b47194b7324091b460946074ba97b8738560b24091b690b4609460815360b2b7327532409191b0b6909460b72071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_10_gram228_checked : box21995_10_gram228.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram227_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram228_run (by decide +kernel)

private def box21995_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram227_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97a4a194a1647491409161b0a690b460946074ba97b860b2b7327132409191b0b690b4909460b72071203210a0b9738598b385b39083b2538053a0b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram229_run0 : Option (Grid 12) := box21995_10_gram229_run0Rows.map Grid.ofRows
private theorem box21995_10_gram229_run0_eq : (box21995_10_gram227_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97a4a194a1647491409161b0a690b460946074ba97b860b2b7327132409191b0b690b4909460b72071203210a0b9738598b385b39083b2538053a0b260b275327032b351b251b051325021505310)) = box21995_10_gram229_run0 := by decide +kernel

private def box21995_10_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram229_run0.bind (run row21995Orientation.signs 11 0x9741946074ba71ba97a4a194a1647491409161b0a690))).map Grid.toRows)
private def box21995_10_gram229_run32 : Option (Grid 12) := box21995_10_gram229_run32Rows.map Grid.ofRows
private theorem box21995_10_gram229_run32_eq : (box21995_10_gram229_run0.bind (run row21995Orientation.signs 11 0x9741946074ba71ba97a4a194a1647491409161b0a690)) = box21995_10_gram229_run32 := by decide +kernel

private theorem box21995_10_gram229_run : box21995_10_gram227_right.bind (run row21995Orientation.signs 43 0x9741946074ba71ba97a4a194a1647491409161b0a690b460946074ba97b860b2b7327132409191b0b690b4909460b72071203210a0b9738598b385b39083b2538053a0b260b275327032b351b251b051325021505310) = box21995_10_gram229_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x9741946074ba71ba97a4a194a1647491409161b0a690b460946074ba97b860b2b7327132409191b0b690b4909460b72071203210a0b9738598b385b39083b2538053a0b260b275327032b351b251b051325021505310 box21995_10_gram229_run0_eq (box21995_10_gram229_run32_eq)

def box21995_10_gram229 : Tree 12 := .close 43 0x9741946074ba71ba97a4a194a1647491409161b0a690b460946074ba97b860b2b7327132409191b0b690b4909460b72071203210a0b9738598b385b39083b2538053a0b260b275327032b351b251b051325021505310
private theorem box21995_10_gram229_checked : box21995_10_gram229.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram227_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram229_run (by decide +kernel)

def box21995_10_gram227 : Tree 12 := .split 12 0xb69060b2b69060b2b69060b2b69080b3b253b351b251b051 0 5 (202479848235281) box21995_10_gram228 box21995_10_gram229
private theorem box21995_10_gram227_checked : box21995_10_gram227.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram221_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram227_run box21995_10_gram227_left_eq box21995_10_gram227_right_eq box21995_10_gram228_checked box21995_10_gram229_checked

def box21995_10_gram221 : Tree 12 := .split 6 0x738590838053325021505310 1 11 (120625149446872) box21995_10_gram222 box21995_10_gram227
private theorem box21995_10_gram221_checked : box21995_10_gram221.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram213_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram221_run box21995_10_gram221_left_eq box21995_10_gram221_right_eq box21995_10_gram222_checked box21995_10_gram227_checked

def box21995_10_gram213 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram214 box21995_10_gram221
theorem box21995_10_gram213_checked : box21995_10_gram213.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram212_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram213_run box21995_10_gram213_left_eq box21995_10_gram213_right_eq box21995_10_gram214_checked box21995_10_gram221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
