module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_14_gram61_run : box22839_14_gram60_left.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram60_left :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram60_left

private def box22839_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram60_left 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram61_left : Option (Grid 12) := box22839_14_gram61_leftRows.map Grid.ofRows
private theorem box22839_14_gram61_left_eq : splitChild? row22839Orientation.signs box22839_14_gram60_left 0 0 0 5 (201780181939121) false = box22839_14_gram61_left := by decide +kernel

private def box22839_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram60_left 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram61_right : Option (Grid 12) := box22839_14_gram61_rightRows.map Grid.ofRows
private theorem box22839_14_gram61_right_eq : splitChild? row22839Orientation.signs box22839_14_gram60_left 0 0 0 5 (201780181939121) true = box22839_14_gram61_right := by decide +kernel

private def box22839_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram61_left.bind (run row22839Orientation.signs 24 0xb043b354b4608053b0437532857164903210a587b3547154a74360527532735143518051405185313250215065405310))).map Grid.toRows)
private def box22839_14_gram62_run0 : Option (Grid 12) := box22839_14_gram62_run0Rows.map Grid.ofRows
private theorem box22839_14_gram62_run0_eq : (box22839_14_gram61_left.bind (run row22839Orientation.signs 24 0xb043b354b4608053b0437532857164903210a587b3547154a74360527532735143518051405185313250215065405310)) = box22839_14_gram62_run0 := by decide +kernel

private theorem box22839_14_gram62_run : box22839_14_gram61_left.bind (run row22839Orientation.signs 24 0xb043b354b4608053b0437532857164903210a587b3547154a74360527532735143518051405185313250215065405310) = box22839_14_gram62_run0 :=
  box22839_14_gram62_run0_eq

private def box22839_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram62_run0 0 0 4 5 (116260228040243) false).map Grid.toRows)
private def box22839_14_gram62_left : Option (Grid 12) := box22839_14_gram62_leftRows.map Grid.ofRows
private theorem box22839_14_gram62_left_eq : splitChild? row22839Orientation.signs box22839_14_gram62_run0 0 0 4 5 (116260228040243) false = box22839_14_gram62_left := by decide +kernel

private def box22839_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram62_run0 0 0 4 5 (116260228040243) true).map Grid.toRows)
private def box22839_14_gram62_right : Option (Grid 12) := box22839_14_gram62_rightRows.map Grid.ofRows
private theorem box22839_14_gram62_right_eq : splitChild? row22839Orientation.signs box22839_14_gram62_run0 0 0 4 5 (116260228040243) true = box22839_14_gram62_right := by decide +kernel

private def box22839_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram62_left.bind (run row22839Orientation.signs 32 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b46084bab895b054b4a0b960b460b054a054b460b095a974a574a754b0549853b04385719540b9a6a6b5b4958475a5749754b3547154a74343514051b46095406540))).map Grid.toRows)
private def box22839_14_gram63_run0 : Option (Grid 12) := box22839_14_gram63_run0Rows.map Grid.ofRows
private theorem box22839_14_gram63_run0_eq : (box22839_14_gram62_left.bind (run row22839Orientation.signs 32 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b46084bab895b054b4a0b960b460b054a054b460b095a974a574a754b0549853b04385719540b9a6a6b5b4958475a5749754b3547154a74343514051b46095406540)) = box22839_14_gram63_run0 := by decide +kernel

private def box22839_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram63_run0.bind (run row22839Orientation.signs 24 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b460))).map Grid.toRows)
private def box22839_14_gram63_run32 : Option (Grid 12) := box22839_14_gram63_run32Rows.map Grid.ofRows
private theorem box22839_14_gram63_run32_eq : (box22839_14_gram63_run0.bind (run row22839Orientation.signs 24 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b460)) = box22839_14_gram63_run32 := by decide +kernel

private theorem box22839_14_gram63_run : box22839_14_gram62_left.bind (run row22839Orientation.signs 56 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b46084bab895b054b4a0b960b460b054a054b460b095a974a574a754b0549853b04385719540b9a6a6b5b4958475a5749754b3547154a74343514051b46095406540) = box22839_14_gram63_run32 :=
  run_from_eq row22839Orientation.signs 32 24 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b46084bab895b054b4a0b960b460b054a054b460b095a974a574a754b0549853b04385719540b9a6a6b5b4958475a5749754b3547154a74343514051b46095406540 box22839_14_gram63_run0_eq (box22839_14_gram63_run32_eq)

def box22839_14_gram63 : Tree 12 := .close 56 0x80434381803184ba81ba8475b175b8a4b7a4b854a1548541b4a0b46084baa5b9a5b4b8a4b854b154b054b4a0b960b46084bab895b054b4a0b960b460b054a054b460b095a974a574a754b0549853b04385719540b9a6a6b5b4958475a5749754b3547154a74343514051b46095406540
private theorem box22839_14_gram63_checked : box22839_14_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram63_run (by decide +kernel)

private def box22839_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram62_right.bind (run row22839Orientation.signs 32 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784a574b054a054b46084bab895a784a574b054b960b4608430a784b05498538053b04385719541649095408430b9a6b4958475b354715491439043435140519540))).map Grid.toRows)
private def box22839_14_gram64_run0 : Option (Grid 12) := box22839_14_gram64_run0Rows.map Grid.ofRows
private theorem box22839_14_gram64_run0_eq : (box22839_14_gram62_right.bind (run row22839Orientation.signs 32 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784a574b054a054b46084bab895a784a574b054b960b4608430a784b05498538053b04385719541649095408430b9a6b4958475b354715491439043435140519540)) = box22839_14_gram64_run0 := by decide +kernel

private def box22839_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram64_run0.bind (run row22839Orientation.signs 28 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784))).map Grid.toRows)
private def box22839_14_gram64_run32 : Option (Grid 12) := box22839_14_gram64_run32Rows.map Grid.ofRows
private theorem box22839_14_gram64_run32_eq : (box22839_14_gram64_run0.bind (run row22839Orientation.signs 28 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784)) = box22839_14_gram64_run32 := by decide +kernel

private theorem box22839_14_gram64_run : box22839_14_gram62_right.bind (run row22839Orientation.signs 60 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784a574b054a054b46084bab895a784a574b054b960b4608430a784b05498538053b04385719541649095408430b9a6b4958475b354715491439043435140519540) = box22839_14_gram64_run32 :=
  run_from_eq row22839Orientation.signs 32 28 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784a574b054a054b46084bab895a784a574b054b960b4608430a784b05498538053b04385719541649095408430b9a6b4958475b354715491439043435140519540 box22839_14_gram64_run0_eq (box22839_14_gram64_run32_eq)

def box22839_14_gram64 : Tree 12 := .close 60 0x804384bab8a4b85480538541b4a0b46084bab8a48574b854b054b4a0b46084bab895b054a054b4a0b960b460a574b054a054b4a0b460a784a574b054a054b46084bab895a784a574b054b960b4608430a784b05498538053b04385719541649095408430b9a6b4958475b354715491439043435140519540
private theorem box22839_14_gram64_checked : box22839_14_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram64_run (by decide +kernel)

def box22839_14_gram62 : Tree 12 := .split 24 0xb043b354b4608053b0437532857164903210a587b3547154a74360527532735143518051405185313250215065405310 4 5 (116260228040243) box22839_14_gram63 box22839_14_gram64
private theorem box22839_14_gram62_checked : box22839_14_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram62_run box22839_14_gram62_left_eq box22839_14_gram62_right_eq box22839_14_gram63_checked box22839_14_gram64_checked

private def box22839_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram61_right.bind (run row22839Orientation.signs 9 0xb35475323210b9a6b4959543435121505310))).map Grid.toRows)
private def box22839_14_gram65_run0 : Option (Grid 12) := box22839_14_gram65_run0Rows.map Grid.ofRows
private theorem box22839_14_gram65_run0_eq : (box22839_14_gram61_right.bind (run row22839Orientation.signs 9 0xb35475323210b9a6b4959543435121505310)) = box22839_14_gram65_run0 := by decide +kernel

private theorem box22839_14_gram65_run : box22839_14_gram61_right.bind (run row22839Orientation.signs 9 0xb35475323210b9a6b4959543435121505310) = box22839_14_gram65_run0 :=
  box22839_14_gram65_run0_eq

private def box22839_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram65_run0 0 0 4 5 (116260228040243) false).map Grid.toRows)
private def box22839_14_gram65_left : Option (Grid 12) := box22839_14_gram65_leftRows.map Grid.ofRows
private theorem box22839_14_gram65_left_eq : splitChild? row22839Orientation.signs box22839_14_gram65_run0 0 0 4 5 (116260228040243) false = box22839_14_gram65_left := by decide +kernel

private def box22839_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram65_run0 0 0 4 5 (116260228040243) true).map Grid.toRows)
private def box22839_14_gram65_right : Option (Grid 12) := box22839_14_gram65_rightRows.map Grid.ofRows
private theorem box22839_14_gram65_right_eq : splitChild? row22839Orientation.signs box22839_14_gram65_run0 0 0 4 5 (116260228040243) true = box22839_14_gram65_right := by decide +kernel

private def box22839_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram65_left.bind (run row22839Orientation.signs 28 0xb960b460a574b054a784b46084baa587b054b460b895b0959853857195416490b960b09584757154b054a74395439143b043904343514051))).map Grid.toRows)
private def box22839_14_gram66_run0 : Option (Grid 12) := box22839_14_gram66_run0Rows.map Grid.ofRows
private theorem box22839_14_gram66_run0_eq : (box22839_14_gram65_left.bind (run row22839Orientation.signs 28 0xb960b460a574b054a784b46084baa587b054b460b895b0959853857195416490b960b09584757154b054a74395439143b043904343514051)) = box22839_14_gram66_run0 := by decide +kernel

private theorem box22839_14_gram66_run : box22839_14_gram65_left.bind (run row22839Orientation.signs 28 0xb960b460a574b054a784b46084baa587b054b460b895b0959853857195416490b960b09584757154b054a74395439143b043904343514051) = box22839_14_gram66_run0 :=
  box22839_14_gram66_run0_eq

private def box22839_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram66_run0 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22839_14_gram66_left : Option (Grid 12) := box22839_14_gram66_leftRows.map Grid.ofRows
private theorem box22839_14_gram66_left_eq : splitChild? row22839Orientation.signs box22839_14_gram66_run0 0 0 0 5 (205554801840813) false = box22839_14_gram66_left := by decide +kernel

private def box22839_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram66_run0 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22839_14_gram66_right : Option (Grid 12) := box22839_14_gram66_rightRows.map Grid.ofRows
private theorem box22839_14_gram66_right_eq : splitChild? row22839Orientation.signs box22839_14_gram66_run0 0 0 0 5 (205554801840813) true = box22839_14_gram66_right := by decide +kernel

private def box22839_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram66_left.bind (run row22839Orientation.signs 32 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053853275327321b4a06490b960b4609540321084bab895b0958475a574b054a0549853954390436052853275328032827173514351405185313250215065405310))).map Grid.toRows)
private def box22839_14_gram67_run0 : Option (Grid 12) := box22839_14_gram67_run0Rows.map Grid.ofRows
private theorem box22839_14_gram67_run0_eq : (box22839_14_gram66_left.bind (run row22839Orientation.signs 32 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053853275327321b4a06490b960b4609540321084bab895b0958475a574b054a0549853954390436052853275328032827173514351405185313250215065405310)) = box22839_14_gram67_run0 := by decide +kernel

private def box22839_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram67_run0.bind (run row22839Orientation.signs 24 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053))).map Grid.toRows)
private def box22839_14_gram67_run32 : Option (Grid 12) := box22839_14_gram67_run32Rows.map Grid.ofRows
private theorem box22839_14_gram67_run32_eq : (box22839_14_gram67_run0.bind (run row22839Orientation.signs 24 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053)) = box22839_14_gram67_run32 := by decide +kernel

private theorem box22839_14_gram67_run : box22839_14_gram66_left.bind (run row22839Orientation.signs 56 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053853275327321b4a06490b960b4609540321084bab895b0958475a574b054a0549853954390436052853275328032827173514351405185313250215065405310) = box22839_14_gram67_run32 :=
  run_from_eq row22839Orientation.signs 32 24 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053853275327321b4a06490b960b4609540321084bab895b0958475a574b054a0549853954390436052853275328032827173514351405185313250215065405310 box22839_14_gram67_run0_eq (box22839_14_gram67_run32_eq)

def box22839_14_gram67 : Tree 12 := .close 56 0xa85484538543854185ba84baa5b9a5b4b8a4a974b854b4a0b960b460843084bab895a784a5749754b054a05498538053853275327321b4a06490b960b4609540321084bab895b0958475a574b054a0549853954390436052853275328032827173514351405185313250215065405310
private theorem box22839_14_gram67_checked : box22839_14_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram67_run (by decide +kernel)

private def box22839_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram66_right.bind (run row22839Orientation.signs 32 0x854385ba84baa5b9a5b4b8a4a974b8549754b4a0b960b46084bab895b8a4a784b054b4a06490b960b46084bab895b095b054a05498538453954390438532827143514051325021505310))).map Grid.toRows)
private def box22839_14_gram68_run0 : Option (Grid 12) := box22839_14_gram68_run0Rows.map Grid.ofRows
private theorem box22839_14_gram68_run0_eq : (box22839_14_gram66_right.bind (run row22839Orientation.signs 32 0x854385ba84baa5b9a5b4b8a4a974b8549754b4a0b960b46084bab895b8a4a784b054b4a06490b960b46084bab895b095b054a05498538453954390438532827143514051325021505310)) = box22839_14_gram68_run0 := by decide +kernel

private def box22839_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram68_run0.bind (run row22839Orientation.signs 5 0x854385ba84baa5b9a5b4))).map Grid.toRows)
private def box22839_14_gram68_run32 : Option (Grid 12) := box22839_14_gram68_run32Rows.map Grid.ofRows
private theorem box22839_14_gram68_run32_eq : (box22839_14_gram68_run0.bind (run row22839Orientation.signs 5 0x854385ba84baa5b9a5b4)) = box22839_14_gram68_run32 := by decide +kernel

private theorem box22839_14_gram68_run : box22839_14_gram66_right.bind (run row22839Orientation.signs 37 0x854385ba84baa5b9a5b4b8a4a974b8549754b4a0b960b46084bab895b8a4a784b054b4a06490b960b46084bab895b095b054a05498538453954390438532827143514051325021505310) = box22839_14_gram68_run32 :=
  run_from_eq row22839Orientation.signs 32 5 0x854385ba84baa5b9a5b4b8a4a974b8549754b4a0b960b46084bab895b8a4a784b054b4a06490b960b46084bab895b095b054a05498538453954390438532827143514051325021505310 box22839_14_gram68_run0_eq (box22839_14_gram68_run32_eq)

def box22839_14_gram68 : Tree 12 := .close 37 0x854385ba84baa5b9a5b4b8a4a974b8549754b4a0b960b46084bab895b8a4a784b054b4a06490b960b46084bab895b095b054a05498538453954390438532827143514051325021505310
private theorem box22839_14_gram68_checked : box22839_14_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram68_run (by decide +kernel)

def box22839_14_gram66 : Tree 12 := .split 28 0xb960b460a574b054a784b46084baa587b054b460b895b0959853857195416490b960b09584757154b054a74395439143b043904343514051 0 5 (205554801840813) box22839_14_gram67 box22839_14_gram68
private theorem box22839_14_gram66_checked : box22839_14_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram66_run box22839_14_gram66_left_eq box22839_14_gram66_right_eq box22839_14_gram67_checked box22839_14_gram68_checked

private def box22839_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram65_right.bind (run row22839Orientation.signs 23 0xb960a574b054b460a587b095a78484bab895b960b460b054985385716490b46095407154b054b043904343514051))).map Grid.toRows)
private def box22839_14_gram69_run0 : Option (Grid 12) := box22839_14_gram69_run0Rows.map Grid.ofRows
private theorem box22839_14_gram69_run0_eq : (box22839_14_gram65_right.bind (run row22839Orientation.signs 23 0xb960a574b054b460a587b095a78484bab895b960b460b054985385716490b46095407154b054b043904343514051)) = box22839_14_gram69_run0 := by decide +kernel

private theorem box22839_14_gram69_run : box22839_14_gram65_right.bind (run row22839Orientation.signs 23 0xb960a574b054b460a587b095a78484bab895b960b460b054985385716490b46095407154b054b043904343514051) = box22839_14_gram69_run0 :=
  box22839_14_gram69_run0_eq

private def box22839_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram69_run0 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22839_14_gram69_left : Option (Grid 12) := box22839_14_gram69_leftRows.map Grid.ofRows
private theorem box22839_14_gram69_left_eq : splitChild? row22839Orientation.signs box22839_14_gram69_run0 0 0 0 5 (205554801840813) false = box22839_14_gram69_left := by decide +kernel

private def box22839_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram69_run0 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22839_14_gram69_right : Option (Grid 12) := box22839_14_gram69_rightRows.map Grid.ofRows
private theorem box22839_14_gram69_right_eq : splitChild? row22839Orientation.signs box22839_14_gram69_run0 0 0 0 5 (205554801840813) true = box22839_14_gram69_right := by decide +kernel

private def box22839_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram69_left.bind (run row22839Orientation.signs 32 0x804384bab8a4b8548453854184bab895b8a4b4a0b960b460843084bab054985380538532b4a06490b4603210b095a054954390436052803282714351405185312150954065405310))).map Grid.toRows)
private def box22839_14_gram70_run0 : Option (Grid 12) := box22839_14_gram70_run0Rows.map Grid.ofRows
private theorem box22839_14_gram70_run0_eq : (box22839_14_gram69_left.bind (run row22839Orientation.signs 32 0x804384bab8a4b8548453854184bab895b8a4b4a0b960b460843084bab054985380538532b4a06490b4603210b095a054954390436052803282714351405185312150954065405310)) = box22839_14_gram70_run0 := by decide +kernel

private def box22839_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram70_run0.bind (run row22839Orientation.signs 4 0x804384bab8a4b854))).map Grid.toRows)
private def box22839_14_gram70_run32 : Option (Grid 12) := box22839_14_gram70_run32Rows.map Grid.ofRows
private theorem box22839_14_gram70_run32_eq : (box22839_14_gram70_run0.bind (run row22839Orientation.signs 4 0x804384bab8a4b854)) = box22839_14_gram70_run32 := by decide +kernel

private theorem box22839_14_gram70_run : box22839_14_gram69_left.bind (run row22839Orientation.signs 36 0x804384bab8a4b8548453854184bab895b8a4b4a0b960b460843084bab054985380538532b4a06490b4603210b095a054954390436052803282714351405185312150954065405310) = box22839_14_gram70_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x804384bab8a4b8548453854184bab895b8a4b4a0b960b460843084bab054985380538532b4a06490b4603210b095a054954390436052803282714351405185312150954065405310 box22839_14_gram70_run0_eq (box22839_14_gram70_run32_eq)

def box22839_14_gram70 : Tree 12 := .close 36 0x804384bab8a4b8548453854184bab895b8a4b4a0b960b460843084bab054985380538532b4a06490b4603210b095a054954390436052803282714351405185312150954065405310
private theorem box22839_14_gram70_checked : box22839_14_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram70_run (by decide +kernel)

private def box22839_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram69_right.bind (run row22839Orientation.signs 30 0x804384bab8a4b854845380538541b4a084bab89585328271b960b460b054b4a06490b4603210b495b095b054a0549853954390434351405121505310))).map Grid.toRows)
private def box22839_14_gram71_run0 : Option (Grid 12) := box22839_14_gram71_run0Rows.map Grid.ofRows
private theorem box22839_14_gram71_run0_eq : (box22839_14_gram69_right.bind (run row22839Orientation.signs 30 0x804384bab8a4b854845380538541b4a084bab89585328271b960b460b054b4a06490b4603210b495b095b054a0549853954390434351405121505310)) = box22839_14_gram71_run0 := by decide +kernel

private theorem box22839_14_gram71_run : box22839_14_gram69_right.bind (run row22839Orientation.signs 30 0x804384bab8a4b854845380538541b4a084bab89585328271b960b460b054b4a06490b4603210b495b095b054a0549853954390434351405121505310) = box22839_14_gram71_run0 :=
  box22839_14_gram71_run0_eq

def box22839_14_gram71 : Tree 12 := .close 30 0x804384bab8a4b854845380538541b4a084bab89585328271b960b460b054b4a06490b4603210b495b095b054a0549853954390434351405121505310
private theorem box22839_14_gram71_checked : box22839_14_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram71_run (by decide +kernel)

def box22839_14_gram69 : Tree 12 := .split 23 0xb960a574b054b460a587b095a78484bab895b960b460b054985385716490b46095407154b054b043904343514051 0 5 (205554801840813) box22839_14_gram70 box22839_14_gram71
private theorem box22839_14_gram69_checked : box22839_14_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram69_run box22839_14_gram69_left_eq box22839_14_gram69_right_eq box22839_14_gram70_checked box22839_14_gram71_checked

def box22839_14_gram65 : Tree 12 := .split 9 0xb35475323210b9a6b4959543435121505310 4 5 (116260228040243) box22839_14_gram66 box22839_14_gram69
private theorem box22839_14_gram65_checked : box22839_14_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram65_run box22839_14_gram65_left_eq box22839_14_gram65_right_eq box22839_14_gram66_checked box22839_14_gram69_checked

def box22839_14_gram61 : Tree 12 := .split 0 0x0 0 5 (201780181939121) box22839_14_gram62 box22839_14_gram65
theorem box22839_14_gram61_checked : box22839_14_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram61_run box22839_14_gram61_left_eq box22839_14_gram61_right_eq box22839_14_gram62_checked box22839_14_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
