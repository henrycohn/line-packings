module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds

/-! # Gram checks for row 22706 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram27_left.bind (run row22706Orientation.signs 27 0x605265403210649021303210b083805375328571213032102130321071a4a754a7537532a3517351a051805140518531325021505310))).map Grid.toRows)
private def box22706_11_gram28_run0 : Option (Grid 12) := box22706_11_gram28_run0Rows.map Grid.ofRows
private theorem box22706_11_gram28_run0_eq : (box22706_11_gram27_left.bind (run row22706Orientation.signs 27 0x605265403210649021303210b083805375328571213032102130321071a4a754a7537532a3517351a051805140518531325021505310)) = box22706_11_gram28_run0 := by decide +kernel

private theorem box22706_11_gram28_run : box22706_11_gram27_left.bind (run row22706Orientation.signs 27 0x605265403210649021303210b083805375328571213032102130321071a4a754a7537532a3517351a051805140518531325021505310) = box22706_11_gram28_run0 :=
  box22706_11_gram28_run0_eq

private def box22706_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram28_run0 0 0 4 5 (105065011141223) false).map Grid.toRows)
private def box22706_11_gram28_left : Option (Grid 12) := box22706_11_gram28_leftRows.map Grid.ofRows
private theorem box22706_11_gram28_left_eq : splitChild? row22706Orientation.signs box22706_11_gram28_run0 0 0 4 5 (105065011141223) false = box22706_11_gram28_left := by decide +kernel

private def box22706_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram28_run0 0 0 4 5 (105065011141223) true).map Grid.toRows)
private def box22706_11_gram28_right : Option (Grid 12) := box22706_11_gram28_rightRows.map Grid.ofRows
private theorem box22706_11_gram28_right_eq : splitChild? row22706Orientation.signs box22706_11_gram28_run0 0 0 4 5 (105065011141223) true = box22706_11_gram28_right := by decide +kernel

private def box22706_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram28_left.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a064906540b296b0646052b9a0b4a0b064b083b3a2b4a0b2a6b083b3a292a0a940a6406540b2a6a253a051a3416490b460a64071a4a754a154a0546052435140516540))).map Grid.toRows)
private def box22706_11_gram29_run0 : Option (Grid 12) := box22706_11_gram29_run0Rows.map Grid.ofRows
private theorem box22706_11_gram29_run0_eq : (box22706_11_gram28_left.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a064906540b296b0646052b9a0b4a0b064b083b3a2b4a0b2a6b083b3a292a0a940a6406540b2a6a253a051a3416490b460a64071a4a754a154a0546052435140516540)) = box22706_11_gram29_run0 := by decide +kernel

private def box22706_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram29_run0.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a06490))).map Grid.toRows)
private def box22706_11_gram29_run32 : Option (Grid 12) := box22706_11_gram29_run32Rows.map Grid.ofRows
private theorem box22706_11_gram29_run32_eq : (box22706_11_gram29_run0.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a06490)) = box22706_11_gram29_run32 := by decide +kernel

private def box22706_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram29_run32.bind (run row22706Orientation.signs 16 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2))).map Grid.toRows)
private def box22706_11_gram29_run64 : Option (Grid 12) := box22706_11_gram29_run64Rows.map Grid.ofRows
private theorem box22706_11_gram29_run64_eq : (box22706_11_gram29_run32.bind (run row22706Orientation.signs 16 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2)) = box22706_11_gram29_run64 := by decide +kernel

private theorem box22706_11_gram29_run : box22706_11_gram28_left.bind (run row22706Orientation.signs 80 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a064906540b296b0646052b9a0b4a0b064b083b3a2b4a0b2a6b083b3a292a0a940a6406540b2a6a253a051a3416490b460a64071a4a754a154a0546052435140516540) = box22706_11_gram29_run64 :=
  run_from_eq row22706Orientation.signs 32 48 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a064906540b296b0646052b9a0b4a0b064b083b3a2b4a0b2a6b083b3a292a0a940a6406540b2a6a253a051a3416490b460a64071a4a754a154a0546052435140516540 box22706_11_gram29_run0_eq (run_from_eq row22706Orientation.signs 32 16 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a06490 box22706_11_gram29_run32_eq (box22706_11_gram29_run64_eq))

private def box22706_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram29_run64 0 0 0 5 (181035074650265) false).map Grid.toRows)
private def box22706_11_gram29_left : Option (Grid 12) := box22706_11_gram29_leftRows.map Grid.ofRows
private theorem box22706_11_gram29_left_eq : splitChild? row22706Orientation.signs box22706_11_gram29_run64 0 0 0 5 (181035074650265) false = box22706_11_gram29_left := by decide +kernel

private def box22706_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram29_run64 0 0 0 5 (181035074650265) true).map Grid.toRows)
private def box22706_11_gram29_right : Option (Grid 12) := box22706_11_gram29_rightRows.map Grid.ofRows
private theorem box22706_11_gram29_right_eq : splitChild? row22706Orientation.signs box22706_11_gram29_run64 0 0 0 5 (181035074650265) true = box22706_11_gram29_right := by decide +kernel

private def box22706_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram29_left.bind (run row22706Orientation.signs 32 0xb09898b585b480b4b564b06490a39853b5a29562a341b9a0b4a092a06490b960b460a940b540954090a3b0838453a253b3a26052a3514351a05140518531325065405310))).map Grid.toRows)
private def box22706_11_gram30_run0 : Option (Grid 12) := box22706_11_gram30_run0Rows.map Grid.ofRows
private theorem box22706_11_gram30_run0_eq : (box22706_11_gram29_left.bind (run row22706Orientation.signs 32 0xb09898b585b480b4b564b06490a39853b5a29562a341b9a0b4a092a06490b960b460a940b540954090a3b0838453a253b3a26052a3514351a05140518531325065405310)) = box22706_11_gram30_run0 := by decide +kernel

private def box22706_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram30_run0.bind (run row22706Orientation.signs 2 0xb09898b5))).map Grid.toRows)
private def box22706_11_gram30_run32 : Option (Grid 12) := box22706_11_gram30_run32Rows.map Grid.ofRows
private theorem box22706_11_gram30_run32_eq : (box22706_11_gram30_run0.bind (run row22706Orientation.signs 2 0xb09898b5)) = box22706_11_gram30_run32 := by decide +kernel

private theorem box22706_11_gram30_run : box22706_11_gram29_left.bind (run row22706Orientation.signs 34 0xb09898b585b480b4b564b06490a39853b5a29562a341b9a0b4a092a06490b960b460a940b540954090a3b0838453a253b3a26052a3514351a05140518531325065405310) = box22706_11_gram30_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0xb09898b585b480b4b564b06490a39853b5a29562a341b9a0b4a092a06490b960b460a940b540954090a3b0838453a253b3a26052a3514351a05140518531325065405310 box22706_11_gram30_run0_eq (box22706_11_gram30_run32_eq)

def box22706_11_gram30 : Tree 12 := .close 34 0xb09898b585b480b4b564b06490a39853b5a29562a341b9a0b4a092a06490b960b460a940b540954090a3b0838453a253b3a26052a3514351a05140518531325065405310
private theorem box22706_11_gram30_checked : box22706_11_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram30_run (by decide +kernel)

private def box22706_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram29_right.bind (run row22706Orientation.signs 32 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253b3a2b1a260527532a34164b0b4a06490b940a94065403210b296b06492a3b083a253b3a260528271a35173514351a05140518531b4a032502150b94065405310))).map Grid.toRows)
private def box22706_11_gram31_run0 : Option (Grid 12) := box22706_11_gram31_run0Rows.map Grid.ofRows
private theorem box22706_11_gram31_run0_eq : (box22706_11_gram29_right.bind (run row22706Orientation.signs 32 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253b3a2b1a260527532a34164b0b4a06490b940a94065403210b296b06492a3b083a253b3a260528271a35173514351a05140518531b4a032502150b94065405310)) = box22706_11_gram31_run0 := by decide +kernel

private def box22706_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram31_run0.bind (run row22706Orientation.signs 30 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253))).map Grid.toRows)
private def box22706_11_gram31_run32 : Option (Grid 12) := box22706_11_gram31_run32Rows.map Grid.ofRows
private theorem box22706_11_gram31_run32_eq : (box22706_11_gram31_run0.bind (run row22706Orientation.signs 30 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253)) = box22706_11_gram31_run32 := by decide +kernel

private theorem box22706_11_gram31_run : box22706_11_gram29_right.bind (run row22706Orientation.signs 62 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253b3a2b1a260527532a34164b0b4a06490b940a94065403210b296b06492a3b083a253b3a260528271a35173514351a05140518531b4a032502150b94065405310) = box22706_11_gram31_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253b3a2b1a260527532a34164b0b4a06490b940a94065403210b296b06492a3b083a253b3a260528271a35173514351a05140518531b4a032502150b94065405310 box22706_11_gram31_run0_eq (box22706_11_gram31_run32_eq)

def box22706_11_gram31 : Tree 12 := .close 62 0x718373b281b2b182b17282b1b781b27132b8b296b1a5b5a4b57492a3b3a2b172b73282b1b781b4a0b460b940a940b2967385b06492a390a3b083a253b3a2b1a260527532a34164b0b4a06490b940a94065403210b296b06492a3b083a253b3a260528271a35173514351a05140518531b4a032502150b94065405310
private theorem box22706_11_gram31_checked : box22706_11_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box22706_11_gram31_run (by decide +kernel)

def box22706_11_gram29 : Tree 12 := .split 80 0xb296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b9a0b4a064906540b296b0646052b9a0b4a0b064b083b3a2b4a0b2a6b083b3a292a0a940a6406540b2a6a253a051a3416490b460a64071a4a754a154a0546052435140516540 0 5 (181035074650265) box22706_11_gram30 box22706_11_gram31
private theorem box22706_11_gram29_checked : box22706_11_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram29_run box22706_11_gram29_left_eq box22706_11_gram29_right_eq box22706_11_gram30_checked box22706_11_gram31_checked

private def box22706_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram28_right.bind (run row22706Orientation.signs 32 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b264b064b4a06490b083b3a292a042a0a940b2a6a2536352a051a341a64071a4a754a154a054425343514051))).map Grid.toRows)
private def box22706_11_gram32_run0 : Option (Grid 12) := box22706_11_gram32_run0Rows.map Grid.ofRows
private theorem box22706_11_gram32_run0_eq : (box22706_11_gram28_right.bind (run row22706Orientation.signs 32 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b264b064b4a06490b083b3a292a042a0a940b2a6a2536352a051a341a64071a4a754a154a054425343514051)) = box22706_11_gram32_run0 := by decide +kernel

private def box22706_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram32_run0.bind (run row22706Orientation.signs 32 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064))).map Grid.toRows)
private def box22706_11_gram32_run32 : Option (Grid 12) := box22706_11_gram32_run32Rows.map Grid.ofRows
private theorem box22706_11_gram32_run32_eq : (box22706_11_gram32_run0.bind (run row22706Orientation.signs 32 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064)) = box22706_11_gram32_run32 := by decide +kernel

private def box22706_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram32_run32.bind (run row22706Orientation.signs 10 0xb296b064b083b1a2b4a064a0b460b940b396b296))).map Grid.toRows)
private def box22706_11_gram32_run64 : Option (Grid 12) := box22706_11_gram32_run64Rows.map Grid.ofRows
private theorem box22706_11_gram32_run64_eq : (box22706_11_gram32_run32.bind (run row22706Orientation.signs 10 0xb296b064b083b1a2b4a064a0b460b940b396b296)) = box22706_11_gram32_run64 := by decide +kernel

private theorem box22706_11_gram32_run : box22706_11_gram28_right.bind (run row22706Orientation.signs 74 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b264b064b4a06490b083b3a292a042a0a940b2a6a2536352a051a341a64071a4a754a154a054425343514051) = box22706_11_gram32_run64 :=
  run_from_eq row22706Orientation.signs 32 42 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b264b064b4a06490b083b3a292a042a0a940b2a6a2536352a051a341a64071a4a754a154a054425343514051 box22706_11_gram32_run0_eq (run_from_eq row22706Orientation.signs 32 10 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064 box22706_11_gram32_run32_eq (box22706_11_gram32_run64_eq))

private def box22706_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram32_run64 0 0 0 5 (181035074650265) false).map Grid.toRows)
private def box22706_11_gram32_left : Option (Grid 12) := box22706_11_gram32_leftRows.map Grid.ofRows
private theorem box22706_11_gram32_left_eq : splitChild? row22706Orientation.signs box22706_11_gram32_run64 0 0 0 5 (181035074650265) false = box22706_11_gram32_left := by decide +kernel

private def box22706_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram32_run64 0 0 0 5 (181035074650265) true).map Grid.toRows)
private def box22706_11_gram32_right : Option (Grid 12) := box22706_11_gram32_rightRows.map Grid.ofRows
private theorem box22706_11_gram32_right_eq : splitChild? row22706Orientation.signs box22706_11_gram32_run64 0 0 0 5 (181035074650265) true = box22706_11_gram32_right := by decide +kernel

private def box22706_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram32_left.bind (run row22706Orientation.signs 32 0xb064b083b372607276b1b78164b0b4a064903210a0b690b6b1a561a5738570a4a754b083b3a2b1a2605276427532a3517351a0514051425032502150a640b540654085305310))).map Grid.toRows)
private def box22706_11_gram33_run0 : Option (Grid 12) := box22706_11_gram33_run0Rows.map Grid.ofRows
private theorem box22706_11_gram33_run0_eq : (box22706_11_gram32_left.bind (run row22706Orientation.signs 32 0xb064b083b372607276b1b78164b0b4a064903210a0b690b6b1a561a5738570a4a754b083b3a2b1a2605276427532a3517351a0514051425032502150a640b540654085305310)) = box22706_11_gram33_run0 := by decide +kernel

private def box22706_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram33_run0.bind (run row22706Orientation.signs 3 0xb064b083b372))).map Grid.toRows)
private def box22706_11_gram33_run32 : Option (Grid 12) := box22706_11_gram33_run32Rows.map Grid.ofRows
private theorem box22706_11_gram33_run32_eq : (box22706_11_gram33_run0.bind (run row22706Orientation.signs 3 0xb064b083b372)) = box22706_11_gram33_run32 := by decide +kernel

private theorem box22706_11_gram33_run : box22706_11_gram32_left.bind (run row22706Orientation.signs 35 0xb064b083b372607276b1b78164b0b4a064903210a0b690b6b1a561a5738570a4a754b083b3a2b1a2605276427532a3517351a0514051425032502150a640b540654085305310) = box22706_11_gram33_run32 :=
  run_from_eq row22706Orientation.signs 32 3 0xb064b083b372607276b1b78164b0b4a064903210a0b690b6b1a561a5738570a4a754b083b3a2b1a2605276427532a3517351a0514051425032502150a640b540654085305310 box22706_11_gram33_run0_eq (box22706_11_gram33_run32_eq)

def box22706_11_gram33 : Tree 12 := .close 35 0xb064b083b372607276b1b78164b0b4a064903210a0b690b6b1a561a5738570a4a754b083b3a2b1a2605276427532a3517351a0514051425032502150a640b540654085305310
private theorem box22706_11_gram33_checked : box22706_11_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram33_run (by decide +kernel)

private def box22706_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram32_right.bind (run row22706Orientation.signs 32 0x21b881b7b187b296b7a4a75481b2b182b172753282b1b781b271827192a0b460b9403210b296b1a560b471a4a754b083a253b3a2b1727532b781a3517351a051405132502150b940b5405310))).map Grid.toRows)
private def box22706_11_gram34_run0 : Option (Grid 12) := box22706_11_gram34_run0Rows.map Grid.ofRows
private theorem box22706_11_gram34_run0_eq : (box22706_11_gram32_right.bind (run row22706Orientation.signs 32 0x21b881b7b187b296b7a4a75481b2b182b172753282b1b781b271827192a0b460b9403210b296b1a560b471a4a754b083a253b3a2b1727532b781a3517351a051405132502150b940b5405310)) = box22706_11_gram34_run0 := by decide +kernel

private def box22706_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram34_run0.bind (run row22706Orientation.signs 6 0x21b881b7b187b296b7a4a754))).map Grid.toRows)
private def box22706_11_gram34_run32 : Option (Grid 12) := box22706_11_gram34_run32Rows.map Grid.ofRows
private theorem box22706_11_gram34_run32_eq : (box22706_11_gram34_run0.bind (run row22706Orientation.signs 6 0x21b881b7b187b296b7a4a754)) = box22706_11_gram34_run32 := by decide +kernel

private theorem box22706_11_gram34_run : box22706_11_gram32_right.bind (run row22706Orientation.signs 38 0x21b881b7b187b296b7a4a75481b2b182b172753282b1b781b271827192a0b460b9403210b296b1a560b471a4a754b083a253b3a2b1727532b781a3517351a051405132502150b940b5405310) = box22706_11_gram34_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0x21b881b7b187b296b7a4a75481b2b182b172753282b1b781b271827192a0b460b9403210b296b1a560b471a4a754b083a253b3a2b1727532b781a3517351a051405132502150b940b5405310 box22706_11_gram34_run0_eq (box22706_11_gram34_run32_eq)

def box22706_11_gram34 : Tree 12 := .close 38 0x21b881b7b187b296b7a4a75481b2b182b172753282b1b781b271827192a0b460b9403210b296b1a560b471a4a754b083a253b3a2b1727532b781a3517351a051405132502150b940b5405310
private theorem box22706_11_gram34_checked : box22706_11_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box22706_11_gram34_run (by decide +kernel)

def box22706_11_gram32 : Tree 12 := .split 74 0xb296b064b083b1a2b4a064a0b460b940b396b296b1a5b064b083a6b064b0b4a0b940b396b064b083b4a0b940b396b064b083b4a0b940b396b064b083b3a264b0b4a0b940b296b064b083b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b264b064b4a06490b083b3a292a042a0a940b2a6a2536352a051a341a64071a4a754a154a054425343514051 0 5 (181035074650265) box22706_11_gram33 box22706_11_gram34
private theorem box22706_11_gram32_checked : box22706_11_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram32_run box22706_11_gram32_left_eq box22706_11_gram32_right_eq box22706_11_gram33_checked box22706_11_gram34_checked

def box22706_11_gram28 : Tree 12 := .split 27 0x605265403210649021303210b083805375328571213032102130321071a4a754a7537532a3517351a051805140518531325021505310 4 5 (105065011141223) box22706_11_gram29 box22706_11_gram32
theorem box22706_11_gram28_checked : box22706_11_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram28_run box22706_11_gram28_left_eq box22706_11_gram28_right_eq box22706_11_gram29_checked box22706_11_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
