module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_15_gram222_run : box21995_15_gram221_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram221_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram221_left

private def box21995_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram221_left 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box21995_15_gram222_left : Option (Grid 12) := box21995_15_gram222_leftRows.map Grid.ofRows
private theorem box21995_15_gram222_left_eq : splitChild? row21995Orientation.signs box21995_15_gram221_left 0 0 0 5 (193583128298724) false = box21995_15_gram222_left := by decide +kernel

private def box21995_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram221_left 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box21995_15_gram222_right : Option (Grid 12) := box21995_15_gram222_rightRows.map Grid.ofRows
private theorem box21995_15_gram222_right_eq : splitChild? row21995Orientation.signs box21995_15_gram221_left 0 0 0 5 (193583128298724) true = box21995_15_gram222_right := by decide +kernel

private def box21995_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram222_left.bind (run row21995Orientation.signs 15 0xb460b69071203210a3b88253a8b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram223_run0 : Option (Grid 12) := box21995_15_gram223_run0Rows.map Grid.ofRows
private theorem box21995_15_gram223_run0_eq : (box21995_15_gram222_left.bind (run row21995Orientation.signs 15 0xb460b69071203210a3b88253a8b2a0b27032b351b251b051325021505310)) = box21995_15_gram223_run0 := by decide +kernel

private theorem box21995_15_gram223_run : box21995_15_gram222_left.bind (run row21995Orientation.signs 15 0xb460b69071203210a3b88253a8b2a0b27032b351b251b051325021505310) = box21995_15_gram223_run0 :=
  box21995_15_gram223_run0_eq

private def box21995_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram223_run0 0 0 1 11 (77951992372147) false).map Grid.toRows)
private def box21995_15_gram223_left : Option (Grid 12) := box21995_15_gram223_leftRows.map Grid.ofRows
private theorem box21995_15_gram223_left_eq : splitChild? row21995Orientation.signs box21995_15_gram223_run0 0 0 1 11 (77951992372147) false = box21995_15_gram223_left := by decide +kernel

private def box21995_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram223_run0 0 0 1 11 (77951992372147) true).map Grid.toRows)
private def box21995_15_gram223_right : Option (Grid 12) := box21995_15_gram223_rightRows.map Grid.ofRows
private theorem box21995_15_gram223_right_eq : splitChild? row21995Orientation.signs box21995_15_gram223_run0 0 0 1 11 (77951992372147) true = box21995_15_gram223_right := by decide +kernel

private def box21995_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram223_left.bind (run row21995Orientation.signs 32 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7a0b39083a8b174b140b1b4a0b690b4909460a3b8a1b598b3a0b39083b7627652a53240b1b4a0b310a3b8a1b898b3a2b3a0b38053a8b265b240b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram224_run0 : Option (Grid 12) := box21995_15_gram224_run0Rows.map Grid.ofRows
private theorem box21995_15_gram224_run0_eq : (box21995_15_gram223_left.bind (run row21995Orientation.signs 32 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7a0b39083a8b174b140b1b4a0b690b4909460a3b8a1b598b3a0b39083b7627652a53240b1b4a0b310a3b8a1b898b3a2b3a0b38053a8b265b240b1b351b251b051)) = box21995_15_gram224_run0 := by decide +kernel

private def box21995_15_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram224_run0.bind (run row21995Orientation.signs 32 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7))).map Grid.toRows)
private def box21995_15_gram224_run32 : Option (Grid 12) := box21995_15_gram224_run32Rows.map Grid.ofRows
private theorem box21995_15_gram224_run32_eq : (box21995_15_gram224_run0.bind (run row21995Orientation.signs 32 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7)) = box21995_15_gram224_run32 := by decide +kernel

private def box21995_15_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram224_run32.bind (run row21995Orientation.signs 31 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b49283))).map Grid.toRows)
private def box21995_15_gram224_run64 : Option (Grid 12) := box21995_15_gram224_run64Rows.map Grid.ofRows
private theorem box21995_15_gram224_run64_eq : (box21995_15_gram224_run32.bind (run row21995Orientation.signs 31 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b49283)) = box21995_15_gram224_run64 := by decide +kernel

private theorem box21995_15_gram224_run : box21995_15_gram223_left.bind (run row21995Orientation.signs 95 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7a0b39083a8b174b140b1b4a0b690b4909460a3b8a1b598b3a0b39083b7627652a53240b1b4a0b310a3b8a1b898b3a2b3a0b38053a8b265b240b1b351b251b051) = box21995_15_gram224_run64 :=
  run_from_eq row21995Orientation.signs 32 63 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7a0b39083a8b174b140b1b4a0b690b4909460a3b8a1b598b3a0b39083b7627652a53240b1b4a0b310a3b8a1b898b3a2b3a0b38053a8b265b240b1b351b251b051 box21995_15_gram224_run0_eq (run_from_eq row21995Orientation.signs 32 31 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7 box21995_15_gram224_run32_eq (box21995_15_gram224_run64_eq))

def box21995_15_gram224 : Tree 12 := .close 95 0x312032b921b5b2649264b481b341423194b0b4909460b64084ba43b84296815385b184b140b1b481435194b0b690b490946084ba81baa1b8a1b481b492839083a8b184b154b140b1b48194b0b4909460984084baa1b440b1b48194b0b4a0b490946084ba40b194b0b4a0b46084b140b1849191b0b4a0b690b460946084a7a0b39083a8b174b140b1b4a0b690b4909460a3b8a1b598b3a0b39083b7627652a53240b1b4a0b310a3b8a1b898b3a2b3a0b38053a8b265b240b1b351b251b051
private theorem box21995_15_gram224_checked : box21995_15_gram224.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram223_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram224_run (by decide +kernel)

private def box21995_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram223_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b690b460a0b3908340b1b4a0b690a3b898b3a0b39083b310a3b898b38053a8b2b351b251b051))).map Grid.toRows)
private def box21995_15_gram225_run0 : Option (Grid 12) := box21995_15_gram225_run0Rows.map Grid.ofRows
private theorem box21995_15_gram225_run0_eq : (box21995_15_gram223_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b690b460a0b3908340b1b4a0b690a3b898b3a0b39083b310a3b898b38053a8b2b351b251b051)) = box21995_15_gram225_run0 := by decide +kernel

private def box21995_15_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram225_run0.bind (run row21995Orientation.signs 12 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b460))).map Grid.toRows)
private def box21995_15_gram225_run32 : Option (Grid 12) := box21995_15_gram225_run32Rows.map Grid.ofRows
private theorem box21995_15_gram225_run32_eq : (box21995_15_gram225_run0.bind (run row21995Orientation.signs 12 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b460)) = box21995_15_gram225_run32 := by decide +kernel

private theorem box21995_15_gram225_run : box21995_15_gram223_right.bind (run row21995Orientation.signs 44 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b690b460a0b3908340b1b4a0b690a3b898b3a0b39083b310a3b898b38053a8b2b351b251b051) = box21995_15_gram225_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b690b460a0b3908340b1b4a0b690a3b898b3a0b39083b310a3b898b38053a8b2b351b251b051 box21995_15_gram225_run0_eq (box21995_15_gram225_run32_eq)

private def box21995_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram225_run32 0 0 0 5 (190897173406938) false).map Grid.toRows)
private def box21995_15_gram225_left : Option (Grid 12) := box21995_15_gram225_leftRows.map Grid.ofRows
private theorem box21995_15_gram225_left_eq : splitChild? row21995Orientation.signs box21995_15_gram225_run32 0 0 0 5 (190897173406938) false = box21995_15_gram225_left := by decide +kernel

private def box21995_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram225_run32 0 0 0 5 (190897173406938) true).map Grid.toRows)
private def box21995_15_gram225_right : Option (Grid 12) := box21995_15_gram225_rightRows.map Grid.ofRows
private theorem box21995_15_gram225_right_eq : splitChild? row21995Orientation.signs box21995_15_gram225_run32 0 0 0 5 (190897173406938) true = box21995_15_gram225_right := by decide +kernel

private def box21995_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram225_left.bind (run row21995Orientation.signs 31 0xa34242b14321b4a0429640b194b0b4a0b4909460a2b3a0b39283908340b1b4a0b49094603210a3b898b3a0b3908382538053b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram226_run0 : Option (Grid 12) := box21995_15_gram226_run0Rows.map Grid.ofRows
private theorem box21995_15_gram226_run0_eq : (box21995_15_gram225_left.bind (run row21995Orientation.signs 31 0xa34242b14321b4a0429640b194b0b4a0b4909460a2b3a0b39283908340b1b4a0b49094603210a3b898b3a0b3908382538053b351b251b051325021505310)) = box21995_15_gram226_run0 := by decide +kernel

private theorem box21995_15_gram226_run : box21995_15_gram225_left.bind (run row21995Orientation.signs 31 0xa34242b14321b4a0429640b194b0b4a0b4909460a2b3a0b39283908340b1b4a0b49094603210a3b898b3a0b3908382538053b351b251b051325021505310) = box21995_15_gram226_run0 :=
  box21995_15_gram226_run0_eq

def box21995_15_gram226 : Tree 12 := .close 31 0xa34242b14321b4a0429640b194b0b4a0b4909460a2b3a0b39283908340b1b4a0b49094603210a3b898b3a0b3908382538053b351b251b051325021505310
private theorem box21995_15_gram226_checked : box21995_15_gram226.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram225_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram226_run (by decide +kernel)

private def box21995_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram225_right.bind (run row21995Orientation.signs 23 0xa24343a2a342432142969283825394b0b4a03210a3b898b3a2b3a0b39083805340b1b351b051b4a0b46021505310))).map Grid.toRows)
private def box21995_15_gram227_run0 : Option (Grid 12) := box21995_15_gram227_run0Rows.map Grid.ofRows
private theorem box21995_15_gram227_run0_eq : (box21995_15_gram225_right.bind (run row21995Orientation.signs 23 0xa24343a2a342432142969283825394b0b4a03210a3b898b3a2b3a0b39083805340b1b351b051b4a0b46021505310)) = box21995_15_gram227_run0 := by decide +kernel

private theorem box21995_15_gram227_run : box21995_15_gram225_right.bind (run row21995Orientation.signs 23 0xa24343a2a342432142969283825394b0b4a03210a3b898b3a2b3a0b39083805340b1b351b051b4a0b46021505310) = box21995_15_gram227_run0 :=
  box21995_15_gram227_run0_eq

def box21995_15_gram227 : Tree 12 := .close 23 0xa24343a2a342432142969283825394b0b4a03210a3b898b3a2b3a0b39083805340b1b351b051b4a0b46021505310
private theorem box21995_15_gram227_checked : box21995_15_gram227.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram225_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram227_run (by decide +kernel)

def box21995_15_gram225 : Tree 12 := .split 44 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b690b460a0b3908340b1b4a0b690a3b898b3a0b39083b310a3b898b38053a8b2b351b251b051 0 5 (190897173406938) box21995_15_gram226 box21995_15_gram227
private theorem box21995_15_gram225_checked : box21995_15_gram225.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram223_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram225_run box21995_15_gram225_left_eq box21995_15_gram225_right_eq box21995_15_gram226_checked box21995_15_gram227_checked

def box21995_15_gram223 : Tree 12 := .split 15 0xb460b69071203210a3b88253a8b2a0b27032b351b251b051325021505310 1 11 (77951992372147) box21995_15_gram224 box21995_15_gram225
private theorem box21995_15_gram223_checked : box21995_15_gram223.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram222_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram223_run box21995_15_gram223_left_eq box21995_15_gram223_right_eq box21995_15_gram224_checked box21995_15_gram225_checked

private def box21995_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram222_right.bind (run row21995Orientation.signs 16 0x7132b460b69071203210a3b8a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram228_run0 : Option (Grid 12) := box21995_15_gram228_run0Rows.map Grid.ofRows
private theorem box21995_15_gram228_run0_eq : (box21995_15_gram222_right.bind (run row21995Orientation.signs 16 0x7132b460b69071203210a3b8a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_15_gram228_run0 := by decide +kernel

private theorem box21995_15_gram228_run : box21995_15_gram222_right.bind (run row21995Orientation.signs 16 0x7132b460b69071203210a3b8a8b2a3b2a0b27032b351b251b051325021505310) = box21995_15_gram228_run0 :=
  box21995_15_gram228_run0_eq

private def box21995_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram228_run0 0 0 1 11 (77951992372147) false).map Grid.toRows)
private def box21995_15_gram228_left : Option (Grid 12) := box21995_15_gram228_leftRows.map Grid.ofRows
private theorem box21995_15_gram228_left_eq : splitChild? row21995Orientation.signs box21995_15_gram228_run0 0 0 1 11 (77951992372147) false = box21995_15_gram228_left := by decide +kernel

private def box21995_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram228_run0 0 0 1 11 (77951992372147) true).map Grid.toRows)
private def box21995_15_gram228_right : Option (Grid 12) := box21995_15_gram228_rightRows.map Grid.ofRows
private theorem box21995_15_gram228_right_eq : splitChild? row21995Orientation.signs box21995_15_gram228_run0 0 0 1 11 (77951992372147) true = box21995_15_gram228_right := by decide +kernel

private def box21995_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram228_left.bind (run row21995Orientation.signs 32 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b091b0b4a0b4909460a3b884a7a1b598b3a0b3908381538053a532a8b185b174b140b1b4a0b310a3b8a1b8a1b598b3a2b3a0b3a3b2b762a53240b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram229_run0 : Option (Grid 12) := box21995_15_gram229_run0Rows.map Grid.ofRows
private theorem box21995_15_gram229_run0_eq : (box21995_15_gram228_left.bind (run row21995Orientation.signs 32 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b091b0b4a0b4909460a3b884a7a1b598b3a0b3908381538053a532a8b185b174b140b1b4a0b310a3b8a1b8a1b598b3a2b3a0b3a3b2b762a53240b1b351b251b051)) = box21995_15_gram229_run0 := by decide +kernel

private def box21995_15_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram229_run0.bind (run row21995Orientation.signs 28 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b0))).map Grid.toRows)
private def box21995_15_gram229_run32 : Option (Grid 12) := box21995_15_gram229_run32Rows.map Grid.ofRows
private theorem box21995_15_gram229_run32_eq : (box21995_15_gram229_run0.bind (run row21995Orientation.signs 28 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b0)) = box21995_15_gram229_run32 := by decide +kernel

private theorem box21995_15_gram229_run : box21995_15_gram228_left.bind (run row21995Orientation.signs 60 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b091b0b4a0b4909460a3b884a7a1b598b3a0b3908381538053a532a8b185b174b140b1b4a0b310a3b8a1b8a1b598b3a2b3a0b3a3b2b762a53240b1b351b251b051) = box21995_15_gram229_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b091b0b4a0b4909460a3b884a7a1b598b3a0b3908381538053a532a8b185b174b140b1b4a0b310a3b8a1b8a1b598b3a2b3a0b3a3b2b762a53240b1b351b251b051 box21995_15_gram229_run0_eq (box21995_15_gram229_run32_eq)

def box21995_15_gram229 : Tree 12 := .close 60 0x108380434351803184ba81baa1b8a1b481b454b1b481b490946084ba40b194b0b4a0b4909460a0b390838153a8b185b184b140b1849194b091b0b4a0b4909460a3b884a7a1b598b3a0b3908381538053a532a8b185b174b140b1b4a0b310a3b8a1b8a1b598b3a2b3a0b3a3b2b762a53240b1b351b251b051
private theorem box21995_15_gram229_checked : box21995_15_gram229.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram228_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram229_run (by decide +kernel)

private def box21995_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram228_right.bind (run row21995Orientation.signs 32 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153a8b185b174b140b1b4a0b4909460a3b8a1b8a1b598b3a0b390838153b7627652a53285b140b1b4a0b310a3b898b3a0b381538053a8b265b240b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram230_run0 : Option (Grid 12) := box21995_15_gram230_run0Rows.map Grid.ofRows
private theorem box21995_15_gram230_run0_eq : (box21995_15_gram228_right.bind (run row21995Orientation.signs 32 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153a8b185b174b140b1b4a0b4909460a3b8a1b8a1b598b3a0b390838153b7627652a53285b140b1b4a0b310a3b898b3a0b381538053a8b265b240b1b351b251b051)) = box21995_15_gram230_run0 := by decide +kernel

private def box21995_15_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram230_run0.bind (run row21995Orientation.signs 32 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153))).map Grid.toRows)
private def box21995_15_gram230_run32 : Option (Grid 12) := box21995_15_gram230_run32Rows.map Grid.ofRows
private theorem box21995_15_gram230_run32_eq : (box21995_15_gram230_run0.bind (run row21995Orientation.signs 32 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153)) = box21995_15_gram230_run32 := by decide +kernel

private def box21995_15_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram230_run32.bind (run row21995Orientation.signs 32 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1))).map Grid.toRows)
private def box21995_15_gram230_run64 : Option (Grid 12) := box21995_15_gram230_run64Rows.map Grid.ofRows
private theorem box21995_15_gram230_run64_eq : (box21995_15_gram230_run32.bind (run row21995Orientation.signs 32 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1)) = box21995_15_gram230_run64 := by decide +kernel

private def box21995_15_gram230_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram230_run64.bind (run row21995Orientation.signs 11 0x8043436263424231803184ba81ba63b943b8a1b84296))).map Grid.toRows)
private def box21995_15_gram230_run96 : Option (Grid 12) := box21995_15_gram230_run96Rows.map Grid.ofRows
private theorem box21995_15_gram230_run96_eq : (box21995_15_gram230_run64.bind (run row21995Orientation.signs 11 0x8043436263424231803184ba81ba63b943b8a1b84296)) = box21995_15_gram230_run96 := by decide +kernel

private theorem box21995_15_gram230_run : box21995_15_gram228_right.bind (run row21995Orientation.signs 107 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153a8b185b174b140b1b4a0b4909460a3b8a1b8a1b598b3a0b390838153b7627652a53285b140b1b4a0b310a3b898b3a0b381538053a8b265b240b1b351b251b051) = box21995_15_gram230_run96 :=
  run_from_eq row21995Orientation.signs 32 75 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153a8b185b174b140b1b4a0b4909460a3b8a1b8a1b598b3a0b390838153b7627652a53285b140b1b4a0b310a3b898b3a0b381538053a8b265b240b1b351b251b051 box21995_15_gram230_run0_eq (run_from_eq row21995Orientation.signs 32 43 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153 box21995_15_gram230_run32_eq (run_from_eq row21995Orientation.signs 32 11 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1 box21995_15_gram230_run64_eq (box21995_15_gram230_run96_eq)))

def box21995_15_gram230 : Tree 12 := .close 107 0x8043436263424231803184ba81ba63b943b8a1b84296a1b481b492a38153a8b185b184b1a2b1b481a34194b0b4909460b64084ba81baa1b8a1b481b48153a8b185b184b140b1b481435194b0b490946084ba54b140b1b48194b0b490946084baa1b440b1b481b490946084ba40b194b0b4a0b490946040b194b0b4a0b46040b1849194b091b0b4a0b690b490946084a7a0b390838153a8b185b174b140b1b4a0b4909460a3b8a1b8a1b598b3a0b390838153b7627652a53285b140b1b4a0b310a3b898b3a0b381538053a8b265b240b1b351b251b051
private theorem box21995_15_gram230_checked : box21995_15_gram230.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram228_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram230_run (by decide +kernel)

def box21995_15_gram228 : Tree 12 := .split 16 0x7132b460b69071203210a3b8a8b2a3b2a0b27032b351b251b051325021505310 1 11 (77951992372147) box21995_15_gram229 box21995_15_gram230
private theorem box21995_15_gram228_checked : box21995_15_gram228.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram222_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram228_run box21995_15_gram228_left_eq box21995_15_gram228_right_eq box21995_15_gram229_checked box21995_15_gram230_checked

def box21995_15_gram222 : Tree 12 := .split 0 0x0 0 5 (193583128298724) box21995_15_gram223 box21995_15_gram228
theorem box21995_15_gram222_checked : box21995_15_gram222.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram221_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram222_run box21995_15_gram222_left_eq box21995_15_gram222_right_eq box21995_15_gram223_checked box21995_15_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
