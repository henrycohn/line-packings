module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram126_left.bind (run row21995Orientation.signs 9 0x213032102130321021303210703221505310))).map Grid.toRows)
private def box21995_7_gram127_run0 : Option (Grid 12) := box21995_7_gram127_run0Rows.map Grid.ofRows
private theorem box21995_7_gram127_run0_eq : (box21995_7_gram126_left.bind (run row21995Orientation.signs 9 0x213032102130321021303210703221505310)) = box21995_7_gram127_run0 := by decide +kernel

private theorem box21995_7_gram127_run : box21995_7_gram126_left.bind (run row21995Orientation.signs 9 0x213032102130321021303210703221505310) = box21995_7_gram127_run0 :=
  box21995_7_gram127_run0_eq

private def box21995_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram127_run0 0 0 1 11 (125544783990952) false).map Grid.toRows)
private def box21995_7_gram127_left : Option (Grid 12) := box21995_7_gram127_leftRows.map Grid.ofRows
private theorem box21995_7_gram127_left_eq : splitChild? row21995Orientation.signs box21995_7_gram127_run0 0 0 1 11 (125544783990952) false = box21995_7_gram127_left := by decide +kernel

private def box21995_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram127_run0 0 0 1 11 (125544783990952) true).map Grid.toRows)
private def box21995_7_gram127_right : Option (Grid 12) := box21995_7_gram127_rightRows.map Grid.ofRows
private theorem box21995_7_gram127_right_eq : splitChild? row21995Orientation.signs box21995_7_gram127_run0 0 0 1 11 (125544783990952) true = box21995_7_gram127_right := by decide +kernel

private def box21995_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram127_left.bind (run row21995Orientation.signs 9 0x738575327385753273857532b6907385b051))).map Grid.toRows)
private def box21995_7_gram128_run0 : Option (Grid 12) := box21995_7_gram128_run0Rows.map Grid.ofRows
private theorem box21995_7_gram128_run0_eq : (box21995_7_gram127_left.bind (run row21995Orientation.signs 9 0x738575327385753273857532b6907385b051)) = box21995_7_gram128_run0 := by decide +kernel

private theorem box21995_7_gram128_run : box21995_7_gram127_left.bind (run row21995Orientation.signs 9 0x738575327385753273857532b6907385b051) = box21995_7_gram128_run0 :=
  box21995_7_gram128_run0_eq

private def box21995_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram128_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram128_left : Option (Grid 12) := box21995_7_gram128_leftRows.map Grid.ofRows
private theorem box21995_7_gram128_left_eq : splitChild? row21995Orientation.signs box21995_7_gram128_run0 0 0 0 5 (174479138103757) false = box21995_7_gram128_left := by decide +kernel

private def box21995_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram128_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram128_right : Option (Grid 12) := box21995_7_gram128_rightRows.map Grid.ofRows
private theorem box21995_7_gram128_right_eq : splitChild? row21995Orientation.signs box21995_7_gram128_run0 0 0 0 5 (174479138103757) true = box21995_7_gram128_right := by decide +kernel

private def box21995_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram128_left.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b4609460213071209210321074ba97b8738598b360b2b7327532713254b19781b251b32191b0b690b46021307120321097b8738598b3815371537053b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram129_run0 : Option (Grid 12) := box21995_7_gram129_run0Rows.map Grid.ofRows
private theorem box21995_7_gram129_run0_eq : (box21995_7_gram128_left.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b4609460213071209210321074ba97b8738598b360b2b7327532713254b19781b251b32191b0b690b46021307120321097b8738598b3815371537053b7327532b351b251b051325021505310)) = box21995_7_gram129_run0 := by decide +kernel

private def box21995_7_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram129_run0.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b46094602130712092103210))).map Grid.toRows)
private def box21995_7_gram129_run32 : Option (Grid 12) := box21995_7_gram129_run32Rows.map Grid.ofRows
private theorem box21995_7_gram129_run32_eq : (box21995_7_gram129_run0.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b46094602130712092103210)) = box21995_7_gram129_run32 := by decide +kernel

private def box21995_7_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram129_run32.bind (run row21995Orientation.signs 8 0x4021214021304210321040baa0974296))).map Grid.toRows)
private def box21995_7_gram129_run64 : Option (Grid 12) := box21995_7_gram129_run64Rows.map Grid.ofRows
private theorem box21995_7_gram129_run64_eq : (box21995_7_gram129_run32.bind (run row21995Orientation.signs 8 0x4021214021304210321040baa0974296)) = box21995_7_gram129_run64 := by decide +kernel

private theorem box21995_7_gram129_run : box21995_7_gram128_left.bind (run row21995Orientation.signs 72 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b4609460213071209210321074ba97b8738598b360b2b7327532713254b19781b251b32191b0b690b46021307120321097b8738598b3815371537053b7327532b351b251b051325021505310) = box21995_7_gram129_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b4609460213071209210321074ba97b8738598b360b2b7327532713254b19781b251b32191b0b690b46021307120321097b8738598b3815371537053b7327532b351b251b051325021505310 box21995_7_gram129_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b46094602130712092103210 box21995_7_gram129_run32_eq (box21995_7_gram129_run64_eq))

def box21995_7_gram129 : Tree 12 := .close 72 0x4021214021304210321040baa09742967054753254b1749197819871947154719741b460946021307120321074ba7385719460b2b7327532749197819471b251b321b690b4609460213071209210321074ba97b8738598b360b2b7327532713254b19781b251b32191b0b690b46021307120321097b8738598b3815371537053b7327532b351b251b051325021505310
private theorem box21995_7_gram129_checked : box21995_7_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram129_run (by decide +kernel)

private def box21995_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram128_right.bind (run row21995Orientation.signs 15 0x738575327385753273857532b46071203210738570537532b05121505310))).map Grid.toRows)
private def box21995_7_gram130_run0 : Option (Grid 12) := box21995_7_gram130_run0Rows.map Grid.ofRows
private theorem box21995_7_gram130_run0_eq : (box21995_7_gram128_right.bind (run row21995Orientation.signs 15 0x738575327385753273857532b46071203210738570537532b05121505310)) = box21995_7_gram130_run0 := by decide +kernel

private theorem box21995_7_gram130_run : box21995_7_gram128_right.bind (run row21995Orientation.signs 15 0x738575327385753273857532b46071203210738570537532b05121505310) = box21995_7_gram130_run0 :=
  box21995_7_gram130_run0_eq

private def box21995_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram130_run0 0 0 1 11 (119744884962165) false).map Grid.toRows)
private def box21995_7_gram130_left : Option (Grid 12) := box21995_7_gram130_leftRows.map Grid.ofRows
private theorem box21995_7_gram130_left_eq : splitChild? row21995Orientation.signs box21995_7_gram130_run0 0 0 1 11 (119744884962165) false = box21995_7_gram130_left := by decide +kernel

private def box21995_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram130_run0 0 0 1 11 (119744884962165) true).map Grid.toRows)
private def box21995_7_gram130_right : Option (Grid 12) := box21995_7_gram130_rightRows.map Grid.ofRows
private theorem box21995_7_gram130_right_eq : splitChild? row21995Orientation.signs box21995_7_gram130_run0 0 0 1 11 (119744884962165) true = box21995_7_gram130_right := by decide +kernel

private def box21995_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram130_left.bind (run row21995Orientation.signs 21 0x7194978174ba7194b73274ba74919781b46097b8738598b3b2537153b732753291b0b690b310b251b051))).map Grid.toRows)
private def box21995_7_gram131_run0 : Option (Grid 12) := box21995_7_gram131_run0Rows.map Grid.ofRows
private theorem box21995_7_gram131_run0_eq : (box21995_7_gram130_left.bind (run row21995Orientation.signs 21 0x7194978174ba7194b73274ba74919781b46097b8738598b3b2537153b732753291b0b690b310b251b051)) = box21995_7_gram131_run0 := by decide +kernel

private theorem box21995_7_gram131_run : box21995_7_gram130_left.bind (run row21995Orientation.signs 21 0x7194978174ba7194b73274ba74919781b46097b8738598b3b2537153b732753291b0b690b310b251b051) = box21995_7_gram131_run0 :=
  box21995_7_gram131_run0_eq

private def box21995_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram131_run0 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram131_left : Option (Grid 12) := box21995_7_gram131_leftRows.map Grid.ofRows
private theorem box21995_7_gram131_left_eq : splitChild? row21995Orientation.signs box21995_7_gram131_run0 0 0 0 5 (179856510152127) false = box21995_7_gram131_left := by decide +kernel

private def box21995_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram131_run0 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram131_right : Option (Grid 12) := box21995_7_gram131_rightRows.map Grid.ofRows
private theorem box21995_7_gram131_right_eq : splitChild? row21995Orientation.signs box21995_7_gram131_run0 0 0 0 5 (179856510152127) true = box21995_7_gram131_right := by decide +kernel

private def box21995_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram131_left.bind (run row21995Orientation.signs 22 0x9174916461b274919781947191b0b6909460712074ba719497b360b2b7329781b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram132_run0 : Option (Grid 12) := box21995_7_gram132_run0Rows.map Grid.ofRows
private theorem box21995_7_gram132_run0_eq : (box21995_7_gram131_left.bind (run row21995Orientation.signs 22 0x9174916461b274919781947191b0b6909460712074ba719497b360b2b7329781b351b251b051325021505310)) = box21995_7_gram132_run0 := by decide +kernel

private theorem box21995_7_gram132_run : box21995_7_gram131_left.bind (run row21995Orientation.signs 22 0x9174916461b274919781947191b0b6909460712074ba719497b360b2b7329781b351b251b051325021505310) = box21995_7_gram132_run0 :=
  box21995_7_gram132_run0_eq

def box21995_7_gram132 : Tree 12 := .close 22 0x9174916461b274919781947191b0b6909460712074ba719497b360b2b7329781b351b251b051325021505310
private theorem box21995_7_gram132_checked : box21995_7_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram131_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram132_run (by decide +kernel)

private def box21995_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram131_right.bind (run row21995Orientation.signs 22 0x918797a471949174749197819471974191b09460712074ba719460b2b7329781b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram133_run0 : Option (Grid 12) := box21995_7_gram133_run0Rows.map Grid.ofRows
private theorem box21995_7_gram133_run0_eq : (box21995_7_gram131_right.bind (run row21995Orientation.signs 22 0x918797a471949174749197819471974191b09460712074ba719460b2b7329781b351b251b051325021505310)) = box21995_7_gram133_run0 := by decide +kernel

private theorem box21995_7_gram133_run : box21995_7_gram131_right.bind (run row21995Orientation.signs 22 0x918797a471949174749197819471974191b09460712074ba719460b2b7329781b351b251b051325021505310) = box21995_7_gram133_run0 :=
  box21995_7_gram133_run0_eq

def box21995_7_gram133 : Tree 12 := .close 22 0x918797a471949174749197819471974191b09460712074ba719460b2b7329781b351b251b051325021505310
private theorem box21995_7_gram133_checked : box21995_7_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram133_run (by decide +kernel)

def box21995_7_gram131 : Tree 12 := .split 21 0x7194978174ba7194b73274ba74919781b46097b8738598b3b2537153b732753291b0b690b310b251b051 0 5 (179856510152127) box21995_7_gram132 box21995_7_gram133
private theorem box21995_7_gram131_checked : box21995_7_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram130_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram131_run box21995_7_gram131_left_eq box21995_7_gram131_right_eq box21995_7_gram132_checked box21995_7_gram133_checked

private def box21995_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram130_right.bind (run row21995Orientation.signs 32 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a89174919781947154719741b690b460946074ba7385719498b3b25360b2b732753254b17491978191b0b690b4609460b31074ba97b8738598b3b253715360b2b7327532b351b251b051))).map Grid.toRows)
private def box21995_7_gram134_run0 : Option (Grid 12) := box21995_7_gram134_run0Rows.map Grid.ofRows
private theorem box21995_7_gram134_run0_eq : (box21995_7_gram130_right.bind (run row21995Orientation.signs 32 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a89174919781947154719741b690b460946074ba7385719498b3b25360b2b732753254b17491978191b0b690b4609460b31074ba97b8738598b3b253715360b2b7327532b351b251b051)) = box21995_7_gram134_run0 := by decide +kernel

private def box21995_7_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram134_run0.bind (run row21995Orientation.signs 31 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a8917491978194715471))).map Grid.toRows)
private def box21995_7_gram134_run32 : Option (Grid 12) := box21995_7_gram134_run32Rows.map Grid.ofRows
private theorem box21995_7_gram134_run32_eq : (box21995_7_gram134_run0.bind (run row21995Orientation.signs 31 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a8917491978194715471)) = box21995_7_gram134_run32 := by decide +kernel

private theorem box21995_7_gram134_run : box21995_7_gram130_right.bind (run row21995Orientation.signs 63 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a89174919781947154719741b690b460946074ba7385719498b3b25360b2b732753254b17491978191b0b690b4609460b31074ba97b8738598b3b253715360b2b7327532b351b251b051) = box21995_7_gram134_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a89174919781947154719741b690b460946074ba7385719498b3b25360b2b732753254b17491978191b0b690b4609460b31074ba97b8738598b3b253715360b2b7327532b351b251b051 box21995_7_gram134_run0_eq (box21995_7_gram134_run32_eq)

def box21995_7_gram134 : Tree 12 := .close 63 0xb1a7a19771b5a1b4b7a4719475327491978198719471b7419741b4a0b460946074baa097a08773857194705460b2b732753254b1a89174919781947154719741b690b460946074ba7385719498b3b25360b2b732753254b17491978191b0b690b4609460b31074ba97b8738598b3b253715360b2b7327532b351b251b051
private theorem box21995_7_gram134_checked : box21995_7_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram130_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram134_run (by decide +kernel)

def box21995_7_gram130 : Tree 12 := .split 15 0x738575327385753273857532b46071203210738570537532b05121505310 1 11 (119744884962165) box21995_7_gram131 box21995_7_gram134
private theorem box21995_7_gram130_checked : box21995_7_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram128_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram130_run box21995_7_gram130_left_eq box21995_7_gram130_right_eq box21995_7_gram131_checked box21995_7_gram134_checked

def box21995_7_gram128 : Tree 12 := .split 9 0x738575327385753273857532b6907385b051 0 5 (174479138103757) box21995_7_gram129 box21995_7_gram130
private theorem box21995_7_gram128_checked : box21995_7_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram127_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram128_run box21995_7_gram128_left_eq box21995_7_gram128_right_eq box21995_7_gram129_checked box21995_7_gram130_checked

private def box21995_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram127_right.bind (run row21995Orientation.signs 4 0x7385b460b690b051))).map Grid.toRows)
private def box21995_7_gram135_run0 : Option (Grid 12) := box21995_7_gram135_run0Rows.map Grid.ofRows
private theorem box21995_7_gram135_run0_eq : (box21995_7_gram127_right.bind (run row21995Orientation.signs 4 0x7385b460b690b051)) = box21995_7_gram135_run0 := by decide +kernel

private theorem box21995_7_gram135_run : box21995_7_gram127_right.bind (run row21995Orientation.signs 4 0x7385b460b690b051) = box21995_7_gram135_run0 :=
  box21995_7_gram135_run0_eq

private def box21995_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram135_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram135_left : Option (Grid 12) := box21995_7_gram135_leftRows.map Grid.ofRows
private theorem box21995_7_gram135_left_eq : splitChild? row21995Orientation.signs box21995_7_gram135_run0 0 0 0 5 (174479138103757) false = box21995_7_gram135_left := by decide +kernel

private def box21995_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram135_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram135_right : Option (Grid 12) := box21995_7_gram135_rightRows.map Grid.ofRows
private theorem box21995_7_gram135_right_eq : splitChild? row21995Orientation.signs box21995_7_gram135_run0 0 0 0 5 (174479138103757) true = box21995_7_gram135_right := by decide +kernel

private def box21995_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram135_left.bind (run row21995Orientation.signs 32 0x9781987197419460712074ba719460b2b7329781b25191b0b690b490946021307120321074ba97b8738598b3b2537153705360b2b732753290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram136_run0 : Option (Grid 12) := box21995_7_gram136_run0Rows.map Grid.ofRows
private theorem box21995_7_gram136_run0_eq : (box21995_7_gram135_left.bind (run row21995Orientation.signs 32 0x9781987197419460712074ba719460b2b7329781b25191b0b690b490946021307120321074ba97b8738598b3b2537153705360b2b732753290b1b351b251b051325021505310)) = box21995_7_gram136_run0 := by decide +kernel

private def box21995_7_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram136_run0.bind (run row21995Orientation.signs 3 0x978198719741))).map Grid.toRows)
private def box21995_7_gram136_run32 : Option (Grid 12) := box21995_7_gram136_run32Rows.map Grid.ofRows
private theorem box21995_7_gram136_run32_eq : (box21995_7_gram136_run0.bind (run row21995Orientation.signs 3 0x978198719741)) = box21995_7_gram136_run32 := by decide +kernel

private theorem box21995_7_gram136_run : box21995_7_gram135_left.bind (run row21995Orientation.signs 35 0x9781987197419460712074ba719460b2b7329781b25191b0b690b490946021307120321074ba97b8738598b3b2537153705360b2b732753290b1b351b251b051325021505310) = box21995_7_gram136_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x9781987197419460712074ba719460b2b7329781b25191b0b690b490946021307120321074ba97b8738598b3b2537153705360b2b732753290b1b351b251b051325021505310 box21995_7_gram136_run0_eq (box21995_7_gram136_run32_eq)

def box21995_7_gram136 : Tree 12 := .close 35 0x9781987197419460712074ba719460b2b7329781b25191b0b690b490946021307120321074ba97b8738598b3b2537153705360b2b732753290b1b351b251b051325021505310
private theorem box21995_7_gram136_checked : box21995_7_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram135_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram136_run (by decide +kernel)

private def box21995_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram135_right.bind (run row21995Orientation.signs 32 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b7327532a89174919741b690b460946074ba97b87385715360b2b732753291b0b690b460b72071203210738598b3b253705360b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram137_run0 : Option (Grid 12) := box21995_7_gram137_run0Rows.map Grid.ofRows
private theorem box21995_7_gram137_run0_eq : (box21995_7_gram135_right.bind (run row21995Orientation.signs 32 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b7327532a89174919741b690b460946074ba97b87385715360b2b732753291b0b690b460b72071203210738598b3b253705360b27532b351b251b051325021505310)) = box21995_7_gram137_run0 := by decide +kernel

private def box21995_7_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram137_run0.bind (run row21995Orientation.signs 20 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b732))).map Grid.toRows)
private def box21995_7_gram137_run32 : Option (Grid 12) := box21995_7_gram137_run32Rows.map Grid.ofRows
private theorem box21995_7_gram137_run32_eq : (box21995_7_gram137_run0.bind (run row21995Orientation.signs 20 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b732)) = box21995_7_gram137_run32 := by decide +kernel

private theorem box21995_7_gram137_run : box21995_7_gram135_right.bind (run row21995Orientation.signs 52 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b7327532a89174919741b690b460946074ba97b87385715360b2b732753291b0b690b460b72071203210738598b3b253705360b27532b351b251b051325021505310) = box21995_7_gram137_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b7327532a89174919741b690b460946074ba97b87385715360b2b732753291b0b690b460b72071203210738598b3b253705360b27532b351b251b051325021505310 box21995_7_gram137_run0_eq (box21995_7_gram137_run32_eq)

def box21995_7_gram137 : Tree 12 := .close 52 0xb175b7a471947532749197819471b4a0b4609460974074bab4a7a097a08773857194705360b2b7327532a89174919741b690b460946074ba97b87385715360b2b732753291b0b690b460b72071203210738598b3b253705360b27532b351b251b051325021505310
private theorem box21995_7_gram137_checked : box21995_7_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram135_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram137_run (by decide +kernel)

def box21995_7_gram135 : Tree 12 := .split 4 0x7385b460b690b051 0 5 (174479138103757) box21995_7_gram136 box21995_7_gram137
private theorem box21995_7_gram135_checked : box21995_7_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram127_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram135_run box21995_7_gram135_left_eq box21995_7_gram135_right_eq box21995_7_gram136_checked box21995_7_gram137_checked

def box21995_7_gram127 : Tree 12 := .split 9 0x213032102130321021303210703221505310 1 11 (125544783990952) box21995_7_gram128 box21995_7_gram135
theorem box21995_7_gram127_checked : box21995_7_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram126_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram127_run box21995_7_gram127_left_eq box21995_7_gram127_right_eq box21995_7_gram128_checked box21995_7_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
