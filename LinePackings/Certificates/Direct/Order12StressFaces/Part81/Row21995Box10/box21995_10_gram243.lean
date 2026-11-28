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
private theorem box21995_10_gram243_run : box21995_10_gram189_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram189_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram189_right

private def box21995_10_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram189_right 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box21995_10_gram243_left : Option (Grid 12) := box21995_10_gram243_leftRows.map Grid.ofRows
private theorem box21995_10_gram243_left_eq : splitChild? row21995Orientation.signs box21995_10_gram189_right 0 0 0 5 (186364358596802) false = box21995_10_gram243_left := by decide +kernel

private def box21995_10_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram189_right 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box21995_10_gram243_right : Option (Grid 12) := box21995_10_gram243_rightRows.map Grid.ofRows
private theorem box21995_10_gram243_right_eq : splitChild? row21995Orientation.signs box21995_10_gram189_right 0 0 0 5 (186364358596802) true = box21995_10_gram243_right := by decide +kernel

private def box21995_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram243_left.bind (run row21995Orientation.signs 6 0x73857032b251b05132505310))).map Grid.toRows)
private def box21995_10_gram244_run0 : Option (Grid 12) := box21995_10_gram244_run0Rows.map Grid.ofRows
private theorem box21995_10_gram244_run0_eq : (box21995_10_gram243_left.bind (run row21995Orientation.signs 6 0x73857032b251b05132505310)) = box21995_10_gram244_run0 := by decide +kernel

private theorem box21995_10_gram244_run : box21995_10_gram243_left.bind (run row21995Orientation.signs 6 0x73857032b251b05132505310) = box21995_10_gram244_run0 :=
  box21995_10_gram244_run0_eq

private def box21995_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram244_run0 0 0 1 11 (148924981971172) false).map Grid.toRows)
private def box21995_10_gram244_left : Option (Grid 12) := box21995_10_gram244_leftRows.map Grid.ofRows
private theorem box21995_10_gram244_left_eq : splitChild? row21995Orientation.signs box21995_10_gram244_run0 0 0 1 11 (148924981971172) false = box21995_10_gram244_left := by decide +kernel

private def box21995_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram244_run0 0 0 1 11 (148924981971172) true).map Grid.toRows)
private def box21995_10_gram244_right : Option (Grid 12) := box21995_10_gram244_rightRows.map Grid.ofRows
private theorem box21995_10_gram244_right_eq : splitChild? row21995Orientation.signs box21995_10_gram244_run0 0 0 1 11 (148924981971172) true = box21995_10_gram244_right := by decide +kernel

private def box21995_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram244_left.bind (run row21995Orientation.signs 11 0x60b2b690b390b253b31098b1b09191b0b39090b1b051))).map Grid.toRows)
private def box21995_10_gram245_run0 : Option (Grid 12) := box21995_10_gram245_run0Rows.map Grid.ofRows
private theorem box21995_10_gram245_run0_eq : (box21995_10_gram244_left.bind (run row21995Orientation.signs 11 0x60b2b690b390b253b31098b1b09191b0b39090b1b051)) = box21995_10_gram245_run0 := by decide +kernel

private theorem box21995_10_gram245_run : box21995_10_gram244_left.bind (run row21995Orientation.signs 11 0x60b2b690b390b253b31098b1b09191b0b39090b1b051) = box21995_10_gram245_run0 :=
  box21995_10_gram245_run0_eq

private def box21995_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram245_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram245_left : Option (Grid 12) := box21995_10_gram245_leftRows.map Grid.ofRows
private theorem box21995_10_gram245_left_eq : splitChild? row21995Orientation.signs box21995_10_gram245_run0 0 0 0 5 (175620698837816) false = box21995_10_gram245_left := by decide +kernel

private def box21995_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram245_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram245_right : Option (Grid 12) := box21995_10_gram245_rightRows.map Grid.ofRows
private theorem box21995_10_gram245_right_eq : splitChild? row21995Orientation.signs box21995_10_gram245_run0 0 0 0 5 (175620698837816) true = box21995_10_gram245_right := by decide +kernel

private def box21995_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram245_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051))).map Grid.toRows)
private def box21995_10_gram246_run0 : Option (Grid 12) := box21995_10_gram246_run0Rows.map Grid.ofRows
private theorem box21995_10_gram246_run0_eq : (box21995_10_gram245_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051)) = box21995_10_gram246_run0 := by decide +kernel

private theorem box21995_10_gram246_run : box21995_10_gram245_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051) = box21995_10_gram246_run0 :=
  box21995_10_gram246_run0_eq

def box21995_10_gram246 : Tree 12 := .close 5 0x98b18130809390b1b051
private theorem box21995_10_gram246_checked : box21995_10_gram246.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram246_run (by decide +kernel)

private def box21995_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram245_right.bind (run row21995Orientation.signs 32 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190b460946074baa1b997b8b398a09798b3b25360b2b73291b0b690b460b7207120321097b8b398738598b3b753b253705360b2b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_10_gram247_run0 : Option (Grid 12) := box21995_10_gram247_run0Rows.map Grid.ofRows
private theorem box21995_10_gram247_run0_eq : (box21995_10_gram245_right.bind (run row21995Orientation.signs 32 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190b460946074baa1b997b8b398a09798b3b25360b2b73291b0b690b460b7207120321097b8b398738598b3b753b253705360b2b351b251b051b690325021505310)) = box21995_10_gram247_run0 := by decide +kernel

private def box21995_10_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram247_run0.bind (run row21995Orientation.signs 32 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190))).map Grid.toRows)
private def box21995_10_gram247_run32 : Option (Grid 12) := box21995_10_gram247_run32Rows.map Grid.ofRows
private theorem box21995_10_gram247_run32_eq : (box21995_10_gram247_run0.bind (run row21995Orientation.signs 32 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190)) = box21995_10_gram247_run32 := by decide +kernel

private def box21995_10_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram247_run32.bind (run row21995Orientation.signs 4 0x9741719094609740))).map Grid.toRows)
private def box21995_10_gram247_run64 : Option (Grid 12) := box21995_10_gram247_run64Rows.map Grid.ofRows
private theorem box21995_10_gram247_run64_eq : (box21995_10_gram247_run32.bind (run row21995Orientation.signs 4 0x9741719094609740)) = box21995_10_gram247_run64 := by decide +kernel

private theorem box21995_10_gram247_run : box21995_10_gram245_right.bind (run row21995Orientation.signs 68 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190b460946074baa1b997b8b398a09798b3b25360b2b73291b0b690b460b7207120321097b8b398738598b3b753b253705360b2b351b251b051b690325021505310) = box21995_10_gram247_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190b460946074baa1b997b8b398a09798b3b25360b2b73291b0b690b460b7207120321097b8b398738598b3b753b253705360b2b351b251b051b690325021505310 box21995_10_gram247_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190 box21995_10_gram247_run32_eq (box21995_10_gram247_run64_eq))

def box21995_10_gram247 : Tree 12 := .close 68 0x974171909460974074ba71ba70a997b8a097b7a4a194a094a164a06460b2b73274914091978194719741a6b0b4a0b690b460946074baa0977194b25360b2b732a0914091b6906190b460946074baa1b997b8b398a09798b3b25360b2b73291b0b690b460b7207120321097b8b398738598b3b753b253705360b2b351b251b051b690325021505310
private theorem box21995_10_gram247_checked : box21995_10_gram247.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram245_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram247_run (by decide +kernel)

def box21995_10_gram245 : Tree 12 := .split 11 0x60b2b690b390b253b31098b1b09191b0b39090b1b051 0 5 (175620698837816) box21995_10_gram246 box21995_10_gram247
private theorem box21995_10_gram245_checked : box21995_10_gram245.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram244_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram245_run box21995_10_gram245_left_eq box21995_10_gram245_right_eq box21995_10_gram246_checked box21995_10_gram247_checked

private def box21995_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram244_right.bind (run row21995Orientation.signs 7 0xb098809398b190b1b091b05191b0))).map Grid.toRows)
private def box21995_10_gram248_run0 : Option (Grid 12) := box21995_10_gram248_run0Rows.map Grid.ofRows
private theorem box21995_10_gram248_run0_eq : (box21995_10_gram244_right.bind (run row21995Orientation.signs 7 0xb098809398b190b1b091b05191b0)) = box21995_10_gram248_run0 := by decide +kernel

private theorem box21995_10_gram248_run : box21995_10_gram244_right.bind (run row21995Orientation.signs 7 0xb098809398b190b1b091b05191b0) = box21995_10_gram248_run0 :=
  box21995_10_gram248_run0_eq

def box21995_10_gram248 : Tree 12 := .close 7 0xb098809398b190b1b091b05191b0
private theorem box21995_10_gram248_checked : box21995_10_gram248.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram244_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram248_run (by decide +kernel)

def box21995_10_gram244 : Tree 12 := .split 6 0x73857032b251b05132505310 1 11 (148924981971172) box21995_10_gram245 box21995_10_gram248
private theorem box21995_10_gram244_checked : box21995_10_gram244.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram243_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram244_run box21995_10_gram244_left_eq box21995_10_gram244_right_eq box21995_10_gram245_checked box21995_10_gram248_checked

private def box21995_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram243_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_10_gram249_run0 : Option (Grid 12) := box21995_10_gram249_run0Rows.map Grid.ofRows
private theorem box21995_10_gram249_run0_eq : (box21995_10_gram243_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_10_gram249_run0 := by decide +kernel

private theorem box21995_10_gram249_run : box21995_10_gram243_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_10_gram249_run0 :=
  box21995_10_gram249_run0_eq

private def box21995_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram249_run0 0 0 1 11 (148924981971172) false).map Grid.toRows)
private def box21995_10_gram249_left : Option (Grid 12) := box21995_10_gram249_leftRows.map Grid.ofRows
private theorem box21995_10_gram249_left_eq : splitChild? row21995Orientation.signs box21995_10_gram249_run0 0 0 1 11 (148924981971172) false = box21995_10_gram249_left := by decide +kernel

private def box21995_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram249_run0 0 0 1 11 (148924981971172) true).map Grid.toRows)
private def box21995_10_gram249_right : Option (Grid 12) := box21995_10_gram249_rightRows.map Grid.ofRows
private theorem box21995_10_gram249_right_eq : splitChild? row21995Orientation.signs box21995_10_gram249_run0 0 0 1 11 (148924981971172) true = box21995_10_gram249_right := by decide +kernel

private theorem box21995_10_gram250_run : box21995_10_gram249_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram249_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram249_left

private def box21995_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram249_left 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram250_left : Option (Grid 12) := box21995_10_gram250_leftRows.map Grid.ofRows
private theorem box21995_10_gram250_left_eq : splitChild? row21995Orientation.signs box21995_10_gram249_left 0 0 0 5 (197108018355788) false = box21995_10_gram250_left := by decide +kernel

private def box21995_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram249_left 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram250_right : Option (Grid 12) := box21995_10_gram250_rightRows.map Grid.ofRows
private theorem box21995_10_gram250_right_eq : splitChild? row21995Orientation.signs box21995_10_gram249_left 0 0 0 5 (197108018355788) true = box21995_10_gram250_right := by decide +kernel

private def box21995_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram250_left.bind (run row21995Orientation.signs 21 0xa097a1b997b8705360b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310))).map Grid.toRows)
private def box21995_10_gram251_run0 : Option (Grid 12) := box21995_10_gram251_run0Rows.map Grid.ofRows
private theorem box21995_10_gram251_run0_eq : (box21995_10_gram250_left.bind (run row21995Orientation.signs 21 0xa097a1b997b8705360b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310)) = box21995_10_gram251_run0 := by decide +kernel

private theorem box21995_10_gram251_run : box21995_10_gram250_left.bind (run row21995Orientation.signs 21 0xa097a1b997b8705360b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310) = box21995_10_gram251_run0 :=
  box21995_10_gram251_run0_eq

private def box21995_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram251_run0 0 0 1 11 (143265015466312) false).map Grid.toRows)
private def box21995_10_gram251_left : Option (Grid 12) := box21995_10_gram251_leftRows.map Grid.ofRows
private theorem box21995_10_gram251_left_eq : splitChild? row21995Orientation.signs box21995_10_gram251_run0 0 0 1 11 (143265015466312) false = box21995_10_gram251_left := by decide +kernel

private def box21995_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram251_run0 0 0 1 11 (143265015466312) true).map Grid.toRows)
private def box21995_10_gram251_right : Option (Grid 12) := box21995_10_gram251_rightRows.map Grid.ofRows
private theorem box21995_10_gram251_right_eq : splitChild? row21995Orientation.signs box21995_10_gram251_run0 0 0 1 11 (143265015466312) true = box21995_10_gram251_right := by decide +kernel

private def box21995_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram251_left.bind (run row21995Orientation.signs 32 0x7194978174ba71949781b460946074ba719460b29781b690b460946074ba719460b2b690b460946074ba60b2b690b46097b898b3b25360b2b732a09191b0b690b720b310b25360b290b1b351b051b690))).map Grid.toRows)
private def box21995_10_gram252_run0 : Option (Grid 12) := box21995_10_gram252_run0Rows.map Grid.ofRows
private theorem box21995_10_gram252_run0_eq : (box21995_10_gram251_left.bind (run row21995Orientation.signs 32 0x7194978174ba71949781b460946074ba719460b29781b690b460946074ba719460b2b690b460946074ba60b2b690b46097b898b3b25360b2b732a09191b0b690b720b310b25360b290b1b351b051b690)) = box21995_10_gram252_run0 := by decide +kernel

private def box21995_10_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram252_run0.bind (run row21995Orientation.signs 8 0x7194978174ba71949781b460946074ba))).map Grid.toRows)
private def box21995_10_gram252_run32 : Option (Grid 12) := box21995_10_gram252_run32Rows.map Grid.ofRows
private theorem box21995_10_gram252_run32_eq : (box21995_10_gram252_run0.bind (run row21995Orientation.signs 8 0x7194978174ba71949781b460946074ba)) = box21995_10_gram252_run32 := by decide +kernel

private theorem box21995_10_gram252_run : box21995_10_gram251_left.bind (run row21995Orientation.signs 40 0x7194978174ba71949781b460946074ba719460b29781b690b460946074ba719460b2b690b460946074ba60b2b690b46097b898b3b25360b2b732a09191b0b690b720b310b25360b290b1b351b051b690) = box21995_10_gram252_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x7194978174ba71949781b460946074ba719460b29781b690b460946074ba719460b2b690b460946074ba60b2b690b46097b898b3b25360b2b732a09191b0b690b720b310b25360b290b1b351b051b690 box21995_10_gram252_run0_eq (box21995_10_gram252_run32_eq)

private def box21995_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram252_run32 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram252_left : Option (Grid 12) := box21995_10_gram252_leftRows.map Grid.ofRows
private theorem box21995_10_gram252_left_eq : splitChild? row21995Orientation.signs box21995_10_gram252_run32 0 0 0 5 (191736188476295) false = box21995_10_gram252_left := by decide +kernel

private def box21995_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram252_run32 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram252_right : Option (Grid 12) := box21995_10_gram252_rightRows.map Grid.ofRows
private theorem box21995_10_gram252_right_eq : splitChild? row21995Orientation.signs box21995_10_gram252_run32 0 0 0 5 (191736188476295) true = box21995_10_gram252_right := by decide +kernel

private def box21995_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram252_left.bind (run row21995Orientation.signs 28 0x71a4a194a174a1647164764242b1769174919781a6b091b061b061909460712074baa0979083805360b2b732b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram253_run0 : Option (Grid 12) := box21995_10_gram253_run0Rows.map Grid.ofRows
private theorem box21995_10_gram253_run0_eq : (box21995_10_gram252_left.bind (run row21995Orientation.signs 28 0x71a4a194a174a1647164764242b1769174919781a6b091b061b061909460712074baa0979083805360b2b732b351b251b051325021505310)) = box21995_10_gram253_run0 := by decide +kernel

private theorem box21995_10_gram253_run : box21995_10_gram252_left.bind (run row21995Orientation.signs 28 0x71a4a194a174a1647164764242b1769174919781a6b091b061b061909460712074baa0979083805360b2b732b351b251b051325021505310) = box21995_10_gram253_run0 :=
  box21995_10_gram253_run0_eq

def box21995_10_gram253 : Tree 12 := .close 28 0x71a4a194a174a1647164764242b1769174919781a6b091b061b061909460712074baa0979083805360b2b732b351b251b051325021505310
private theorem box21995_10_gram253_checked : box21995_10_gram253.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram252_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram253_run (by decide +kernel)

private def box21995_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram252_right.bind (run row21995Orientation.signs 31 0x21a771a4a194a274a264a16442b174919471a6b091b061b0b4a0b6909460712074baa0979083b253805360b2b732a0b19781b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram254_run0 : Option (Grid 12) := box21995_10_gram254_run0Rows.map Grid.ofRows
private theorem box21995_10_gram254_run0_eq : (box21995_10_gram252_right.bind (run row21995Orientation.signs 31 0x21a771a4a194a274a264a16442b174919471a6b091b061b0b4a0b6909460712074baa0979083b253805360b2b732a0b19781b351b251b051325021505310)) = box21995_10_gram254_run0 := by decide +kernel

private theorem box21995_10_gram254_run : box21995_10_gram252_right.bind (run row21995Orientation.signs 31 0x21a771a4a194a274a264a16442b174919471a6b091b061b0b4a0b6909460712074baa0979083b253805360b2b732a0b19781b351b251b051325021505310) = box21995_10_gram254_run0 :=
  box21995_10_gram254_run0_eq

def box21995_10_gram254 : Tree 12 := .close 31 0x21a771a4a194a274a264a16442b174919471a6b091b061b0b4a0b6909460712074baa0979083b253805360b2b732a0b19781b351b251b051325021505310
private theorem box21995_10_gram254_checked : box21995_10_gram254.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram252_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram254_run (by decide +kernel)

def box21995_10_gram252 : Tree 12 := .split 40 0x7194978174ba71949781b460946074ba719460b29781b690b460946074ba719460b2b690b460946074ba60b2b690b46097b898b3b25360b2b732a09191b0b690b720b310b25360b290b1b351b051b690 0 5 (191736188476295) box21995_10_gram253 box21995_10_gram254
private theorem box21995_10_gram252_checked : box21995_10_gram252.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram252_run box21995_10_gram252_left_eq box21995_10_gram252_right_eq box21995_10_gram253_checked box21995_10_gram254_checked

private def box21995_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram251_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b360b2b7324091a6b0b6906190b460946074baa1b981b997b8b398a09798b3b25360b2b73291b0b690b46097b8b39898b3b25360b290b1a091b351b05191b0b690))).map Grid.toRows)
private def box21995_10_gram255_run0 : Option (Grid 12) := box21995_10_gram255_run0Rows.map Grid.ofRows
private theorem box21995_10_gram255_run0_eq : (box21995_10_gram251_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b360b2b7324091a6b0b6906190b460946074baa1b981b997b8b398a09798b3b25360b2b73291b0b690b46097b8b39898b3b25360b290b1a091b351b05191b0b690)) = box21995_10_gram255_run0 := by decide +kernel

private def box21995_10_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram255_run0.bind (run row21995Orientation.signs 18 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b3))).map Grid.toRows)
private def box21995_10_gram255_run32 : Option (Grid 12) := box21995_10_gram255_run32Rows.map Grid.ofRows
private theorem box21995_10_gram255_run32_eq : (box21995_10_gram255_run0.bind (run row21995Orientation.signs 18 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b3)) = box21995_10_gram255_run32 := by decide +kernel

private theorem box21995_10_gram255_run : box21995_10_gram251_right.bind (run row21995Orientation.signs 50 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b360b2b7324091a6b0b6906190b460946074baa1b981b997b8b398a09798b3b25360b2b73291b0b690b46097b8b39898b3b25360b290b1a091b351b05191b0b690) = box21995_10_gram255_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b360b2b7324091a6b0b6906190b460946074baa1b981b997b8b398a09798b3b25360b2b73291b0b690b46097b8b39898b3b25360b290b1a091b351b05191b0b690 box21995_10_gram255_run0_eq (box21995_10_gram255_run32_eq)

def box21995_10_gram255 : Tree 12 := .close 50 0xb175b7a471a4a19474919781b4a094a07190b460946074ba97b8a0977194a164a06498b360b2b7324091a6b0b6906190b460946074baa1b981b997b8b398a09798b3b25360b2b73291b0b690b46097b8b39898b3b25360b290b1a091b351b05191b0b690
private theorem box21995_10_gram255_checked : box21995_10_gram255.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram251_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram255_run (by decide +kernel)

def box21995_10_gram251 : Tree 12 := .split 21 0xa097a1b997b8705360b2b73291b0b690b72071203210738598b3b25370537032b351b051325021505310 1 11 (143265015466312) box21995_10_gram252 box21995_10_gram255
private theorem box21995_10_gram251_checked : box21995_10_gram251.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram250_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram251_run box21995_10_gram251_left_eq box21995_10_gram251_right_eq box21995_10_gram252_checked box21995_10_gram255_checked

private def box21995_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram250_right.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460b7207120b253215360b270324091b69094603210a1b9b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_10_gram256_run0 : Option (Grid 12) := box21995_10_gram256_run0Rows.map Grid.ofRows
private theorem box21995_10_gram256_run0_eq : (box21995_10_gram250_right.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460b7207120b253215360b270324091b69094603210a1b9b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310)) = box21995_10_gram256_run0 := by decide +kernel

private def box21995_10_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram256_run0.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460))).map Grid.toRows)
private def box21995_10_gram256_run32 : Option (Grid 12) := box21995_10_gram256_run32Rows.map Grid.ofRows
private theorem box21995_10_gram256_run32_eq : (box21995_10_gram256_run0.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460)) = box21995_10_gram256_run32 := by decide +kernel

private def box21995_10_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram256_run32.bind (run row21995Orientation.signs 17 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a47194))).map Grid.toRows)
private def box21995_10_gram256_run64 : Option (Grid 12) := box21995_10_gram256_run64Rows.map Grid.ofRows
private theorem box21995_10_gram256_run64_eq : (box21995_10_gram256_run32.bind (run row21995Orientation.signs 17 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a47194)) = box21995_10_gram256_run64 := by decide +kernel

private theorem box21995_10_gram256_run : box21995_10_gram250_right.bind (run row21995Orientation.signs 81 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460b7207120b253215360b270324091b69094603210a1b9b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310) = box21995_10_gram256_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460b7207120b253215360b270324091b69094603210a1b9b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310 box21995_10_gram256_run0_eq (run_from_eq row21995Orientation.signs 32 17 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460 box21995_10_gram256_run32_eq (box21995_10_gram256_run64_eq))

def box21995_10_gram256 : Tree 12 := .close 81 0xb1a7b7a471a4a194a1649471b751b4a0a6906190b4609460712074baa09797a471947491a091709140919781b751b46094607194215360b240919781b6909460321074ba719498b3b75360b24091b690b460946074ba97b860b24091b690b4609460b7207120b253215360b270324091b69094603210a1b9b39898b3b753b253215360b291b0b6903210b398738598b39083b25321538053b351b051325021505310
private theorem box21995_10_gram256_checked : box21995_10_gram256.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram250_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram256_run (by decide +kernel)

def box21995_10_gram250 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram251 box21995_10_gram256
private theorem box21995_10_gram250_checked : box21995_10_gram250.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram249_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram250_run box21995_10_gram250_left_eq box21995_10_gram250_right_eq box21995_10_gram251_checked box21995_10_gram256_checked

private def box21995_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram249_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_10_gram257_run0 : Option (Grid 12) := box21995_10_gram257_run0Rows.map Grid.ofRows
private theorem box21995_10_gram257_run0_eq : (box21995_10_gram249_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_10_gram257_run0 := by decide +kernel

private theorem box21995_10_gram257_run : box21995_10_gram249_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_10_gram257_run0 :=
  box21995_10_gram257_run0_eq

def box21995_10_gram257 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_10_gram257_checked : box21995_10_gram257.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram249_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram257_run (by decide +kernel)

def box21995_10_gram249 : Tree 12 := .split 1 0x7385 1 11 (148924981971172) box21995_10_gram250 box21995_10_gram257
private theorem box21995_10_gram249_checked : box21995_10_gram249.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram243_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram249_run box21995_10_gram249_left_eq box21995_10_gram249_right_eq box21995_10_gram250_checked box21995_10_gram257_checked

def box21995_10_gram243 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box21995_10_gram244 box21995_10_gram249
theorem box21995_10_gram243_checked : box21995_10_gram243.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram189_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram243_run box21995_10_gram243_left_eq box21995_10_gram243_right_eq box21995_10_gram244_checked box21995_10_gram249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
