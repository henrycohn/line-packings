module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10.Bounds

/-! # Gram checks for row 27823 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram0_left.bind (run row27823Orientation.signs 3 0x73b8b753b253))).map Grid.toRows)
private def box27823_10_gram1_run0 : Option (Grid 12) := box27823_10_gram1_run0Rows.map Grid.ofRows
private theorem box27823_10_gram1_run0_eq : (box27823_10_gram0_left.bind (run row27823Orientation.signs 3 0x73b8b753b253)) = box27823_10_gram1_run0 := by decide +kernel

private theorem box27823_10_gram1_run : box27823_10_gram0_left.bind (run row27823Orientation.signs 3 0x73b8b753b253) = box27823_10_gram1_run0 :=
  box27823_10_gram1_run0_eq

private def box27823_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram1_run0 0 0 1 11 (100799232889770) false).map Grid.toRows)
private def box27823_10_gram1_left : Option (Grid 12) := box27823_10_gram1_leftRows.map Grid.ofRows
private theorem box27823_10_gram1_left_eq : splitChild? row27823Orientation.signs box27823_10_gram1_run0 0 0 1 11 (100799232889770) false = box27823_10_gram1_left := by decide +kernel

private def box27823_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram1_run0 0 0 1 11 (100799232889770) true).map Grid.toRows)
private def box27823_10_gram1_right : Option (Grid 12) := box27823_10_gram1_rightRows.map Grid.ofRows
private theorem box27823_10_gram1_right_eq : splitChild? row27823Orientation.signs box27823_10_gram1_run0 0 0 1 11 (100799232889770) true = box27823_10_gram1_right := by decide +kernel

private def box27823_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram1_left.bind (run row27823Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box27823_10_gram2_run0 : Option (Grid 12) := box27823_10_gram2_run0Rows.map Grid.ofRows
private theorem box27823_10_gram2_run0_eq : (box27823_10_gram1_left.bind (run row27823Orientation.signs 1 0x21b5)) = box27823_10_gram2_run0 := by decide +kernel

private theorem box27823_10_gram2_run : box27823_10_gram1_left.bind (run row27823Orientation.signs 1 0x21b5) = box27823_10_gram2_run0 :=
  box27823_10_gram2_run0_eq

private def box27823_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram2_run0 0 0 3 11 (-135020474826113) false).map Grid.toRows)
private def box27823_10_gram2_left : Option (Grid 12) := box27823_10_gram2_leftRows.map Grid.ofRows
private theorem box27823_10_gram2_left_eq : splitChild? row27823Orientation.signs box27823_10_gram2_run0 0 0 3 11 (-135020474826113) false = box27823_10_gram2_left := by decide +kernel

private def box27823_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram2_run0 0 0 3 11 (-135020474826113) true).map Grid.toRows)
private def box27823_10_gram2_right : Option (Grid 12) := box27823_10_gram2_rightRows.map Grid.ofRows
private theorem box27823_10_gram2_right_eq : splitChild? row27823Orientation.signs box27823_10_gram2_run0 0 0 3 11 (-135020474826113) true = box27823_10_gram2_right := by decide +kernel

private def box27823_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram2_left.bind (run row27823Orientation.signs 28 0xb42042a7a2b47493b0739753b25353b2ba7242b0421073b842a7b4937493b783b0739753b041403143b997b873b8a2b798b3b753b25343b1))).map Grid.toRows)
private def box27823_10_gram3_run0 : Option (Grid 12) := box27823_10_gram3_run0Rows.map Grid.ofRows
private theorem box27823_10_gram3_run0_eq : (box27823_10_gram2_left.bind (run row27823Orientation.signs 28 0xb42042a7a2b47493b0739753b25353b2ba7242b0421073b842a7b4937493b783b0739753b041403143b997b873b8a2b798b3b753b25343b1)) = box27823_10_gram3_run0 := by decide +kernel

private theorem box27823_10_gram3_run : box27823_10_gram2_left.bind (run row27823Orientation.signs 28 0xb42042a7a2b47493b0739753b25353b2ba7242b0421073b842a7b4937493b783b0739753b041403143b997b873b8a2b798b3b753b25343b1) = box27823_10_gram3_run0 :=
  box27823_10_gram3_run0_eq

def box27823_10_gram3 : Tree 12 := .close 28 0xb42042a7a2b47493b0739753b25353b2ba7242b0421073b842a7b4937493b783b0739753b041403143b997b873b8a2b798b3b753b25343b1
private theorem box27823_10_gram3_checked : box27823_10_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram3_run (by decide +kernel)

private theorem box27823_10_gram4_run : box27823_10_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_10_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_10_gram2_right

private def box27823_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram2_right 0 0 1 11 (69036503609274) false).map Grid.toRows)
private def box27823_10_gram4_left : Option (Grid 12) := box27823_10_gram4_leftRows.map Grid.ofRows
private theorem box27823_10_gram4_left_eq : splitChild? row27823Orientation.signs box27823_10_gram2_right 0 0 1 11 (69036503609274) false = box27823_10_gram4_left := by decide +kernel

private def box27823_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram2_right 0 0 1 11 (69036503609274) true).map Grid.toRows)
private def box27823_10_gram4_right : Option (Grid 12) := box27823_10_gram4_rightRows.map Grid.ofRows
private theorem box27823_10_gram4_right_eq : splitChild? row27823Orientation.signs box27823_10_gram2_right 0 0 1 11 (69036503609274) true = box27823_10_gram4_right := by decide +kernel

private def box27823_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5))).map Grid.toRows)
private def box27823_10_gram5_run0 : Option (Grid 12) := box27823_10_gram5_run0Rows.map Grid.ofRows
private theorem box27823_10_gram5_run0_eq : (box27823_10_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5)) = box27823_10_gram5_run0 := by decide +kernel

private theorem box27823_10_gram5_run : box27823_10_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5) = box27823_10_gram5_run0 :=
  box27823_10_gram5_run0_eq

private def box27823_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram5_run0 0 0 3 11 (-116584682165803) false).map Grid.toRows)
private def box27823_10_gram5_left : Option (Grid 12) := box27823_10_gram5_leftRows.map Grid.ofRows
private theorem box27823_10_gram5_left_eq : splitChild? row27823Orientation.signs box27823_10_gram5_run0 0 0 3 11 (-116584682165803) false = box27823_10_gram5_left := by decide +kernel

private def box27823_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram5_run0 0 0 3 11 (-116584682165803) true).map Grid.toRows)
private def box27823_10_gram5_right : Option (Grid 12) := box27823_10_gram5_rightRows.map Grid.ofRows
private theorem box27823_10_gram5_right_eq : splitChild? row27823Orientation.signs box27823_10_gram5_run0 0 0 3 11 (-116584682165803) true = box27823_10_gram5_right := by decide +kernel

private def box27823_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram5_left.bind (run row27823Orientation.signs 6 0x63b943b973b898b3b753b253))).map Grid.toRows)
private def box27823_10_gram6_run0 : Option (Grid 12) := box27823_10_gram6_run0Rows.map Grid.ofRows
private theorem box27823_10_gram6_run0_eq : (box27823_10_gram5_left.bind (run row27823Orientation.signs 6 0x63b943b973b898b3b753b253)) = box27823_10_gram6_run0 := by decide +kernel

private theorem box27823_10_gram6_run : box27823_10_gram5_left.bind (run row27823Orientation.signs 6 0x63b943b973b898b3b753b253) = box27823_10_gram6_run0 :=
  box27823_10_gram6_run0_eq

private def box27823_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram6_run0 0 0 1 11 (53155138969026) false).map Grid.toRows)
private def box27823_10_gram6_left : Option (Grid 12) := box27823_10_gram6_leftRows.map Grid.ofRows
private theorem box27823_10_gram6_left_eq : splitChild? row27823Orientation.signs box27823_10_gram6_run0 0 0 1 11 (53155138969026) false = box27823_10_gram6_left := by decide +kernel

private def box27823_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram6_run0 0 0 1 11 (53155138969026) true).map Grid.toRows)
private def box27823_10_gram6_right : Option (Grid 12) := box27823_10_gram6_rightRows.map Grid.ofRows
private theorem box27823_10_gram6_right_eq : splitChild? row27823Orientation.signs box27823_10_gram6_run0 0 0 1 11 (53155138969026) true = box27823_10_gram6_right := by decide +kernel

private def box27823_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram6_left.bind (run row27823Orientation.signs 32 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b992b661b5968565b392b361b3819365b252b1b251b051502121b063b932b9968591b38593925385b265b2321091b892b681b3849376b284b143b182b1b251b031))).map Grid.toRows)
private def box27823_10_gram7_run0 : Option (Grid 12) := box27823_10_gram7_run0Rows.map Grid.ofRows
private theorem box27823_10_gram7_run0_eq : (box27823_10_gram6_left.bind (run row27823Orientation.signs 32 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b992b661b5968565b392b361b3819365b252b1b251b051502121b063b932b9968591b38593925385b265b2321091b892b681b3849376b284b143b182b1b251b031)) = box27823_10_gram7_run0 := by decide +kernel

private def box27823_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram7_run0.bind (run row27823Orientation.signs 29 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b9))).map Grid.toRows)
private def box27823_10_gram7_run32 : Option (Grid 12) := box27823_10_gram7_run32Rows.map Grid.ofRows
private theorem box27823_10_gram7_run32_eq : (box27823_10_gram7_run0.bind (run row27823Orientation.signs 29 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b9)) = box27823_10_gram7_run32 := by decide +kernel

private theorem box27823_10_gram7_run : box27823_10_gram6_left.bind (run row27823Orientation.signs 61 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b992b661b5968565b392b361b3819365b252b1b251b051502121b063b932b9968591b38593925385b265b2321091b892b681b3849376b284b143b182b1b251b031) = box27823_10_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 29 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b992b661b5968565b392b361b3819365b252b1b251b051502121b063b932b9968591b38593925385b265b2321091b892b681b3849376b284b143b182b1b251b031 box27823_10_gram7_run0_eq (box27823_10_gram7_run32_eq)

def box27823_10_gram7 : Tree 12 := .close 61 0xb2a1ba51a184a573a194a953a372a562532121b0321032b992b6a38665b392b3a573a37263b9a276763252b19681b251532121b0321063b932b992b661b5968565b392b361b3819365b252b1b251b051502121b063b932b9968591b38593925385b265b2321091b892b681b3849376b284b143b182b1b251b031
private theorem box27823_10_gram7_checked : box27823_10_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram7_run (by decide +kernel)

private def box27823_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram6_right.bind (run row27823Orientation.signs 20 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031))).map Grid.toRows)
private def box27823_10_gram8_run0 : Option (Grid 12) := box27823_10_gram8_run0Rows.map Grid.ofRows
private theorem box27823_10_gram8_run0_eq : (box27823_10_gram6_right.bind (run row27823Orientation.signs 20 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031)) = box27823_10_gram8_run0 := by decide +kernel

private theorem box27823_10_gram8_run : box27823_10_gram6_right.bind (run row27823Orientation.signs 20 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031) = box27823_10_gram8_run0 :=
  box27823_10_gram8_run0_eq

def box27823_10_gram8 : Tree 12 := .close 20 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849360b284b143b1ba81b031
private theorem box27823_10_gram8_checked : box27823_10_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram8_run (by decide +kernel)

def box27823_10_gram6 : Tree 12 := .split 6 0x63b943b973b898b3b753b253 1 11 (53155138969026) box27823_10_gram7 box27823_10_gram8
private theorem box27823_10_gram6_checked : box27823_10_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram6_run box27823_10_gram6_left_eq box27823_10_gram6_right_eq box27823_10_gram7_checked box27823_10_gram8_checked

private def box27823_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram5_right.bind (run row27823Orientation.signs 2 0x98b391b3))).map Grid.toRows)
private def box27823_10_gram9_run0 : Option (Grid 12) := box27823_10_gram9_run0Rows.map Grid.ofRows
private theorem box27823_10_gram9_run0_eq : (box27823_10_gram5_right.bind (run row27823Orientation.signs 2 0x98b391b3)) = box27823_10_gram9_run0 := by decide +kernel

private theorem box27823_10_gram9_run : box27823_10_gram5_right.bind (run row27823Orientation.signs 2 0x98b391b3) = box27823_10_gram9_run0 :=
  box27823_10_gram9_run0_eq

private def box27823_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram9_run0 0 0 1 11 (53155138969026) false).map Grid.toRows)
private def box27823_10_gram9_left : Option (Grid 12) := box27823_10_gram9_leftRows.map Grid.ofRows
private theorem box27823_10_gram9_left_eq : splitChild? row27823Orientation.signs box27823_10_gram9_run0 0 0 1 11 (53155138969026) false = box27823_10_gram9_left := by decide +kernel

private def box27823_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram9_run0 0 0 1 11 (53155138969026) true).map Grid.toRows)
private def box27823_10_gram9_right : Option (Grid 12) := box27823_10_gram9_rightRows.map Grid.ofRows
private theorem box27823_10_gram9_right_eq : splitChild? row27823Orientation.signs box27823_10_gram9_run0 0 0 1 11 (53155138969026) true = box27823_10_gram9_right := by decide +kernel

private def box27823_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram9_left.bind (run row27823Orientation.signs 32 0x321021a8a2b481a4a1848193a182915284b182b142b132b1ba81a281b251b231923121b0b4903210a19491b3849381939053a182b15243b182b1b2514251b051502121b05310b210521091b881b354b150b1b251b051b031))).map Grid.toRows)
private def box27823_10_gram10_run0 : Option (Grid 12) := box27823_10_gram10_run0Rows.map Grid.ofRows
private theorem box27823_10_gram10_run0_eq : (box27823_10_gram9_left.bind (run row27823Orientation.signs 32 0x321021a8a2b481a4a1848193a182915284b182b142b132b1ba81a281b251b231923121b0b4903210a19491b3849381939053a182b15243b182b1b2514251b051502121b05310b210521091b881b354b150b1b251b051b031)) = box27823_10_gram10_run0 := by decide +kernel

private def box27823_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram10_run0.bind (run row27823Orientation.signs 12 0x321021a8a2b481a4a1848193a182915284b182b142b132b1))).map Grid.toRows)
private def box27823_10_gram10_run32 : Option (Grid 12) := box27823_10_gram10_run32Rows.map Grid.ofRows
private theorem box27823_10_gram10_run32_eq : (box27823_10_gram10_run0.bind (run row27823Orientation.signs 12 0x321021a8a2b481a4a1848193a182915284b182b142b132b1)) = box27823_10_gram10_run32 := by decide +kernel

private theorem box27823_10_gram10_run : box27823_10_gram9_left.bind (run row27823Orientation.signs 44 0x321021a8a2b481a4a1848193a182915284b182b142b132b1ba81a281b251b231923121b0b4903210a19491b3849381939053a182b15243b182b1b2514251b051502121b05310b210521091b881b354b150b1b251b051b031) = box27823_10_gram10_run32 :=
  run_from_eq row27823Orientation.signs 32 12 0x321021a8a2b481a4a1848193a182915284b182b142b132b1ba81a281b251b231923121b0b4903210a19491b3849381939053a182b15243b182b1b2514251b051502121b05310b210521091b881b354b150b1b251b051b031 box27823_10_gram10_run0_eq (box27823_10_gram10_run32_eq)

def box27823_10_gram10 : Tree 12 := .close 44 0x321021a8a2b481a4a1848193a182915284b182b142b132b1ba81a281b251b231923121b0b4903210a19491b3849381939053a182b15243b182b1b2514251b051502121b05310b210521091b881b354b150b1b251b051b031
private theorem box27823_10_gram10_checked : box27823_10_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram10_run (by decide +kernel)

private def box27823_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram9_right.bind (run row27823Orientation.signs 32 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1a981a381a281a041ba21321061a861b5a18465b2a194a37282b1a981a281b25121b0a194ba81a981b25121b03210819391b391b881b3b493849384b143b1b031))).map Grid.toRows)
private def box27823_10_gram11_run0 : Option (Grid 12) := box27823_10_gram11_run0Rows.map Grid.ofRows
private theorem box27823_10_gram11_run0_eq : (box27823_10_gram9_right.bind (run row27823Orientation.signs 32 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1a981a381a281a041ba21321061a861b5a18465b2a194a37282b1a981a281b25121b0a194ba81a981b25121b03210819391b391b881b3b493849384b143b1b031)) = box27823_10_gram11_run0 := by decide +kernel

private def box27823_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram11_run0.bind (run row27823Orientation.signs 12 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1))).map Grid.toRows)
private def box27823_10_gram11_run32 : Option (Grid 12) := box27823_10_gram11_run32Rows.map Grid.ofRows
private theorem box27823_10_gram11_run32_eq : (box27823_10_gram11_run0.bind (run row27823Orientation.signs 12 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1)) = box27823_10_gram11_run32 := by decide +kernel

private theorem box27823_10_gram11_run : box27823_10_gram9_right.bind (run row27823Orientation.signs 44 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1a981a381a281a041ba21321061a861b5a18465b2a194a37282b1a981a281b25121b0a194ba81a981b25121b03210819391b391b881b3b493849384b143b1b031) = box27823_10_gram11_run32 :=
  run_from_eq row27823Orientation.signs 32 12 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1a981a381a281a041ba21321061a861b5a18465b2a194a37282b1a981a281b25121b0a194ba81a981b25121b03210819391b391b881b3b493849384b143b1b031 box27823_10_gram11_run0_eq (box27823_10_gram11_run32_eq)

def box27823_10_gram11 : Tree 12 := .close 44 0xa81080b9b0a490a4a9b3a062a352a5b132b1a0b160b1b2a1a981a381a281a041ba21321061a861b5a18465b2a194a37282b1a981a281b25121b0a194ba81a981b25121b03210819391b391b881b3b493849384b143b1b031
private theorem box27823_10_gram11_checked : box27823_10_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram11_run (by decide +kernel)

def box27823_10_gram9 : Tree 12 := .split 2 0x98b391b3 1 11 (53155138969026) box27823_10_gram10 box27823_10_gram11
private theorem box27823_10_gram9_checked : box27823_10_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram9_run box27823_10_gram9_left_eq box27823_10_gram9_right_eq box27823_10_gram10_checked box27823_10_gram11_checked

def box27823_10_gram5 : Tree 12 := .split 2 0x502121b5 3 11 (-116584682165803) box27823_10_gram6 box27823_10_gram9
private theorem box27823_10_gram5_checked : box27823_10_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram5_run box27823_10_gram5_left_eq box27823_10_gram5_right_eq box27823_10_gram6_checked box27823_10_gram9_checked

private def box27823_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b1ba81b041))).map Grid.toRows)
private def box27823_10_gram12_run0 : Option (Grid 12) := box27823_10_gram12_run0Rows.map Grid.ofRows
private theorem box27823_10_gram12_run0_eq : (box27823_10_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b1ba81b041)) = box27823_10_gram12_run0 := by decide +kernel

private theorem box27823_10_gram12_run : box27823_10_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b1ba81b041) = box27823_10_gram12_run0 :=
  box27823_10_gram12_run0_eq

private def box27823_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram12_run0 0 0 3 11 (-116584682165803) false).map Grid.toRows)
private def box27823_10_gram12_left : Option (Grid 12) := box27823_10_gram12_leftRows.map Grid.ofRows
private theorem box27823_10_gram12_left_eq : splitChild? row27823Orientation.signs box27823_10_gram12_run0 0 0 3 11 (-116584682165803) false = box27823_10_gram12_left := by decide +kernel

private def box27823_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram12_run0 0 0 3 11 (-116584682165803) true).map Grid.toRows)
private def box27823_10_gram12_right : Option (Grid 12) := box27823_10_gram12_rightRows.map Grid.ofRows
private theorem box27823_10_gram12_right_eq : splitChild? row27823Orientation.signs box27823_10_gram12_run0 0 0 3 11 (-116584682165803) true = box27823_10_gram12_right := by decide +kernel

private def box27823_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram12_left.bind (run row27823Orientation.signs 25 0x321032a721a7a2b4a394a2b1a98142b021b04210a184b4938493b0414231403143b973b871b598b391b3b753b25343b1b031))).map Grid.toRows)
private def box27823_10_gram13_run0 : Option (Grid 12) := box27823_10_gram13_run0Rows.map Grid.ofRows
private theorem box27823_10_gram13_run0_eq : (box27823_10_gram12_left.bind (run row27823Orientation.signs 25 0x321032a721a7a2b4a394a2b1a98142b021b04210a184b4938493b0414231403143b973b871b598b391b3b753b25343b1b031)) = box27823_10_gram13_run0 := by decide +kernel

private theorem box27823_10_gram13_run : box27823_10_gram12_left.bind (run row27823Orientation.signs 25 0x321032a721a7a2b4a394a2b1a98142b021b04210a184b4938493b0414231403143b973b871b598b391b3b753b25343b1b031) = box27823_10_gram13_run0 :=
  box27823_10_gram13_run0_eq

def box27823_10_gram13 : Tree 12 := .close 25 0x321032a721a7a2b4a394a2b1a98142b021b04210a184b4938493b0414231403143b973b871b598b391b3b753b25343b1b031
private theorem box27823_10_gram13_checked : box27823_10_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram13_run (by decide +kernel)

private def box27823_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram12_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_10_gram14_run0 : Option (Grid 12) := box27823_10_gram14_run0Rows.map Grid.ofRows
private theorem box27823_10_gram14_run0_eq : (box27823_10_gram12_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_10_gram14_run0 := by decide +kernel

private theorem box27823_10_gram14_run : box27823_10_gram12_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_10_gram14_run0 :=
  box27823_10_gram14_run0_eq

private def box27823_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram14_run0 0 0 1 11 (84917868249522) false).map Grid.toRows)
private def box27823_10_gram14_left : Option (Grid 12) := box27823_10_gram14_leftRows.map Grid.ofRows
private theorem box27823_10_gram14_left_eq : splitChild? row27823Orientation.signs box27823_10_gram14_run0 0 0 1 11 (84917868249522) false = box27823_10_gram14_left := by decide +kernel

private def box27823_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram14_run0 0 0 1 11 (84917868249522) true).map Grid.toRows)
private def box27823_10_gram14_right : Option (Grid 12) := box27823_10_gram14_rightRows.map Grid.ofRows
private theorem box27823_10_gram14_right_eq : splitChild? row27823Orientation.signs box27823_10_gram14_run0 0 0 1 11 (84917868249522) true = box27823_10_gram14_right := by decide +kernel

private def box27823_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram14_left.bind (run row27823Orientation.signs 7 0xa186618464a821b5849384b143b1))).map Grid.toRows)
private def box27823_10_gram15_run0 : Option (Grid 12) := box27823_10_gram15_run0Rows.map Grid.ofRows
private theorem box27823_10_gram15_run0_eq : (box27823_10_gram14_left.bind (run row27823Orientation.signs 7 0xa186618464a821b5849384b143b1)) = box27823_10_gram15_run0 := by decide +kernel

private theorem box27823_10_gram15_run : box27823_10_gram14_left.bind (run row27823Orientation.signs 7 0xa186618464a821b5849384b143b1) = box27823_10_gram15_run0 :=
  box27823_10_gram15_run0_eq

private def box27823_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram15_run0 0 0 3 11 (-107366785835648) false).map Grid.toRows)
private def box27823_10_gram15_left : Option (Grid 12) := box27823_10_gram15_leftRows.map Grid.ofRows
private theorem box27823_10_gram15_left_eq : splitChild? row27823Orientation.signs box27823_10_gram15_run0 0 0 3 11 (-107366785835648) false = box27823_10_gram15_left := by decide +kernel

private def box27823_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_10_gram15_run0 0 0 3 11 (-107366785835648) true).map Grid.toRows)
private def box27823_10_gram15_right : Option (Grid 12) := box27823_10_gram15_rightRows.map Grid.ofRows
private theorem box27823_10_gram15_right_eq : splitChild? row27823Orientation.signs box27823_10_gram15_run0 0 0 3 11 (-107366785835648) true = box27823_10_gram15_right := by decide +kernel

private def box27823_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram15_left.bind (run row27823Orientation.signs 21 0x94a0a940a0949083a062a2b1a98160b4a184b49384938091b041403143b964a898b391b3849343b1b031))).map Grid.toRows)
private def box27823_10_gram16_run0 : Option (Grid 12) := box27823_10_gram16_run0Rows.map Grid.ofRows
private theorem box27823_10_gram16_run0_eq : (box27823_10_gram15_left.bind (run row27823Orientation.signs 21 0x94a0a940a0949083a062a2b1a98160b4a184b49384938091b041403143b964a898b391b3849343b1b031)) = box27823_10_gram16_run0 := by decide +kernel

private theorem box27823_10_gram16_run : box27823_10_gram15_left.bind (run row27823Orientation.signs 21 0x94a0a940a0949083a062a2b1a98160b4a184b49384938091b041403143b964a898b391b3849343b1b031) = box27823_10_gram16_run0 :=
  box27823_10_gram16_run0_eq

def box27823_10_gram16 : Tree 12 := .close 21 0x94a0a940a0949083a062a2b1a98160b4a184b49384938091b041403143b964a898b391b3849343b1b031
private theorem box27823_10_gram16_checked : box27823_10_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27823_10_gram16_run (by decide +kernel)

private def box27823_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram15_right.bind (run row27823Orientation.signs 15 0x913090a491b3a062a2b160b1a98121b091b861a8a18498b391b381b3b031))).map Grid.toRows)
private def box27823_10_gram17_run0 : Option (Grid 12) := box27823_10_gram17_run0Rows.map Grid.ofRows
private theorem box27823_10_gram17_run0_eq : (box27823_10_gram15_right.bind (run row27823Orientation.signs 15 0x913090a491b3a062a2b160b1a98121b091b861a8a18498b391b381b3b031)) = box27823_10_gram17_run0 := by decide +kernel

private theorem box27823_10_gram17_run : box27823_10_gram15_right.bind (run row27823Orientation.signs 15 0x913090a491b3a062a2b160b1a98121b091b861a8a18498b391b381b3b031) = box27823_10_gram17_run0 :=
  box27823_10_gram17_run0_eq

def box27823_10_gram17 : Tree 12 := .close 15 0x913090a491b3a062a2b160b1a98121b091b861a8a18498b391b381b3b031
private theorem box27823_10_gram17_checked : box27823_10_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram17_run (by decide +kernel)

def box27823_10_gram15 : Tree 12 := .split 7 0xa186618464a821b5849384b143b1 3 11 (-107366785835648) box27823_10_gram16 box27823_10_gram17
private theorem box27823_10_gram15_checked : box27823_10_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram15_run box27823_10_gram15_left_eq box27823_10_gram15_right_eq box27823_10_gram16_checked box27823_10_gram17_checked

private def box27823_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram14_right.bind (run row27823Orientation.signs 30 0x913090a4a9b39083a062a2b0a31080a4a0949083a0628091a2b0a394a094a062a2b1a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031))).map Grid.toRows)
private def box27823_10_gram18_run0 : Option (Grid 12) := box27823_10_gram18_run0Rows.map Grid.ofRows
private theorem box27823_10_gram18_run0_eq : (box27823_10_gram14_right.bind (run row27823Orientation.signs 30 0x913090a4a9b39083a062a2b0a31080a4a0949083a0628091a2b0a394a094a062a2b1a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031)) = box27823_10_gram18_run0 := by decide +kernel

private theorem box27823_10_gram18_run : box27823_10_gram14_right.bind (run row27823Orientation.signs 30 0x913090a4a9b39083a062a2b0a31080a4a0949083a0628091a2b0a394a094a062a2b1a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031) = box27823_10_gram18_run0 :=
  box27823_10_gram18_run0_eq

def box27823_10_gram18 : Tree 12 := .close 30 0x913090a4a9b39083a062a2b0a31080a4a0949083a0628091a2b0a394a094a062a2b1a98160b4a1844031a1b864a891b3b493849343b1ba81b041b031
private theorem box27823_10_gram18_checked : box27823_10_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram18_run (by decide +kernel)

def box27823_10_gram14 : Tree 12 := .split 1 0x98b3 1 11 (84917868249522) box27823_10_gram15 box27823_10_gram18
private theorem box27823_10_gram14_checked : box27823_10_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram14_run box27823_10_gram14_left_eq box27823_10_gram14_right_eq box27823_10_gram15_checked box27823_10_gram18_checked

def box27823_10_gram12 : Tree 12 := .split 4 0x61b884b1ba81b041 3 11 (-116584682165803) box27823_10_gram13 box27823_10_gram14
private theorem box27823_10_gram12_checked : box27823_10_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram12_run box27823_10_gram12_left_eq box27823_10_gram12_right_eq box27823_10_gram13_checked box27823_10_gram14_checked

def box27823_10_gram4 : Tree 12 := .split 0 0x0 1 11 (69036503609274) box27823_10_gram5 box27823_10_gram12
private theorem box27823_10_gram4_checked : box27823_10_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_10_gram4_run box27823_10_gram4_left_eq box27823_10_gram4_right_eq box27823_10_gram5_checked box27823_10_gram12_checked

def box27823_10_gram2 : Tree 12 := .split 1 0x21b5 3 11 (-135020474826113) box27823_10_gram3 box27823_10_gram4
private theorem box27823_10_gram2_checked : box27823_10_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram2_run box27823_10_gram2_left_eq box27823_10_gram2_right_eq box27823_10_gram3_checked box27823_10_gram4_checked

private def box27823_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram1_right.bind (run row27823Orientation.signs 32 0x312032a721a7a2b4a394a1848493a981a28142b02150421042a6a18498b3b49350b140312150b31073b8a1b864a871b5b1848493914398b184b143b150b1ba81b781b041b031))).map Grid.toRows)
private def box27823_10_gram19_run0 : Option (Grid 12) := box27823_10_gram19_run0Rows.map Grid.ofRows
private theorem box27823_10_gram19_run0_eq : (box27823_10_gram1_right.bind (run row27823Orientation.signs 32 0x312032a721a7a2b4a394a1848493a981a28142b02150421042a6a18498b3b49350b140312150b31073b8a1b864a871b5b1848493914398b184b143b150b1ba81b781b041b031)) = box27823_10_gram19_run0 := by decide +kernel

private def box27823_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_10_gram19_run0.bind (run row27823Orientation.signs 3 0x312032a721a7))).map Grid.toRows)
private def box27823_10_gram19_run32 : Option (Grid 12) := box27823_10_gram19_run32Rows.map Grid.ofRows
private theorem box27823_10_gram19_run32_eq : (box27823_10_gram19_run0.bind (run row27823Orientation.signs 3 0x312032a721a7)) = box27823_10_gram19_run32 := by decide +kernel

private theorem box27823_10_gram19_run : box27823_10_gram1_right.bind (run row27823Orientation.signs 35 0x312032a721a7a2b4a394a1848493a981a28142b02150421042a6a18498b3b49350b140312150b31073b8a1b864a871b5b1848493914398b184b143b150b1ba81b781b041b031) = box27823_10_gram19_run32 :=
  run_from_eq row27823Orientation.signs 32 3 0x312032a721a7a2b4a394a1848493a981a28142b02150421042a6a18498b3b49350b140312150b31073b8a1b864a871b5b1848493914398b184b143b150b1ba81b781b041b031 box27823_10_gram19_run0_eq (box27823_10_gram19_run32_eq)

def box27823_10_gram19 : Tree 12 := .close 35 0x312032a721a7a2b4a394a1848493a981a28142b02150421042a6a18498b3b49350b140312150b31073b8a1b864a871b5b1848493914398b184b143b150b1ba81b781b041b031
private theorem box27823_10_gram19_checked : box27823_10_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_10_gram19_run (by decide +kernel)

def box27823_10_gram1 : Tree 12 := .split 3 0x73b8b753b253 1 11 (100799232889770) box27823_10_gram2 box27823_10_gram19
theorem box27823_10_gram1_checked : box27823_10_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_10_gram1_run box27823_10_gram1_left_eq box27823_10_gram1_right_eq box27823_10_gram2_checked box27823_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
