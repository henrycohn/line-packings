module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram41_right.bind (run row27136Orientation.signs 2 0xa194a974))).map Grid.toRows)
private def box27136_13_gram51_run0 : Option (Grid 12) := box27136_13_gram51_run0Rows.map Grid.ofRows
private theorem box27136_13_gram51_run0_eq : (box27136_13_gram41_right.bind (run row27136Orientation.signs 2 0xa194a974)) = box27136_13_gram51_run0 := by decide +kernel

private theorem box27136_13_gram51_run : box27136_13_gram41_right.bind (run row27136Orientation.signs 2 0xa194a974) = box27136_13_gram51_run0 :=
  box27136_13_gram51_run0_eq

private def box27136_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram51_run0 0 0 3 7 (131401637969664) false).map Grid.toRows)
private def box27136_13_gram51_left : Option (Grid 12) := box27136_13_gram51_leftRows.map Grid.ofRows
private theorem box27136_13_gram51_left_eq : splitChild? row27136Orientation.signs box27136_13_gram51_run0 0 0 3 7 (131401637969664) false = box27136_13_gram51_left := by decide +kernel

private def box27136_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram51_run0 0 0 3 7 (131401637969664) true).map Grid.toRows)
private def box27136_13_gram51_right : Option (Grid 12) := box27136_13_gram51_rightRows.map Grid.ofRows
private theorem box27136_13_gram51_right_eq : splitChild? row27136Orientation.signs box27136_13_gram51_run0 0 0 3 7 (131401637969664) true = box27136_13_gram51_right := by decide +kernel

private theorem box27136_13_gram52_run : box27136_13_gram51_left.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram51_left :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram51_left

private def box27136_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram51_left 0 0 4 7 (-61959734948967) false).map Grid.toRows)
private def box27136_13_gram52_left : Option (Grid 12) := box27136_13_gram52_leftRows.map Grid.ofRows
private theorem box27136_13_gram52_left_eq : splitChild? row27136Orientation.signs box27136_13_gram51_left 0 0 4 7 (-61959734948967) false = box27136_13_gram52_left := by decide +kernel

private def box27136_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram51_left 0 0 4 7 (-61959734948967) true).map Grid.toRows)
private def box27136_13_gram52_right : Option (Grid 12) := box27136_13_gram52_rightRows.map Grid.ofRows
private theorem box27136_13_gram52_right_eq : splitChild? row27136Orientation.signs box27136_13_gram51_left 0 0 4 7 (-61959734948967) true = box27136_13_gram52_right := by decide +kernel

private def box27136_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram52_left.bind (run row27136Orientation.signs 3 0x71a4a0949374))).map Grid.toRows)
private def box27136_13_gram53_run0 : Option (Grid 12) := box27136_13_gram53_run0Rows.map Grid.ofRows
private theorem box27136_13_gram53_run0_eq : (box27136_13_gram52_left.bind (run row27136Orientation.signs 3 0x71a4a0949374)) = box27136_13_gram53_run0 := by decide +kernel

private theorem box27136_13_gram53_run : box27136_13_gram52_left.bind (run row27136Orientation.signs 3 0x71a4a0949374) = box27136_13_gram53_run0 :=
  box27136_13_gram53_run0_eq

private def box27136_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram53_run0 0 0 3 7 (125861755979242) false).map Grid.toRows)
private def box27136_13_gram53_left : Option (Grid 12) := box27136_13_gram53_leftRows.map Grid.ofRows
private theorem box27136_13_gram53_left_eq : splitChild? row27136Orientation.signs box27136_13_gram53_run0 0 0 3 7 (125861755979242) false = box27136_13_gram53_left := by decide +kernel

private def box27136_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram53_run0 0 0 3 7 (125861755979242) true).map Grid.toRows)
private def box27136_13_gram53_right : Option (Grid 12) := box27136_13_gram53_rightRows.map Grid.ofRows
private theorem box27136_13_gram53_right_eq : splitChild? row27136Orientation.signs box27136_13_gram53_run0 0 0 3 7 (125861755979242) true = box27136_13_gram53_right := by decide +kernel

private def box27136_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram53_left.bind (run row27136Orientation.signs 32 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9b498b198b296b1a59084a974a37493749174b9a38473b073ba5381439781928184718271ba5121808270a340b198a174a074b083b97384738173807371437043))).map Grid.toRows)
private def box27136_13_gram54_run0 : Option (Grid 12) := box27136_13_gram54_run0Rows.map Grid.ofRows
private theorem box27136_13_gram54_run0_eq : (box27136_13_gram53_left.bind (run row27136Orientation.signs 32 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9b498b198b296b1a59084a974a37493749174b9a38473b073ba5381439781928184718271ba5121808270a340b198a174a074b083b97384738173807371437043)) = box27136_13_gram54_run0 := by decide +kernel

private def box27136_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram54_run0.bind (run row27136Orientation.signs 10 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9))).map Grid.toRows)
private def box27136_13_gram54_run32 : Option (Grid 12) := box27136_13_gram54_run32Rows.map Grid.ofRows
private theorem box27136_13_gram54_run32_eq : (box27136_13_gram54_run0.bind (run row27136Orientation.signs 10 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9)) = box27136_13_gram54_run32 := by decide +kernel

private theorem box27136_13_gram54_run : box27136_13_gram53_left.bind (run row27136Orientation.signs 42 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9b498b198b296b1a59084a974a37493749174b9a38473b073ba5381439781928184718271ba5121808270a340b198a174a074b083b97384738173807371437043) = box27136_13_gram54_run32 :=
  run_from_eq row27136Orientation.signs 32 10 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9b498b198b296b1a59084a974a37493749174b9a38473b073ba5381439781928184718271ba5121808270a340b198a174a074b083b97384738173807371437043 box27136_13_gram54_run0_eq (box27136_13_gram54_run32_eq)

def box27136_13_gram54 : Tree 12 := .close 42 0xba74b4a3ba51b721b7a0b4a02180ba40b3a9b0a9b498b198b296b1a59084a974a37493749174b9a38473b073ba5381439781928184718271ba5121808270a340b198a174a074b083b97384738173807371437043
private theorem box27136_13_gram54_checked : box27136_13_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram54_run (by decide +kernel)

private def box27136_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram53_right.bind (run row27136Orientation.signs 3 0xb97393748473))).map Grid.toRows)
private def box27136_13_gram55_run0 : Option (Grid 12) := box27136_13_gram55_run0Rows.map Grid.ofRows
private theorem box27136_13_gram55_run0_eq : (box27136_13_gram53_right.bind (run row27136Orientation.signs 3 0xb97393748473)) = box27136_13_gram55_run0 := by decide +kernel

private theorem box27136_13_gram55_run : box27136_13_gram53_right.bind (run row27136Orientation.signs 3 0xb97393748473) = box27136_13_gram55_run0 :=
  box27136_13_gram55_run0_eq

private def box27136_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram55_run0 0 0 4 7 (-65387479233631) false).map Grid.toRows)
private def box27136_13_gram55_left : Option (Grid 12) := box27136_13_gram55_leftRows.map Grid.ofRows
private theorem box27136_13_gram55_left_eq : splitChild? row27136Orientation.signs box27136_13_gram55_run0 0 0 4 7 (-65387479233631) false = box27136_13_gram55_left := by decide +kernel

private def box27136_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram55_run0 0 0 4 7 (-65387479233631) true).map Grid.toRows)
private def box27136_13_gram55_right : Option (Grid 12) := box27136_13_gram55_rightRows.map Grid.ofRows
private theorem box27136_13_gram55_right_eq : splitChild? row27136Orientation.signs box27136_13_gram55_run0 0 0 4 7 (-65387479233631) true = box27136_13_gram55_right := by decide +kernel

private def box27136_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram55_left.bind (run row27136Orientation.signs 5 0x92767692639471949374))).map Grid.toRows)
private def box27136_13_gram56_run0 : Option (Grid 12) := box27136_13_gram56_run0Rows.map Grid.ofRows
private theorem box27136_13_gram56_run0_eq : (box27136_13_gram55_left.bind (run row27136Orientation.signs 5 0x92767692639471949374)) = box27136_13_gram56_run0 := by decide +kernel

private theorem box27136_13_gram56_run : box27136_13_gram55_left.bind (run row27136Orientation.signs 5 0x92767692639471949374) = box27136_13_gram56_run0 :=
  box27136_13_gram56_run0_eq

private def box27136_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram56_run0 0 0 3 7 (128631696974453) false).map Grid.toRows)
private def box27136_13_gram56_left : Option (Grid 12) := box27136_13_gram56_leftRows.map Grid.ofRows
private theorem box27136_13_gram56_left_eq : splitChild? row27136Orientation.signs box27136_13_gram56_run0 0 0 3 7 (128631696974453) false = box27136_13_gram56_left := by decide +kernel

private def box27136_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram56_run0 0 0 3 7 (128631696974453) true).map Grid.toRows)
private def box27136_13_gram56_right : Option (Grid 12) := box27136_13_gram56_rightRows.map Grid.ofRows
private theorem box27136_13_gram56_right_eq : splitChild? row27136Orientation.signs box27136_13_gram56_run0 0 0 3 7 (128631696974453) true = box27136_13_gram56_right := by decide +kernel

private def box27136_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram56_left.bind (run row27136Orientation.signs 29 0xb2a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba51a8412180a340b198a974a1749174a07482738173807371437043))).map Grid.toRows)
private def box27136_13_gram57_run0 : Option (Grid 12) := box27136_13_gram57_run0Rows.map Grid.ofRows
private theorem box27136_13_gram57_run0_eq : (box27136_13_gram56_left.bind (run row27136Orientation.signs 29 0xb2a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba51a8412180a340b198a974a1749174a07482738173807371437043)) = box27136_13_gram57_run0 := by decide +kernel

private theorem box27136_13_gram57_run : box27136_13_gram56_left.bind (run row27136Orientation.signs 29 0xb2a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba51a8412180a340b198a974a1749174a07482738173807371437043) = box27136_13_gram57_run0 :=
  box27136_13_gram57_run0_eq

def box27136_13_gram57 : Tree 12 := .close 29 0xb2a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba51a8412180a340b198a974a1749174a07482738173807371437043
private theorem box27136_13_gram57_checked : box27136_13_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram57_run (by decide +kernel)

private def box27136_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram56_right.bind (run row27136Orientation.signs 27 0x706276a960a9a697a6b3ba537692978192818271ba51a341219063a9b198a697a974a3749374a1749174a07490749783817371437043))).map Grid.toRows)
private def box27136_13_gram58_run0 : Option (Grid 12) := box27136_13_gram58_run0Rows.map Grid.ofRows
private theorem box27136_13_gram58_run0_eq : (box27136_13_gram56_right.bind (run row27136Orientation.signs 27 0x706276a960a9a697a6b3ba537692978192818271ba51a341219063a9b198a697a974a3749374a1749174a07490749783817371437043)) = box27136_13_gram58_run0 := by decide +kernel

private theorem box27136_13_gram58_run : box27136_13_gram56_right.bind (run row27136Orientation.signs 27 0x706276a960a9a697a6b3ba537692978192818271ba51a341219063a9b198a697a974a3749374a1749174a07490749783817371437043) = box27136_13_gram58_run0 :=
  box27136_13_gram58_run0_eq

def box27136_13_gram58 : Tree 12 := .close 27 0x706276a960a9a697a6b3ba537692978192818271ba51a341219063a9b198a697a974a3749374a1749174a07490749783817371437043
private theorem box27136_13_gram58_checked : box27136_13_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram58_run (by decide +kernel)

def box27136_13_gram56 : Tree 12 := .split 5 0x92767692639471949374 3 7 (128631696974453) box27136_13_gram57 box27136_13_gram58
private theorem box27136_13_gram56_checked : box27136_13_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram56_run box27136_13_gram56_left_eq box27136_13_gram56_right_eq box27136_13_gram57_checked box27136_13_gram58_checked

private def box27136_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram55_right.bind (run row27136Orientation.signs 32 0xba74ba51b721b4a02180b7a8b0a8b498b198b296b1a5a874b9a38473ba538143928184718271ba5121808270a840a340b198b087a974a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_13_gram59_run0 : Option (Grid 12) := box27136_13_gram59_run0Rows.map Grid.ofRows
private theorem box27136_13_gram59_run0_eq : (box27136_13_gram55_right.bind (run row27136Orientation.signs 32 0xba74ba51b721b4a02180b7a8b0a8b498b198b296b1a5a874b9a38473ba538143928184718271ba5121808270a840a340b198b087a974a1749174a0748173807371437043)) = box27136_13_gram59_run0 := by decide +kernel

private def box27136_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram59_run0.bind (run row27136Orientation.signs 2 0xba74ba51))).map Grid.toRows)
private def box27136_13_gram59_run32 : Option (Grid 12) := box27136_13_gram59_run32Rows.map Grid.ofRows
private theorem box27136_13_gram59_run32_eq : (box27136_13_gram59_run0.bind (run row27136Orientation.signs 2 0xba74ba51)) = box27136_13_gram59_run32 := by decide +kernel

private theorem box27136_13_gram59_run : box27136_13_gram55_right.bind (run row27136Orientation.signs 34 0xba74ba51b721b4a02180b7a8b0a8b498b198b296b1a5a874b9a38473ba538143928184718271ba5121808270a840a340b198b087a974a1749174a0748173807371437043) = box27136_13_gram59_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0xba74ba51b721b4a02180b7a8b0a8b498b198b296b1a5a874b9a38473ba538143928184718271ba5121808270a840a340b198b087a974a1749174a0748173807371437043 box27136_13_gram59_run0_eq (box27136_13_gram59_run32_eq)

def box27136_13_gram59 : Tree 12 := .close 34 0xba74ba51b721b4a02180b7a8b0a8b498b198b296b1a5a874b9a38473ba538143928184718271ba5121808270a840a340b198b087a974a1749174a0748173807371437043
private theorem box27136_13_gram59_checked : box27136_13_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram59_run (by decide +kernel)

def box27136_13_gram55 : Tree 12 := .split 3 0xb97393748473 4 7 (-65387479233631) box27136_13_gram56 box27136_13_gram59
private theorem box27136_13_gram55_checked : box27136_13_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram55_run box27136_13_gram55_left_eq box27136_13_gram55_right_eq box27136_13_gram56_checked box27136_13_gram59_checked

def box27136_13_gram53 : Tree 12 := .split 3 0x71a4a0949374 3 7 (125861755979242) box27136_13_gram54 box27136_13_gram55
private theorem box27136_13_gram53_checked : box27136_13_gram53.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram53_run box27136_13_gram53_left_eq box27136_13_gram53_right_eq box27136_13_gram54_checked box27136_13_gram55_checked

private def box27136_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram52_right.bind (run row27136Orientation.signs 28 0xb1a5ba43b4a0b498b398b1989374b9a3ba539781ba51b198b1a5a374b0738143b9828271a340a0748473a0318430a174b083807371437043))).map Grid.toRows)
private def box27136_13_gram60_run0 : Option (Grid 12) := box27136_13_gram60_run0Rows.map Grid.ofRows
private theorem box27136_13_gram60_run0_eq : (box27136_13_gram52_right.bind (run row27136Orientation.signs 28 0xb1a5ba43b4a0b498b398b1989374b9a3ba539781ba51b198b1a5a374b0738143b9828271a340a0748473a0318430a174b083807371437043)) = box27136_13_gram60_run0 := by decide +kernel

private theorem box27136_13_gram60_run : box27136_13_gram52_right.bind (run row27136Orientation.signs 28 0xb1a5ba43b4a0b498b398b1989374b9a3ba539781ba51b198b1a5a374b0738143b9828271a340a0748473a0318430a174b083807371437043) = box27136_13_gram60_run0 :=
  box27136_13_gram60_run0_eq

def box27136_13_gram60 : Tree 12 := .close 28 0xb1a5ba43b4a0b498b398b1989374b9a3ba539781ba51b198b1a5a374b0738143b9828271a340a0748473a0318430a174b083807371437043
private theorem box27136_13_gram60_checked : box27136_13_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram60_run (by decide +kernel)

def box27136_13_gram52 : Tree 12 := .split 0 0x0 4 7 (-61959734948967) box27136_13_gram53 box27136_13_gram60
private theorem box27136_13_gram52_checked : box27136_13_gram52.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram52_run box27136_13_gram52_left_eq box27136_13_gram52_right_eq box27136_13_gram53_checked box27136_13_gram60_checked

private def box27136_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram51_right.bind (run row27136Orientation.signs 6 0x6072a0416394937482737043))).map Grid.toRows)
private def box27136_13_gram61_run0 : Option (Grid 12) := box27136_13_gram61_run0Rows.map Grid.ofRows
private theorem box27136_13_gram61_run0_eq : (box27136_13_gram51_right.bind (run row27136Orientation.signs 6 0x6072a0416394937482737043)) = box27136_13_gram61_run0 := by decide +kernel

private theorem box27136_13_gram61_run : box27136_13_gram51_right.bind (run row27136Orientation.signs 6 0x6072a0416394937482737043) = box27136_13_gram61_run0 :=
  box27136_13_gram61_run0_eq

private def box27136_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram61_run0 0 0 4 7 (-61959734948967) false).map Grid.toRows)
private def box27136_13_gram61_left : Option (Grid 12) := box27136_13_gram61_leftRows.map Grid.ofRows
private theorem box27136_13_gram61_left_eq : splitChild? row27136Orientation.signs box27136_13_gram61_run0 0 0 4 7 (-61959734948967) false = box27136_13_gram61_left := by decide +kernel

private def box27136_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram61_run0 0 0 4 7 (-61959734948967) true).map Grid.toRows)
private def box27136_13_gram61_right : Option (Grid 12) := box27136_13_gram61_rightRows.map Grid.ofRows
private theorem box27136_13_gram61_right_eq : splitChild? row27136Orientation.signs box27136_13_gram61_run0 0 0 4 7 (-61959734948967) true = box27136_13_gram61_right := by decide +kernel

private def box27136_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram61_left.bind (run row27136Orientation.signs 23 0x4280927676929271219090438043b0629781927182712190218071946094a3749374917490748473807371437043))).map Grid.toRows)
private def box27136_13_gram62_run0 : Option (Grid 12) := box27136_13_gram62_run0Rows.map Grid.ofRows
private theorem box27136_13_gram62_run0_eq : (box27136_13_gram61_left.bind (run row27136Orientation.signs 23 0x4280927676929271219090438043b0629781927182712190218071946094a3749374917490748473807371437043)) = box27136_13_gram62_run0 := by decide +kernel

private theorem box27136_13_gram62_run : box27136_13_gram61_left.bind (run row27136Orientation.signs 23 0x4280927676929271219090438043b0629781927182712190218071946094a3749374917490748473807371437043) = box27136_13_gram62_run0 :=
  box27136_13_gram62_run0_eq

private def box27136_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram62_run0 0 0 3 7 (136941519960086) false).map Grid.toRows)
private def box27136_13_gram62_left : Option (Grid 12) := box27136_13_gram62_leftRows.map Grid.ofRows
private theorem box27136_13_gram62_left_eq : splitChild? row27136Orientation.signs box27136_13_gram62_run0 0 0 3 7 (136941519960086) false = box27136_13_gram62_left := by decide +kernel

private def box27136_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram62_run0 0 0 3 7 (136941519960086) true).map Grid.toRows)
private def box27136_13_gram62_right : Option (Grid 12) := box27136_13_gram62_rightRows.map Grid.ofRows
private theorem box27136_13_gram62_right_eq : splitChild? row27136Orientation.signs box27136_13_gram62_run0 0 0 3 7 (136941519960086) true = box27136_13_gram62_right := by decide +kernel

private def box27136_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram62_left.bind (run row27136Orientation.signs 22 0x9276769292712190927676929271219092767692927121909276b9a3769292712190a9749174978371433270))).map Grid.toRows)
private def box27136_13_gram63_run0 : Option (Grid 12) := box27136_13_gram63_run0Rows.map Grid.ofRows
private theorem box27136_13_gram63_run0_eq : (box27136_13_gram62_left.bind (run row27136Orientation.signs 22 0x9276769292712190927676929271219092767692927121909276b9a3769292712190a9749174978371433270)) = box27136_13_gram63_run0 := by decide +kernel

private theorem box27136_13_gram63_run : box27136_13_gram62_left.bind (run row27136Orientation.signs 22 0x9276769292712190927676929271219092767692927121909276b9a3769292712190a9749174978371433270) = box27136_13_gram63_run0 :=
  box27136_13_gram63_run0_eq

private def box27136_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram63_run0 0 0 4 7 (-65387479233631) false).map Grid.toRows)
private def box27136_13_gram63_left : Option (Grid 12) := box27136_13_gram63_leftRows.map Grid.ofRows
private theorem box27136_13_gram63_left_eq : splitChild? row27136Orientation.signs box27136_13_gram63_run0 0 0 4 7 (-65387479233631) false = box27136_13_gram63_left := by decide +kernel

private def box27136_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram63_run0 0 0 4 7 (-65387479233631) true).map Grid.toRows)
private def box27136_13_gram63_right : Option (Grid 12) := box27136_13_gram63_rightRows.map Grid.ofRows
private theorem box27136_13_gram63_right_eq : splitChild? row27136Orientation.signs box27136_13_gram63_run0 0 0 4 7 (-65387479233631) true = box27136_13_gram63_right := by decide +kernel

private def box27136_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram63_left.bind (run row27136Orientation.signs 16 0x706276a960a9a697a6b3ba53978163a9a6977194a974a3749374a07481737143))).map Grid.toRows)
private def box27136_13_gram64_run0 : Option (Grid 12) := box27136_13_gram64_run0Rows.map Grid.ofRows
private theorem box27136_13_gram64_run0_eq : (box27136_13_gram63_left.bind (run row27136Orientation.signs 16 0x706276a960a9a697a6b3ba53978163a9a6977194a974a3749374a07481737143)) = box27136_13_gram64_run0 := by decide +kernel

private theorem box27136_13_gram64_run : box27136_13_gram63_left.bind (run row27136Orientation.signs 16 0x706276a960a9a697a6b3ba53978163a9a6977194a974a3749374a07481737143) = box27136_13_gram64_run0 :=
  box27136_13_gram64_run0_eq

def box27136_13_gram64 : Tree 12 := .close 16 0x706276a960a9a697a6b3ba53978163a9a6977194a974a3749374a07481737143
private theorem box27136_13_gram64_checked : box27136_13_gram64.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram64_run (by decide +kernel)

private def box27136_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram63_right.bind (run row27136Orientation.signs 32 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3a690762060a9a697b296a6b3b9a3b0a3ba5376929271ba5142312190637063a9b198a6979276b1a5a974a374a1749174a0749074817371437692607292712190))).map Grid.toRows)
private def box27136_13_gram65_run0 : Option (Grid 12) := box27136_13_gram65_run0Rows.map Grid.ofRows
private theorem box27136_13_gram65_run0_eq : (box27136_13_gram63_right.bind (run row27136Orientation.signs 32 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3a690762060a9a697b296a6b3b9a3b0a3ba5376929271ba5142312190637063a9b198a6979276b1a5a974a374a1749174a0749074817371437692607292712190)) = box27136_13_gram65_run0 := by decide +kernel

private def box27136_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram65_run0.bind (run row27136Orientation.signs 18 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3))).map Grid.toRows)
private def box27136_13_gram65_run32 : Option (Grid 12) := box27136_13_gram65_run32Rows.map Grid.ofRows
private theorem box27136_13_gram65_run32_eq : (box27136_13_gram65_run0.bind (run row27136Orientation.signs 18 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3)) = box27136_13_gram65_run32 := by decide +kernel

private theorem box27136_13_gram65_run : box27136_13_gram63_right.bind (run row27136Orientation.signs 50 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3a690762060a9a697b296a6b3b9a3b0a3ba5376929271ba5142312190637063a9b198a6979276b1a5a974a374a1749174a0749074817371437692607292712190) = box27136_13_gram65_run32 :=
  run_from_eq row27136Orientation.signs 32 18 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3a690762060a9a697b296a6b3b9a3b0a3ba5376929271ba5142312190637063a9b198a6979276b1a5a974a374a1749174a0749074817371437692607292712190 box27136_13_gram65_run0_eq (box27136_13_gram65_run32_eq)

def box27136_13_gram65 : Tree 12 := .close 50 0x20b6b296b096609464726072706292712190762076a960a942a7a69764979276a274a2b3a690762060a9a697b296a6b3b9a3b0a3ba5376929271ba5142312190637063a9b198a6979276b1a5a974a374a1749174a0749074817371437692607292712190
private theorem box27136_13_gram65_checked : box27136_13_gram65.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram65_run (by decide +kernel)

def box27136_13_gram63 : Tree 12 := .split 22 0x9276769292712190927676929271219092767692927121909276b9a3769292712190a9749174978371433270 4 7 (-65387479233631) box27136_13_gram64 box27136_13_gram65
private theorem box27136_13_gram63_checked : box27136_13_gram63.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram63_run box27136_13_gram63_left_eq box27136_13_gram63_right_eq box27136_13_gram64_checked box27136_13_gram65_checked

private def box27136_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram62_right.bind (run row27136Orientation.signs 30 0xa29792b6b296a296a974a6b3b9a3b2a3ba53978192818271219092703270a94063a9a697a974a3749374a2749174a074907442738173974371437043))).map Grid.toRows)
private def box27136_13_gram66_run0 : Option (Grid 12) := box27136_13_gram66_run0Rows.map Grid.ofRows
private theorem box27136_13_gram66_run0_eq : (box27136_13_gram62_right.bind (run row27136Orientation.signs 30 0xa29792b6b296a296a974a6b3b9a3b2a3ba53978192818271219092703270a94063a9a697a974a3749374a2749174a074907442738173974371437043)) = box27136_13_gram66_run0 := by decide +kernel

private theorem box27136_13_gram66_run : box27136_13_gram62_right.bind (run row27136Orientation.signs 30 0xa29792b6b296a296a974a6b3b9a3b2a3ba53978192818271219092703270a94063a9a697a974a3749374a2749174a074907442738173974371437043) = box27136_13_gram66_run0 :=
  box27136_13_gram66_run0_eq

def box27136_13_gram66 : Tree 12 := .close 30 0xa29792b6b296a296a974a6b3b9a3b2a3ba53978192818271219092703270a94063a9a697a974a3749374a2749174a074907442738173974371437043
private theorem box27136_13_gram66_checked : box27136_13_gram66.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram66_run (by decide +kernel)

def box27136_13_gram62 : Tree 12 := .split 23 0x4280927676929271219090438043b0629781927182712190218071946094a3749374917490748473807371437043 3 7 (136941519960086) box27136_13_gram63 box27136_13_gram66
private theorem box27136_13_gram62_checked : box27136_13_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram62_run box27136_13_gram62_left_eq box27136_13_gram62_right_eq box27136_13_gram63_checked box27136_13_gram66_checked

private theorem box27136_13_gram67_run : box27136_13_gram61_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram61_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram61_right

private def box27136_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram61_right 0 0 3 7 (136941519960086) false).map Grid.toRows)
private def box27136_13_gram67_left : Option (Grid 12) := box27136_13_gram67_leftRows.map Grid.ofRows
private theorem box27136_13_gram67_left_eq : splitChild? row27136Orientation.signs box27136_13_gram61_right 0 0 3 7 (136941519960086) false = box27136_13_gram67_left := by decide +kernel

private def box27136_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram61_right 0 0 3 7 (136941519960086) true).map Grid.toRows)
private def box27136_13_gram67_right : Option (Grid 12) := box27136_13_gram67_rightRows.map Grid.ofRows
private theorem box27136_13_gram67_right_eq : splitChild? row27136Orientation.signs box27136_13_gram61_right 0 0 3 7 (136941519960086) true = box27136_13_gram67_right := by decide +kernel

private def box27136_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram67_left.bind (run row27136Orientation.signs 3 0x847382733270))).map Grid.toRows)
private def box27136_13_gram68_run0 : Option (Grid 12) := box27136_13_gram68_run0Rows.map Grid.ofRows
private theorem box27136_13_gram68_run0_eq : (box27136_13_gram67_left.bind (run row27136Orientation.signs 3 0x847382733270)) = box27136_13_gram68_run0 := by decide +kernel

private theorem box27136_13_gram68_run : box27136_13_gram67_left.bind (run row27136Orientation.signs 3 0x847382733270) = box27136_13_gram68_run0 :=
  box27136_13_gram68_run0_eq

private def box27136_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram68_run0 0 0 4 7 (-58531990664303) false).map Grid.toRows)
private def box27136_13_gram68_left : Option (Grid 12) := box27136_13_gram68_leftRows.map Grid.ofRows
private theorem box27136_13_gram68_left_eq : splitChild? row27136Orientation.signs box27136_13_gram68_run0 0 0 4 7 (-58531990664303) false = box27136_13_gram68_left := by decide +kernel

private def box27136_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram68_run0 0 0 4 7 (-58531990664303) true).map Grid.toRows)
private def box27136_13_gram68_right : Option (Grid 12) := box27136_13_gram68_rightRows.map Grid.ofRows
private theorem box27136_13_gram68_right_eq : splitChild? row27136Orientation.signs box27136_13_gram68_run0 0 0 4 7 (-58531990664303) true = box27136_13_gram68_right := by decide +kernel

private def box27136_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram68_left.bind (run row27136Orientation.signs 32 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271ba51a3412180637063a960a9b198a6979276a974a1748173714380437692b9826072978192818271218071408130b1a5a3749174a07490748473807371437043))).map Grid.toRows)
private def box27136_13_gram69_run0 : Option (Grid 12) := box27136_13_gram69_run0Rows.map Grid.ofRows
private theorem box27136_13_gram69_run0_eq : (box27136_13_gram68_left.bind (run row27136Orientation.signs 32 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271ba51a3412180637063a960a9b198a6979276a974a1748173714380437692b9826072978192818271218071408130b1a5a3749174a07490748473807371437043)) = box27136_13_gram69_run0 := by decide +kernel

private def box27136_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram69_run0.bind (run row27136Orientation.signs 26 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271))).map Grid.toRows)
private def box27136_13_gram69_run32 : Option (Grid 12) := box27136_13_gram69_run32Rows.map Grid.ofRows
private theorem box27136_13_gram69_run32_eq : (box27136_13_gram69_run0.bind (run row27136Orientation.signs 26 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271)) = box27136_13_gram69_run32 := by decide +kernel

private theorem box27136_13_gram69_run : box27136_13_gram68_left.bind (run row27136Orientation.signs 58 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271ba51a3412180637063a960a9b198a6979276a974a1748173714380437692b9826072978192818271218071408130b1a5a3749174a07490748473807371437043) = box27136_13_gram69_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271ba51a3412180637063a960a9b198a6979276a974a1748173714380437692b9826072978192818271218071408130b1a5a3749174a07490748473807371437043 box27136_13_gram69_run0_eq (box27136_13_gram69_run32_eq)

def box27136_13_gram69 : Tree 12 := .close 58 0x4096907660a4a0749074a6b360727062978164a063a0762076a963a960a9a6976497a974a6b3ba53814376929781928184718271ba51a3412180637063a960a9b198a6979276a974a1748173714380437692b9826072978192818271218071408130b1a5a3749174a07490748473807371437043
private theorem box27136_13_gram69_checked : box27136_13_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram69_run (by decide +kernel)

private def box27136_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram68_right.bind (run row27136Orientation.signs 32 0xb1a5ba63ba53ba516370a640762063a960a9b198a69764979084a974a37493749174847381437692b982978192818471827121808270a1749174a07490748173807371437043))).map Grid.toRows)
private def box27136_13_gram70_run0 : Option (Grid 12) := box27136_13_gram70_run0Rows.map Grid.ofRows
private theorem box27136_13_gram70_run0_eq : (box27136_13_gram68_right.bind (run row27136Orientation.signs 32 0xb1a5ba63ba53ba516370a640762063a960a9b198a69764979084a974a37493749174847381437692b982978192818471827121808270a1749174a07490748173807371437043)) = box27136_13_gram70_run0 := by decide +kernel

private def box27136_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram70_run0.bind (run row27136Orientation.signs 3 0xb1a5ba63ba53))).map Grid.toRows)
private def box27136_13_gram70_run32 : Option (Grid 12) := box27136_13_gram70_run32Rows.map Grid.ofRows
private theorem box27136_13_gram70_run32_eq : (box27136_13_gram70_run0.bind (run row27136Orientation.signs 3 0xb1a5ba63ba53)) = box27136_13_gram70_run32 := by decide +kernel

private theorem box27136_13_gram70_run : box27136_13_gram68_right.bind (run row27136Orientation.signs 35 0xb1a5ba63ba53ba516370a640762063a960a9b198a69764979084a974a37493749174847381437692b982978192818471827121808270a1749174a07490748173807371437043) = box27136_13_gram70_run32 :=
  run_from_eq row27136Orientation.signs 32 3 0xb1a5ba63ba53ba516370a640762063a960a9b198a69764979084a974a37493749174847381437692b982978192818471827121808270a1749174a07490748173807371437043 box27136_13_gram70_run0_eq (box27136_13_gram70_run32_eq)

def box27136_13_gram70 : Tree 12 := .close 35 0xb1a5ba63ba53ba516370a640762063a960a9b198a69764979084a974a37493749174847381437692b982978192818471827121808270a1749174a07490748173807371437043
private theorem box27136_13_gram70_checked : box27136_13_gram70.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram70_run (by decide +kernel)

def box27136_13_gram68 : Tree 12 := .split 3 0x847382733270 4 7 (-58531990664303) box27136_13_gram69 box27136_13_gram70
private theorem box27136_13_gram68_checked : box27136_13_gram68.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram68_run box27136_13_gram68_left_eq box27136_13_gram68_right_eq box27136_13_gram69_checked box27136_13_gram70_checked

private def box27136_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram67_right.bind (run row27136Orientation.signs 14 0x21809276978390438043769260729271218093748473807371437043))).map Grid.toRows)
private def box27136_13_gram71_run0 : Option (Grid 12) := box27136_13_gram71_run0Rows.map Grid.ofRows
private theorem box27136_13_gram71_run0_eq : (box27136_13_gram67_right.bind (run row27136Orientation.signs 14 0x21809276978390438043769260729271218093748473807371437043)) = box27136_13_gram71_run0 := by decide +kernel

private theorem box27136_13_gram71_run : box27136_13_gram67_right.bind (run row27136Orientation.signs 14 0x21809276978390438043769260729271218093748473807371437043) = box27136_13_gram71_run0 :=
  box27136_13_gram71_run0_eq

private def box27136_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram71_run0 0 0 4 7 (-58531990664303) false).map Grid.toRows)
private def box27136_13_gram71_left : Option (Grid 12) := box27136_13_gram71_leftRows.map Grid.ofRows
private theorem box27136_13_gram71_left_eq : splitChild? row27136Orientation.signs box27136_13_gram71_run0 0 0 4 7 (-58531990664303) false = box27136_13_gram71_left := by decide +kernel

private def box27136_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram71_run0 0 0 4 7 (-58531990664303) true).map Grid.toRows)
private def box27136_13_gram71_right : Option (Grid 12) := box27136_13_gram71_rightRows.map Grid.ofRows
private theorem box27136_13_gram71_right_eq : splitChild? row27136Orientation.signs box27136_13_gram71_run0 0 0 4 7 (-58531990664303) true = box27136_13_gram71_right := by decide +kernel

private def box27136_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram71_left.bind (run row27136Orientation.signs 24 0x706276a960a9a697a974a6b3ba537692978192716370714063a9a6976094a974a3749174a07490748173714370437692))).map Grid.toRows)
private def box27136_13_gram72_run0 : Option (Grid 12) := box27136_13_gram72_run0Rows.map Grid.ofRows
private theorem box27136_13_gram72_run0_eq : (box27136_13_gram71_left.bind (run row27136Orientation.signs 24 0x706276a960a9a697a974a6b3ba537692978192716370714063a9a6976094a974a3749174a07490748173714370437692)) = box27136_13_gram72_run0 := by decide +kernel

private theorem box27136_13_gram72_run : box27136_13_gram71_left.bind (run row27136Orientation.signs 24 0x706276a960a9a697a974a6b3ba537692978192716370714063a9a6976094a974a3749174a07490748173714370437692) = box27136_13_gram72_run0 :=
  box27136_13_gram72_run0_eq

def box27136_13_gram72 : Tree 12 := .close 24 0x706276a960a9a697a974a6b3ba537692978192716370714063a9a6976094a974a3749174a07490748173714370437692
private theorem box27136_13_gram72_checked : box27136_13_gram72.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram72_run (by decide +kernel)

private def box27136_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram71_right.bind (run row27136Orientation.signs 32 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a064a963a9a6976497b2969276a974a6b3b9a3ba537692607297819271637063a9b198a69792766094a974a374a1749174a0749074817371437692b98292717140))).map Grid.toRows)
private def box27136_13_gram73_run0 : Option (Grid 12) := box27136_13_gram73_run0Rows.map Grid.ofRows
private theorem box27136_13_gram73_run0_eq : (box27136_13_gram71_right.bind (run row27136Orientation.signs 32 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a064a963a9a6976497b2969276a974a6b3b9a3ba537692607297819271637063a9b198a69792766094a974a374a1749174a0749074817371437692b98292717140)) = box27136_13_gram73_run0 := by decide +kernel

private def box27136_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram73_run0.bind (run row27136Orientation.signs 32 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a0))).map Grid.toRows)
private def box27136_13_gram73_run32 : Option (Grid 12) := box27136_13_gram73_run32Rows.map Grid.ofRows
private theorem box27136_13_gram73_run32_eq : (box27136_13_gram73_run0.bind (run row27136Orientation.signs 32 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a0)) = box27136_13_gram73_run32 := by decide +kernel

private def box27136_13_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram73_run32.bind (run row27136Orientation.signs 28 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276))).map Grid.toRows)
private def box27136_13_gram73_run64 : Option (Grid 12) := box27136_13_gram73_run64Rows.map Grid.ofRows
private theorem box27136_13_gram73_run64_eq : (box27136_13_gram73_run32.bind (run row27136Orientation.signs 28 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276)) = box27136_13_gram73_run64 := by decide +kernel

private theorem box27136_13_gram73_run : box27136_13_gram71_right.bind (run row27136Orientation.signs 92 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a064a963a9a6976497b2969276a974a6b3b9a3ba537692607297819271637063a9b198a69792766094a974a374a1749174a0749074817371437692b98292717140) = box27136_13_gram73_run64 :=
  run_from_eq row27136Orientation.signs 32 60 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a064a963a9a6976497b2969276a974a6b3b9a3ba537692607297819271637063a9b198a69792766094a974a374a1749174a0749074817371437692b98292717140 box27136_13_gram73_run0_eq (run_from_eq row27136Orientation.signs 32 28 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a0 box27136_13_gram73_run32_eq (box27136_13_gram73_run64_eq))

def box27136_13_gram73 : Tree 12 := .close 92 0xa074a0646072706264a0a690a640762076a960a9a6976497a074607290627062a690762076a9a697609460729062a690762064a964979276609460729062a690762064a9649792766094607290627621a69064a961a9649761979276609476926072a69064a9649792766174a6b361b276926072927163a064a963a9a6976497b2969276a974a6b3b9a3ba537692607297819271637063a9b198a69792766094a974a374a1749174a0749074817371437692b98292717140
private theorem box27136_13_gram73_checked : box27136_13_gram73.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram73_run (by decide +kernel)

def box27136_13_gram71 : Tree 12 := .split 14 0x21809276978390438043769260729271218093748473807371437043 4 7 (-58531990664303) box27136_13_gram72 box27136_13_gram73
private theorem box27136_13_gram71_checked : box27136_13_gram71.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram71_run box27136_13_gram71_left_eq box27136_13_gram71_right_eq box27136_13_gram72_checked box27136_13_gram73_checked

def box27136_13_gram67 : Tree 12 := .split 0 0x0 3 7 (136941519960086) box27136_13_gram68 box27136_13_gram71
private theorem box27136_13_gram67_checked : box27136_13_gram67.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram67_run box27136_13_gram67_left_eq box27136_13_gram67_right_eq box27136_13_gram68_checked box27136_13_gram71_checked

def box27136_13_gram61 : Tree 12 := .split 6 0x6072a0416394937482737043 4 7 (-61959734948967) box27136_13_gram62 box27136_13_gram67
private theorem box27136_13_gram61_checked : box27136_13_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram61_run box27136_13_gram61_left_eq box27136_13_gram61_right_eq box27136_13_gram62_checked box27136_13_gram67_checked

def box27136_13_gram51 : Tree 12 := .split 2 0xa194a974 3 7 (131401637969664) box27136_13_gram52 box27136_13_gram61
theorem box27136_13_gram51_checked : box27136_13_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram51_run box27136_13_gram51_left_eq box27136_13_gram51_right_eq box27136_13_gram52_checked box27136_13_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
