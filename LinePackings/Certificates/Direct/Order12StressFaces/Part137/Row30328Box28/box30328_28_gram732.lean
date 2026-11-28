module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram670_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_28_gram732_run0 : Option (Grid 12) := box30328_28_gram732_run0Rows.map Grid.ofRows
private theorem box30328_28_gram732_run0_eq : (box30328_28_gram670_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_28_gram732_run0 := by decide +kernel

private theorem box30328_28_gram732_run : box30328_28_gram670_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_28_gram732_run0 :=
  box30328_28_gram732_run0_eq

private def box30328_28_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram732_run0 0 0 0 5 (164053118406456) false).map Grid.toRows)
private def box30328_28_gram732_left : Option (Grid 12) := box30328_28_gram732_leftRows.map Grid.ofRows
private theorem box30328_28_gram732_left_eq : splitChild? row30328Orientation.signs box30328_28_gram732_run0 0 0 0 5 (164053118406456) false = box30328_28_gram732_left := by decide +kernel

private def box30328_28_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram732_run0 0 0 0 5 (164053118406456) true).map Grid.toRows)
private def box30328_28_gram732_right : Option (Grid 12) := box30328_28_gram732_rightRows.map Grid.ofRows
private theorem box30328_28_gram732_right_eq : splitChild? row30328Orientation.signs box30328_28_gram732_run0 0 0 0 5 (164053118406456) true = box30328_28_gram732_right := by decide +kernel

private theorem box30328_28_gram733_run : box30328_28_gram732_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram732_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram732_left

private def box30328_28_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram732_left 0 0 0 7 (164053118406456) false).map Grid.toRows)
private def box30328_28_gram733_left : Option (Grid 12) := box30328_28_gram733_leftRows.map Grid.ofRows
private theorem box30328_28_gram733_left_eq : splitChild? row30328Orientation.signs box30328_28_gram732_left 0 0 0 7 (164053118406456) false = box30328_28_gram733_left := by decide +kernel

private def box30328_28_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram732_left 0 0 0 7 (164053118406456) true).map Grid.toRows)
private def box30328_28_gram733_right : Option (Grid 12) := box30328_28_gram733_rightRows.map Grid.ofRows
private theorem box30328_28_gram733_right_eq : splitChild? row30328Orientation.signs box30328_28_gram732_left 0 0 0 7 (164053118406456) true = box30328_28_gram733_right := by decide +kernel

private theorem box30328_28_gram734_run : box30328_28_gram733_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram733_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram733_left

private def box30328_28_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram733_left 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram734_left : Option (Grid 12) := box30328_28_gram734_leftRows.map Grid.ofRows
private theorem box30328_28_gram734_left_eq : splitChild? row30328Orientation.signs box30328_28_gram733_left 0 0 5 7 (-91432236094843) false = box30328_28_gram734_left := by decide +kernel

private def box30328_28_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram733_left 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram734_right : Option (Grid 12) := box30328_28_gram734_rightRows.map Grid.ofRows
private theorem box30328_28_gram734_right_eq : splitChild? row30328Orientation.signs box30328_28_gram733_left 0 0 5 7 (-91432236094843) true = box30328_28_gram734_right := by decide +kernel

private def box30328_28_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram734_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_28_gram735_run0 : Option (Grid 12) := box30328_28_gram735_run0Rows.map Grid.ofRows
private theorem box30328_28_gram735_run0_eq : (box30328_28_gram734_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75)) = box30328_28_gram735_run0 := by decide +kernel

private theorem box30328_28_gram735_run : box30328_28_gram734_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75) = box30328_28_gram735_run0 :=
  box30328_28_gram735_run0_eq

private def box30328_28_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram735_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram735_left : Option (Grid 12) := box30328_28_gram735_leftRows.map Grid.ofRows
private theorem box30328_28_gram735_left_eq : splitChild? row30328Orientation.signs box30328_28_gram735_run0 0 0 0 5 (141507325715165) false = box30328_28_gram735_left := by decide +kernel

private def box30328_28_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram735_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram735_right : Option (Grid 12) := box30328_28_gram735_rightRows.map Grid.ofRows
private theorem box30328_28_gram735_right_eq : splitChild? row30328Orientation.signs box30328_28_gram735_run0 0 0 0 5 (141507325715165) true = box30328_28_gram735_right := by decide +kernel

private def box30328_28_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram735_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_28_gram736_run0 : Option (Grid 12) := box30328_28_gram736_run0Rows.map Grid.ofRows
private theorem box30328_28_gram736_run0_eq : (box30328_28_gram735_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_28_gram736_run0 := by decide +kernel

private theorem box30328_28_gram736_run : box30328_28_gram735_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_28_gram736_run0 :=
  box30328_28_gram736_run0_eq

private def box30328_28_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram736_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram736_left : Option (Grid 12) := box30328_28_gram736_leftRows.map Grid.ofRows
private theorem box30328_28_gram736_left_eq : splitChild? row30328Orientation.signs box30328_28_gram736_run0 0 0 0 7 (141507325715165) false = box30328_28_gram736_left := by decide +kernel

private def box30328_28_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram736_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram736_right : Option (Grid 12) := box30328_28_gram736_rightRows.map Grid.ofRows
private theorem box30328_28_gram736_right_eq : splitChild? row30328Orientation.signs box30328_28_gram736_run0 0 0 0 7 (141507325715165) true = box30328_28_gram736_right := by decide +kernel

private def box30328_28_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram736_left.bind (run row30328Orientation.signs 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270))).map Grid.toRows)
private def box30328_28_gram737_run0 : Option (Grid 12) := box30328_28_gram737_run0Rows.map Grid.ofRows
private theorem box30328_28_gram737_run0_eq : (box30328_28_gram736_left.bind (run row30328Orientation.signs 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270)) = box30328_28_gram737_run0 := by decide +kernel

private theorem box30328_28_gram737_run : box30328_28_gram736_left.bind (run row30328Orientation.signs 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270) = box30328_28_gram737_run0 :=
  box30328_28_gram737_run0_eq

def box30328_28_gram737 : Tree 12 := .close 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270
private theorem box30328_28_gram737_checked : box30328_28_gram737.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram736_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram737_run (by decide +kernel)

private def box30328_28_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram736_right.bind (run row30328Orientation.signs 32 0x763063b8b3876073607286a0a870a830873063b872a6b3a5a672a3726372a0728052a8b03270865082508230532053a7b0a782b6b2a672a6a0738073a672a372a072607232707230))).map Grid.toRows)
private def box30328_28_gram738_run0 : Option (Grid 12) := box30328_28_gram738_run0Rows.map Grid.ofRows
private theorem box30328_28_gram738_run0_eq : (box30328_28_gram736_right.bind (run row30328Orientation.signs 32 0x763063b8b3876073607286a0a870a830873063b872a6b3a5a672a3726372a0728052a8b03270865082508230532053a7b0a782b6b2a672a6a0738073a672a372a072607232707230)) = box30328_28_gram738_run0 := by decide +kernel

private def box30328_28_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram738_run0.bind (run row30328Orientation.signs 4 0x763063b8b3876073))).map Grid.toRows)
private def box30328_28_gram738_run32 : Option (Grid 12) := box30328_28_gram738_run32Rows.map Grid.ofRows
private theorem box30328_28_gram738_run32_eq : (box30328_28_gram738_run0.bind (run row30328Orientation.signs 4 0x763063b8b3876073)) = box30328_28_gram738_run32 := by decide +kernel

private theorem box30328_28_gram738_run : box30328_28_gram736_right.bind (run row30328Orientation.signs 36 0x763063b8b3876073607286a0a870a830873063b872a6b3a5a672a3726372a0728052a8b03270865082508230532053a7b0a782b6b2a672a6a0738073a672a372a072607232707230) = box30328_28_gram738_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x763063b8b3876073607286a0a870a830873063b872a6b3a5a672a3726372a0728052a8b03270865082508230532053a7b0a782b6b2a672a6a0738073a672a372a072607232707230 box30328_28_gram738_run0_eq (box30328_28_gram738_run32_eq)

def box30328_28_gram738 : Tree 12 := .close 36 0x763063b8b3876073607286a0a870a830873063b872a6b3a5a672a3726372a0728052a8b03270865082508230532053a7b0a782b6b2a672a6a0738073a672a372a072607232707230
private theorem box30328_28_gram738_checked : box30328_28_gram738.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram736_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram738_run (by decide +kernel)

def box30328_28_gram736 : Tree 12 := .split 2 0x82b68650 0 7 (141507325715165) box30328_28_gram737 box30328_28_gram738
private theorem box30328_28_gram736_checked : box30328_28_gram736.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram735_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram736_run box30328_28_gram736_left_eq box30328_28_gram736_right_eq box30328_28_gram737_checked box30328_28_gram738_checked

private def box30328_28_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram735_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_28_gram739_run0 : Option (Grid 12) := box30328_28_gram739_run0Rows.map Grid.ofRows
private theorem box30328_28_gram739_run0_eq : (box30328_28_gram735_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_28_gram739_run0 := by decide +kernel

private theorem box30328_28_gram739_run : box30328_28_gram735_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_28_gram739_run0 :=
  box30328_28_gram739_run0_eq

private def box30328_28_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram739_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram739_left : Option (Grid 12) := box30328_28_gram739_leftRows.map Grid.ofRows
private theorem box30328_28_gram739_left_eq : splitChild? row30328Orientation.signs box30328_28_gram739_run0 0 0 0 7 (141507325715165) false = box30328_28_gram739_left := by decide +kernel

private def box30328_28_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram739_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram739_right : Option (Grid 12) := box30328_28_gram739_rightRows.map Grid.ofRows
private theorem box30328_28_gram739_right_eq : splitChild? row30328Orientation.signs box30328_28_gram739_run0 0 0 0 7 (141507325715165) true = box30328_28_gram739_right := by decide +kernel

private def box30328_28_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram739_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270))).map Grid.toRows)
private def box30328_28_gram740_run0 : Option (Grid 12) := box30328_28_gram740_run0Rows.map Grid.ofRows
private theorem box30328_28_gram740_run0_eq : (box30328_28_gram739_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270)) = box30328_28_gram740_run0 := by decide +kernel

private theorem box30328_28_gram740_run : box30328_28_gram739_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270) = box30328_28_gram740_run0 :=
  box30328_28_gram740_run0_eq

def box30328_28_gram740 : Tree 12 := .close 9 0x763063b8b387867587308052825082303270
private theorem box30328_28_gram740_checked : box30328_28_gram740.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram739_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram740_run (by decide +kernel)

private def box30328_28_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram739_right.bind (run row30328Orientation.signs 23 0x807676858675876570836582805282508730652060b882b6b05280528650825082b6b2a682738073a67232707230))).map Grid.toRows)
private def box30328_28_gram741_run0 : Option (Grid 12) := box30328_28_gram741_run0Rows.map Grid.ofRows
private theorem box30328_28_gram741_run0_eq : (box30328_28_gram739_right.bind (run row30328Orientation.signs 23 0x807676858675876570836582805282508730652060b882b6b05280528650825082b6b2a682738073a67232707230)) = box30328_28_gram741_run0 := by decide +kernel

private theorem box30328_28_gram741_run : box30328_28_gram739_right.bind (run row30328Orientation.signs 23 0x807676858675876570836582805282508730652060b882b6b05280528650825082b6b2a682738073a67232707230) = box30328_28_gram741_run0 :=
  box30328_28_gram741_run0_eq

def box30328_28_gram741 : Tree 12 := .close 23 0x807676858675876570836582805282508730652060b882b6b05280528650825082b6b2a682738073a67232707230
private theorem box30328_28_gram741_checked : box30328_28_gram741.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram739_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram741_run (by decide +kernel)

def box30328_28_gram739 : Tree 12 := .split 3 0x82b686506052 0 7 (141507325715165) box30328_28_gram740 box30328_28_gram741
private theorem box30328_28_gram739_checked : box30328_28_gram739.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram735_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram739_run box30328_28_gram739_left_eq box30328_28_gram739_right_eq box30328_28_gram740_checked box30328_28_gram741_checked

def box30328_28_gram735 : Tree 12 := .split 7 0x80738765605265b7b3a7b2a6ba75 0 5 (141507325715165) box30328_28_gram736 box30328_28_gram739
private theorem box30328_28_gram735_checked : box30328_28_gram735.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram734_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram735_run box30328_28_gram735_left_eq box30328_28_gram735_right_eq box30328_28_gram736_checked box30328_28_gram739_checked

private def box30328_28_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram734_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_28_gram742_run0 : Option (Grid 12) := box30328_28_gram742_run0Rows.map Grid.ofRows
private theorem box30328_28_gram742_run0_eq : (box30328_28_gram734_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_28_gram742_run0 := by decide +kernel

private theorem box30328_28_gram742_run : box30328_28_gram734_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_28_gram742_run0 :=
  box30328_28_gram742_run0_eq

def box30328_28_gram742 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_28_gram742_checked : box30328_28_gram742.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram734_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram742_run (by decide +kernel)

def box30328_28_gram734 : Tree 12 := .split 0 0x0 5 7 (-91432236094843) box30328_28_gram735 box30328_28_gram742
private theorem box30328_28_gram734_checked : box30328_28_gram734.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram733_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram734_run box30328_28_gram734_left_eq box30328_28_gram734_right_eq box30328_28_gram735_checked box30328_28_gram742_checked

private def box30328_28_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram733_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_28_gram743_run0 : Option (Grid 12) := box30328_28_gram743_run0Rows.map Grid.ofRows
private theorem box30328_28_gram743_run0_eq : (box30328_28_gram733_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_28_gram743_run0 := by decide +kernel

private theorem box30328_28_gram743_run : box30328_28_gram733_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_28_gram743_run0 :=
  box30328_28_gram743_run0_eq

def box30328_28_gram743 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_28_gram743_checked : box30328_28_gram743.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram733_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram743_run (by decide +kernel)

def box30328_28_gram733 : Tree 12 := .split 0 0x0 0 7 (164053118406456) box30328_28_gram734 box30328_28_gram743
private theorem box30328_28_gram733_checked : box30328_28_gram733.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram732_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram733_run box30328_28_gram733_left_eq box30328_28_gram733_right_eq box30328_28_gram734_checked box30328_28_gram743_checked

private def box30328_28_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram732_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052))).map Grid.toRows)
private def box30328_28_gram744_run0 : Option (Grid 12) := box30328_28_gram744_run0Rows.map Grid.ofRows
private theorem box30328_28_gram744_run0_eq : (box30328_28_gram732_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052)) = box30328_28_gram744_run0 := by decide +kernel

private theorem box30328_28_gram744_run : box30328_28_gram732_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052) = box30328_28_gram744_run0 :=
  box30328_28_gram744_run0_eq

private def box30328_28_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram744_run0 0 0 0 7 (160503208256008) false).map Grid.toRows)
private def box30328_28_gram744_left : Option (Grid 12) := box30328_28_gram744_leftRows.map Grid.ofRows
private theorem box30328_28_gram744_left_eq : splitChild? row30328Orientation.signs box30328_28_gram744_run0 0 0 0 7 (160503208256008) false = box30328_28_gram744_left := by decide +kernel

private def box30328_28_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram744_run0 0 0 0 7 (160503208256008) true).map Grid.toRows)
private def box30328_28_gram744_right : Option (Grid 12) := box30328_28_gram744_rightRows.map Grid.ofRows
private theorem box30328_28_gram744_right_eq : splitChild? row30328Orientation.signs box30328_28_gram744_run0 0 0 0 7 (160503208256008) true = box30328_28_gram744_right := by decide +kernel

private theorem box30328_28_gram745_run : box30328_28_gram744_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram744_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram744_left

private def box30328_28_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram744_left 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram745_left : Option (Grid 12) := box30328_28_gram745_leftRows.map Grid.ofRows
private theorem box30328_28_gram745_left_eq : splitChild? row30328Orientation.signs box30328_28_gram744_left 0 0 5 7 (-91432236094843) false = box30328_28_gram745_left := by decide +kernel

private def box30328_28_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram744_left 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram745_right : Option (Grid 12) := box30328_28_gram745_rightRows.map Grid.ofRows
private theorem box30328_28_gram745_right_eq : splitChild? row30328Orientation.signs box30328_28_gram744_left 0 0 5 7 (-91432236094843) true = box30328_28_gram745_right := by decide +kernel

private def box30328_28_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram745_left.bind (run row30328Orientation.signs 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_28_gram746_run0 : Option (Grid 12) := box30328_28_gram746_run0Rows.map Grid.ofRows
private theorem box30328_28_gram746_run0_eq : (box30328_28_gram745_left.bind (run row30328Orientation.signs 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765)) = box30328_28_gram746_run0 := by decide +kernel

private theorem box30328_28_gram746_run : box30328_28_gram745_left.bind (run row30328Orientation.signs 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765) = box30328_28_gram746_run0 :=
  box30328_28_gram746_run0_eq

private def box30328_28_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram746_run0 0 0 0 5 (186598911097747) false).map Grid.toRows)
private def box30328_28_gram746_left : Option (Grid 12) := box30328_28_gram746_leftRows.map Grid.ofRows
private theorem box30328_28_gram746_left_eq : splitChild? row30328Orientation.signs box30328_28_gram746_run0 0 0 0 5 (186598911097747) false = box30328_28_gram746_left := by decide +kernel

private def box30328_28_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram746_run0 0 0 0 5 (186598911097747) true).map Grid.toRows)
private def box30328_28_gram746_right : Option (Grid 12) := box30328_28_gram746_rightRows.map Grid.ofRows
private theorem box30328_28_gram746_right_eq : splitChild? row30328Orientation.signs box30328_28_gram746_run0 0 0 0 5 (186598911097747) true = box30328_28_gram746_right := by decide +kernel

private def box30328_28_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram746_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_28_gram747_run0 : Option (Grid 12) := box30328_28_gram747_run0Rows.map Grid.ofRows
private theorem box30328_28_gram747_run0_eq : (box30328_28_gram746_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_28_gram747_run0 := by decide +kernel

private theorem box30328_28_gram747_run : box30328_28_gram746_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_28_gram747_run0 :=
  box30328_28_gram747_run0_eq

private def box30328_28_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram747_run0 0 0 0 7 (139732370639941) false).map Grid.toRows)
private def box30328_28_gram747_left : Option (Grid 12) := box30328_28_gram747_leftRows.map Grid.ofRows
private theorem box30328_28_gram747_left_eq : splitChild? row30328Orientation.signs box30328_28_gram747_run0 0 0 0 7 (139732370639941) false = box30328_28_gram747_left := by decide +kernel

private def box30328_28_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram747_run0 0 0 0 7 (139732370639941) true).map Grid.toRows)
private def box30328_28_gram747_right : Option (Grid 12) := box30328_28_gram747_rightRows.map Grid.ofRows
private theorem box30328_28_gram747_right_eq : splitChild? row30328Orientation.signs box30328_28_gram747_run0 0 0 0 7 (139732370639941) true = box30328_28_gram747_right := by decide +kernel

private def box30328_28_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram747_left.bind (run row30328Orientation.signs 25 0x652065878765607360528730652063b86587b3878675607380528250873063b8b376805263708250823082b6637286703270))).map Grid.toRows)
private def box30328_28_gram748_run0 : Option (Grid 12) := box30328_28_gram748_run0Rows.map Grid.ofRows
private theorem box30328_28_gram748_run0_eq : (box30328_28_gram747_left.bind (run row30328Orientation.signs 25 0x652065878765607360528730652063b86587b3878675607380528250873063b8b376805263708250823082b6637286703270)) = box30328_28_gram748_run0 := by decide +kernel

private theorem box30328_28_gram748_run : box30328_28_gram747_left.bind (run row30328Orientation.signs 25 0x652065878765607360528730652063b86587b3878675607380528250873063b8b376805263708250823082b6637286703270) = box30328_28_gram748_run0 :=
  box30328_28_gram748_run0_eq

def box30328_28_gram748 : Tree 12 := .close 25 0x652065878765607360528730652063b86587b3878675607380528250873063b8b376805263708250823082b6637286703270
private theorem box30328_28_gram748_checked : box30328_28_gram748.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram747_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram748_run (by decide +kernel)

private def box30328_28_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram747_right.bind (run row30328Orientation.signs 21 0x8073805287a082a0a860a850a83082b68052605286a065a0823082b6b2a6a0738073a672a37232707230))).map Grid.toRows)
private def box30328_28_gram749_run0 : Option (Grid 12) := box30328_28_gram749_run0Rows.map Grid.ofRows
private theorem box30328_28_gram749_run0_eq : (box30328_28_gram747_right.bind (run row30328Orientation.signs 21 0x8073805287a082a0a860a850a83082b68052605286a065a0823082b6b2a6a0738073a672a37232707230)) = box30328_28_gram749_run0 := by decide +kernel

private theorem box30328_28_gram749_run : box30328_28_gram747_right.bind (run row30328Orientation.signs 21 0x8073805287a082a0a860a850a83082b68052605286a065a0823082b6b2a6a0738073a672a37232707230) = box30328_28_gram749_run0 :=
  box30328_28_gram749_run0_eq

def box30328_28_gram749 : Tree 12 := .close 21 0x8073805287a082a0a860a850a83082b68052605286a065a0823082b6b2a6a0738073a672a37232707230
private theorem box30328_28_gram749_checked : box30328_28_gram749.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram747_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram749_run (by decide +kernel)

def box30328_28_gram747 : Tree 12 := .split 1 0x6052 0 7 (139732370639941) box30328_28_gram748 box30328_28_gram749
private theorem box30328_28_gram747_checked : box30328_28_gram747.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram746_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram747_run box30328_28_gram747_left_eq box30328_28_gram747_right_eq box30328_28_gram748_checked box30328_28_gram749_checked

private def box30328_28_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram746_right.bind (run row30328Orientation.signs 32 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672a0528052605286a065a082508730a8b782b6a2b58675876580738052605265a0ba60825082b6b076867587658073605265a082a0a8b78765605265a0b052a052))).map Grid.toRows)
private def box30328_28_gram750_run0 : Option (Grid 12) := box30328_28_gram750_run0Rows.map Grid.ofRows
private theorem box30328_28_gram750_run0_eq : (box30328_28_gram746_right.bind (run row30328Orientation.signs 32 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672a0528052605286a065a082508730a8b782b6a2b58675876580738052605265a0ba60825082b6b076867587658073605265a082a0a8b78765605265a0b052a052)) = box30328_28_gram750_run0 := by decide +kernel

private def box30328_28_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram750_run0.bind (run row30328Orientation.signs 28 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672))).map Grid.toRows)
private def box30328_28_gram750_run32 : Option (Grid 12) := box30328_28_gram750_run32Rows.map Grid.ofRows
private theorem box30328_28_gram750_run32_eq : (box30328_28_gram750_run0.bind (run row30328Orientation.signs 28 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672)) = box30328_28_gram750_run32 := by decide +kernel

private theorem box30328_28_gram750_run : box30328_28_gram746_right.bind (run row30328Orientation.signs 60 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672a0528052605286a065a082508730a8b782b6a2b58675876580738052605265a0ba60825082b6b076867587658073605265a082a0a8b78765605265a0b052a052) = box30328_28_gram750_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672a0528052605286a065a082508730a8b782b6a2b58675876580738052605265a0ba60825082b6b076867587658073605265a082a0a8b78765605265a0b052a052 box30328_28_gram750_run0_eq (box30328_28_gram750_run32_eq)

def box30328_28_gram750 : Tree 12 := .close 60 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6a2b586758765805265a082a0ba60a8508730a8b782b6b2a68073a672a0528052605286a065a082508730a8b782b6a2b58675876580738052605265a0ba60825082b6b076867587658073605265a082a0a8b78765605265a0b052a052
private theorem box30328_28_gram750_checked : box30328_28_gram750.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram746_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram750_run (by decide +kernel)

def box30328_28_gram746 : Tree 12 := .split 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765 0 5 (186598911097747) box30328_28_gram747 box30328_28_gram750
private theorem box30328_28_gram746_checked : box30328_28_gram746.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram745_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram746_run box30328_28_gram746_left_eq box30328_28_gram746_right_eq box30328_28_gram747_checked box30328_28_gram750_checked

private def box30328_28_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram745_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_28_gram751_run0 : Option (Grid 12) := box30328_28_gram751_run0Rows.map Grid.ofRows
private theorem box30328_28_gram751_run0_eq : (box30328_28_gram745_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_28_gram751_run0 := by decide +kernel

private theorem box30328_28_gram751_run : box30328_28_gram745_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_28_gram751_run0 :=
  box30328_28_gram751_run0_eq

def box30328_28_gram751 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_28_gram751_checked : box30328_28_gram751.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram745_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram751_run (by decide +kernel)

def box30328_28_gram745 : Tree 12 := .split 0 0x0 5 7 (-91432236094843) box30328_28_gram746 box30328_28_gram751
private theorem box30328_28_gram745_checked : box30328_28_gram745.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram744_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram745_run box30328_28_gram745_left_eq box30328_28_gram745_right_eq box30328_28_gram746_checked box30328_28_gram751_checked

private def box30328_28_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram744_right.bind (run row30328Orientation.signs 7 0xa32032a7a276a073a37232707230))).map Grid.toRows)
private def box30328_28_gram752_run0 : Option (Grid 12) := box30328_28_gram752_run0Rows.map Grid.ofRows
private theorem box30328_28_gram752_run0_eq : (box30328_28_gram744_right.bind (run row30328Orientation.signs 7 0xa32032a7a276a073a37232707230)) = box30328_28_gram752_run0 := by decide +kernel

private theorem box30328_28_gram752_run : box30328_28_gram744_right.bind (run row30328Orientation.signs 7 0xa32032a7a276a073a37232707230) = box30328_28_gram752_run0 :=
  box30328_28_gram752_run0_eq

def box30328_28_gram752 : Tree 12 := .close 7 0xa32032a7a276a073a37232707230
private theorem box30328_28_gram752_checked : box30328_28_gram752.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram744_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram752_run (by decide +kernel)

def box30328_28_gram744 : Tree 12 := .split 4 0x70a3a3723270a052 0 7 (160503208256008) box30328_28_gram745 box30328_28_gram752
private theorem box30328_28_gram744_checked : box30328_28_gram744.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram732_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram744_run box30328_28_gram744_left_eq box30328_28_gram744_right_eq box30328_28_gram745_checked box30328_28_gram752_checked

def box30328_28_gram732 : Tree 12 := .split 1 0x65a7 0 5 (164053118406456) box30328_28_gram733 box30328_28_gram744
theorem box30328_28_gram732_checked : box30328_28_gram732.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram670_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram732_run box30328_28_gram732_left_eq box30328_28_gram732_right_eq box30328_28_gram733_checked box30328_28_gram744_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
