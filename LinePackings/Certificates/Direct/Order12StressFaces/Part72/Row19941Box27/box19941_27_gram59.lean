module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram58_left.bind (run row19941Orientation.signs 6 0xb65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_27_gram59_run0 : Option (Grid 12) := box19941_27_gram59_run0Rows.map Grid.ofRows
private theorem box19941_27_gram59_run0_eq : (box19941_27_gram58_left.bind (run row19941Orientation.signs 6 0xb65254b1b671b251b051b731)) = box19941_27_gram59_run0 := by decide +kernel

private theorem box19941_27_gram59_run : box19941_27_gram58_left.bind (run row19941Orientation.signs 6 0xb65254b1b671b251b051b731) = box19941_27_gram59_run0 :=
  box19941_27_gram59_run0_eq

private def box19941_27_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram59_run0 0 0 3 11 (-129890654105475) false).map Grid.toRows)
private def box19941_27_gram59_left : Option (Grid 12) := box19941_27_gram59_leftRows.map Grid.ofRows
private theorem box19941_27_gram59_left_eq : splitChild? row19941Orientation.signs box19941_27_gram59_run0 0 0 3 11 (-129890654105475) false = box19941_27_gram59_left := by decide +kernel

private def box19941_27_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram59_run0 0 0 3 11 (-129890654105475) true).map Grid.toRows)
private def box19941_27_gram59_right : Option (Grid 12) := box19941_27_gram59_rightRows.map Grid.ofRows
private theorem box19941_27_gram59_right_eq : splitChild? row19941Orientation.signs box19941_27_gram59_run0 0 0 3 11 (-129890654105475) true = box19941_27_gram59_right := by decide +kernel

private def box19941_27_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram59_left.bind (run row19941Orientation.signs 13 0x65716120605250b140b1b07370817183817387b381b3b731b031))).map Grid.toRows)
private def box19941_27_gram60_run0 : Option (Grid 12) := box19941_27_gram60_run0Rows.map Grid.ofRows
private theorem box19941_27_gram60_run0_eq : (box19941_27_gram59_left.bind (run row19941Orientation.signs 13 0x65716120605250b140b1b07370817183817387b381b3b731b031)) = box19941_27_gram60_run0 := by decide +kernel

private theorem box19941_27_gram60_run : box19941_27_gram59_left.bind (run row19941Orientation.signs 13 0x65716120605250b140b1b07370817183817387b381b3b731b031) = box19941_27_gram60_run0 :=
  box19941_27_gram60_run0_eq

private def box19941_27_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram60_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram60_left : Option (Grid 12) := box19941_27_gram60_leftRows.map Grid.ofRows
private theorem box19941_27_gram60_left_eq : splitChild? row19941Orientation.signs box19941_27_gram60_run0 0 0 4 11 (39525703556789) false = box19941_27_gram60_left := by decide +kernel

private def box19941_27_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram60_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram60_right : Option (Grid 12) := box19941_27_gram60_rightRows.map Grid.ofRows
private theorem box19941_27_gram60_right_eq : splitChild? row19941Orientation.signs box19941_27_gram60_run0 0 0 4 11 (39525703556789) true = box19941_27_gram60_right := by decide +kernel

private def box19941_27_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram60_left.bind (run row19941Orientation.signs 7 0x653263b8b671612074ba60b4b671))).map Grid.toRows)
private def box19941_27_gram61_run0 : Option (Grid 12) := box19941_27_gram61_run0Rows.map Grid.ofRows
private theorem box19941_27_gram61_run0_eq : (box19941_27_gram60_left.bind (run row19941Orientation.signs 7 0x653263b8b671612074ba60b4b671)) = box19941_27_gram61_run0 := by decide +kernel

private theorem box19941_27_gram61_run : box19941_27_gram60_left.bind (run row19941Orientation.signs 7 0x653263b8b671612074ba60b4b671) = box19941_27_gram61_run0 :=
  box19941_27_gram61_run0_eq

private def box19941_27_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram61_run0 0 0 1 11 (56469131784667) false).map Grid.toRows)
private def box19941_27_gram61_left : Option (Grid 12) := box19941_27_gram61_leftRows.map Grid.ofRows
private theorem box19941_27_gram61_left_eq : splitChild? row19941Orientation.signs box19941_27_gram61_run0 0 0 1 11 (56469131784667) false = box19941_27_gram61_left := by decide +kernel

private def box19941_27_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram61_run0 0 0 1 11 (56469131784667) true).map Grid.toRows)
private def box19941_27_gram61_right : Option (Grid 12) := box19941_27_gram61_rightRows.map Grid.ofRows
private theorem box19941_27_gram61_right_eq : splitChild? row19941Orientation.signs box19941_27_gram61_run0 0 0 1 11 (56469131784667) true = box19941_27_gram61_right := by decide +kernel

private def box19941_27_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram61_left.bind (run row19941Orientation.signs 32 0x809480b39062927197617261b05184b061b0b68061b460b486949764b054506264b0b68060b48694918460526532b671635184b064b061b07430b652605254b143b170b150b140b1b251b731b031))).map Grid.toRows)
private def box19941_27_gram62_run0 : Option (Grid 12) := box19941_27_gram62_run0Rows.map Grid.ofRows
private theorem box19941_27_gram62_run0_eq : (box19941_27_gram61_left.bind (run row19941Orientation.signs 32 0x809480b39062927197617261b05184b061b0b68061b460b486949764b054506264b0b68060b48694918460526532b671635184b064b061b07430b652605254b143b170b150b140b1b251b731b031)) = box19941_27_gram62_run0 := by decide +kernel

private def box19941_27_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram62_run0.bind (run row19941Orientation.signs 7 0x809480b39062927197617261b051))).map Grid.toRows)
private def box19941_27_gram62_run32 : Option (Grid 12) := box19941_27_gram62_run32Rows.map Grid.ofRows
private theorem box19941_27_gram62_run32_eq : (box19941_27_gram62_run0.bind (run row19941Orientation.signs 7 0x809480b39062927197617261b051)) = box19941_27_gram62_run32 := by decide +kernel

private theorem box19941_27_gram62_run : box19941_27_gram61_left.bind (run row19941Orientation.signs 39 0x809480b39062927197617261b05184b061b0b68061b460b486949764b054506264b0b68060b48694918460526532b671635184b064b061b07430b652605254b143b170b150b140b1b251b731b031) = box19941_27_gram62_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x809480b39062927197617261b05184b061b0b68061b460b486949764b054506264b0b68060b48694918460526532b671635184b064b061b07430b652605254b143b170b150b140b1b251b731b031 box19941_27_gram62_run0_eq (box19941_27_gram62_run32_eq)

def box19941_27_gram62 : Tree 12 := .close 39 0x809480b39062927197617261b05184b061b0b68061b460b486949764b054506264b0b68060b48694918460526532b671635184b064b061b07430b652605254b143b170b150b140b1b251b731b031
private theorem box19941_27_gram62_checked : box19941_27_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram62_run (by decide +kernel)

private def box19941_27_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram61_right.bind (run row19941Orientation.signs 18 0x71832153b652605250b184b0a1b460b481b3b07354b153b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_27_gram63_run0 : Option (Grid 12) := box19941_27_gram63_run0Rows.map Grid.ofRows
private theorem box19941_27_gram63_run0_eq : (box19941_27_gram61_right.bind (run row19941Orientation.signs 18 0x71832153b652605250b184b0a1b460b481b3b07354b153b170b140b1b671b251b731b031)) = box19941_27_gram63_run0 := by decide +kernel

private theorem box19941_27_gram63_run : box19941_27_gram61_right.bind (run row19941Orientation.signs 18 0x71832153b652605250b184b0a1b460b481b3b07354b153b170b140b1b671b251b731b031) = box19941_27_gram63_run0 :=
  box19941_27_gram63_run0_eq

private def box19941_27_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram63_run0 0 0 3 11 (-135538463514768) false).map Grid.toRows)
private def box19941_27_gram63_left : Option (Grid 12) := box19941_27_gram63_leftRows.map Grid.ofRows
private theorem box19941_27_gram63_left_eq : splitChild? row19941Orientation.signs box19941_27_gram63_run0 0 0 3 11 (-135538463514768) false = box19941_27_gram63_left := by decide +kernel

private def box19941_27_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram63_run0 0 0 3 11 (-135538463514768) true).map Grid.toRows)
private def box19941_27_gram63_right : Option (Grid 12) := box19941_27_gram63_rightRows.map Grid.ofRows
private theorem box19941_27_gram63_right_eq : splitChild? row19941Orientation.signs box19941_27_gram63_run0 0 0 3 11 (-135538463514768) true = box19941_27_gram63_right := by decide +kernel

private def box19941_27_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram63_left.bind (run row19941Orientation.signs 32 0x809480a390626052927197617261a0517231503161b4a0b460b4918450b140b19781b67184b064b021306120321060b49184a8b387b3a1b381b3b0732153a3b153b140b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram64_run0 : Option (Grid 12) := box19941_27_gram64_run0Rows.map Grid.ofRows
private theorem box19941_27_gram64_run0_eq : (box19941_27_gram63_left.bind (run row19941Orientation.signs 32 0x809480a390626052927197617261a0517231503161b4a0b460b4918450b140b19781b67184b064b021306120321060b49184a8b387b3a1b381b3b0732153a3b153b140b1b671b731b031)) = box19941_27_gram64_run0 := by decide +kernel

private def box19941_27_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram64_run0.bind (run row19941Orientation.signs 5 0x809480a3906260529271))).map Grid.toRows)
private def box19941_27_gram64_run32 : Option (Grid 12) := box19941_27_gram64_run32Rows.map Grid.ofRows
private theorem box19941_27_gram64_run32_eq : (box19941_27_gram64_run0.bind (run row19941Orientation.signs 5 0x809480a3906260529271)) = box19941_27_gram64_run32 := by decide +kernel

private theorem box19941_27_gram64_run : box19941_27_gram63_left.bind (run row19941Orientation.signs 37 0x809480a390626052927197617261a0517231503161b4a0b460b4918450b140b19781b67184b064b021306120321060b49184a8b387b3a1b381b3b0732153a3b153b140b1b671b731b031) = box19941_27_gram64_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x809480a390626052927197617261a0517231503161b4a0b460b4918450b140b19781b67184b064b021306120321060b49184a8b387b3a1b381b3b0732153a3b153b140b1b671b731b031 box19941_27_gram64_run0_eq (box19941_27_gram64_run32_eq)

def box19941_27_gram64 : Tree 12 := .close 37 0x809480a390626052927197617261a0517231503161b4a0b460b4918450b140b19781b67184b064b021306120321060b49184a8b387b3a1b381b3b0732153a3b153b140b1b671b731b031
private theorem box19941_27_gram64_checked : box19941_27_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram64_run (by decide +kernel)

private def box19941_27_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram63_right.bind (run row19941Orientation.signs 29 0x6540652060b4b05450626052b67164b061b0b680652060b4869480b3b7a3b65260526532a3b163b150b140b1b671b251b03164b0213061203210))).map Grid.toRows)
private def box19941_27_gram65_run0 : Option (Grid 12) := box19941_27_gram65_run0Rows.map Grid.ofRows
private theorem box19941_27_gram65_run0_eq : (box19941_27_gram63_right.bind (run row19941Orientation.signs 29 0x6540652060b4b05450626052b67164b061b0b680652060b4869480b3b7a3b65260526532a3b163b150b140b1b671b251b03164b0213061203210)) = box19941_27_gram65_run0 := by decide +kernel

private theorem box19941_27_gram65_run : box19941_27_gram63_right.bind (run row19941Orientation.signs 29 0x6540652060b4b05450626052b67164b061b0b680652060b4869480b3b7a3b65260526532a3b163b150b140b1b671b251b03164b0213061203210) = box19941_27_gram65_run0 :=
  box19941_27_gram65_run0_eq

def box19941_27_gram65 : Tree 12 := .close 29 0x6540652060b4b05450626052b67164b061b0b680652060b4869480b3b7a3b65260526532a3b163b150b140b1b671b251b03164b0213061203210
private theorem box19941_27_gram65_checked : box19941_27_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram65_run (by decide +kernel)

def box19941_27_gram63 : Tree 12 := .split 18 0x71832153b652605250b184b0a1b460b481b3b07354b153b170b140b1b671b251b731b031 3 11 (-135538463514768) box19941_27_gram64 box19941_27_gram65
private theorem box19941_27_gram63_checked : box19941_27_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram61_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram63_run box19941_27_gram63_left_eq box19941_27_gram63_right_eq box19941_27_gram64_checked box19941_27_gram65_checked

def box19941_27_gram61 : Tree 12 := .split 7 0x653263b8b671612074ba60b4b671 1 11 (56469131784667) box19941_27_gram62 box19941_27_gram63
private theorem box19941_27_gram61_checked : box19941_27_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram61_run box19941_27_gram61_left_eq box19941_27_gram61_right_eq box19941_27_gram62_checked box19941_27_gram63_checked

private def box19941_27_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram60_right.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_27_gram66_run0 : Option (Grid 12) := box19941_27_gram66_run0Rows.map Grid.ofRows
private theorem box19941_27_gram66_run0_eq : (box19941_27_gram60_right.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_27_gram66_run0 := by decide +kernel

private theorem box19941_27_gram66_run : box19941_27_gram60_right.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_27_gram66_run0 :=
  box19941_27_gram66_run0_eq

private def box19941_27_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram66_run0 0 0 4 11 (45173512966082) false).map Grid.toRows)
private def box19941_27_gram66_left : Option (Grid 12) := box19941_27_gram66_leftRows.map Grid.ofRows
private theorem box19941_27_gram66_left_eq : splitChild? row19941Orientation.signs box19941_27_gram66_run0 0 0 4 11 (45173512966082) false = box19941_27_gram66_left := by decide +kernel

private def box19941_27_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram66_run0 0 0 4 11 (45173512966082) true).map Grid.toRows)
private def box19941_27_gram66_right : Option (Grid 12) := box19941_27_gram66_rightRows.map Grid.ofRows
private theorem box19941_27_gram66_right_eq : splitChild? row19941Orientation.signs box19941_27_gram66_run0 0 0 4 11 (45173512966082) true = box19941_27_gram66_right := by decide +kernel

private def box19941_27_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram66_left.bind (run row19941Orientation.signs 14 0x653263b8b671612060b49184a8b3b671a34184b0a9b4a1b443b140b1))).map Grid.toRows)
private def box19941_27_gram67_run0 : Option (Grid 12) := box19941_27_gram67_run0Rows.map Grid.ofRows
private theorem box19941_27_gram67_run0_eq : (box19941_27_gram66_left.bind (run row19941Orientation.signs 14 0x653263b8b671612060b49184a8b3b671a34184b0a9b4a1b443b140b1)) = box19941_27_gram67_run0 := by decide +kernel

private theorem box19941_27_gram67_run : box19941_27_gram66_left.bind (run row19941Orientation.signs 14 0x653263b8b671612060b49184a8b3b671a34184b0a9b4a1b443b140b1) = box19941_27_gram67_run0 :=
  box19941_27_gram67_run0_eq

private def box19941_27_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram67_run0 0 0 1 11 (56469131784667) false).map Grid.toRows)
private def box19941_27_gram67_left : Option (Grid 12) := box19941_27_gram67_leftRows.map Grid.ofRows
private theorem box19941_27_gram67_left_eq : splitChild? row19941Orientation.signs box19941_27_gram67_run0 0 0 1 11 (56469131784667) false = box19941_27_gram67_left := by decide +kernel

private def box19941_27_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram67_run0 0 0 1 11 (56469131784667) true).map Grid.toRows)
private def box19941_27_gram67_right : Option (Grid 12) := box19941_27_gram67_rightRows.map Grid.ofRows
private theorem box19941_27_gram67_right_eq : splitChild? row19941Orientation.signs box19941_27_gram67_run0 0 0 1 11 (56469131784667) true = box19941_27_gram67_right := by decide +kernel

private def box19941_27_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram67_left.bind (run row19941Orientation.signs 32 0x40988094906284b092a09286907660b486949084a964976482a380a3a25360526532b67163515341904184b064b061b0a630431074baa2b5a5b4a0b460b4a8b380a3b652605254b1a3b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_27_gram68_run0 : Option (Grid 12) := box19941_27_gram68_run0Rows.map Grid.ofRows
private theorem box19941_27_gram68_run0_eq : (box19941_27_gram67_left.bind (run row19941Orientation.signs 32 0x40988094906284b092a09286907660b486949084a964976482a380a3a25360526532b67163515341904184b064b061b0a630431074baa2b5a5b4a0b460b4a8b380a3b652605254b1a3b1a0b150b140b1b671b251b731b031)) = box19941_27_gram68_run0 := by decide +kernel

private def box19941_27_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram68_run0.bind (run row19941Orientation.signs 12 0x40988094906284b092a09286907660b486949084a9649764))).map Grid.toRows)
private def box19941_27_gram68_run32 : Option (Grid 12) := box19941_27_gram68_run32Rows.map Grid.ofRows
private theorem box19941_27_gram68_run32_eq : (box19941_27_gram68_run0.bind (run row19941Orientation.signs 12 0x40988094906284b092a09286907660b486949084a9649764)) = box19941_27_gram68_run32 := by decide +kernel

private theorem box19941_27_gram68_run : box19941_27_gram67_left.bind (run row19941Orientation.signs 44 0x40988094906284b092a09286907660b486949084a964976482a380a3a25360526532b67163515341904184b064b061b0a630431074baa2b5a5b4a0b460b4a8b380a3b652605254b1a3b1a0b150b140b1b671b251b731b031) = box19941_27_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x40988094906284b092a09286907660b486949084a964976482a380a3a25360526532b67163515341904184b064b061b0a630431074baa2b5a5b4a0b460b4a8b380a3b652605254b1a3b1a0b150b140b1b671b251b731b031 box19941_27_gram68_run0_eq (box19941_27_gram68_run32_eq)

def box19941_27_gram68 : Tree 12 := .close 44 0x40988094906284b092a09286907660b486949084a964976482a380a3a25360526532b67163515341904184b064b061b0a630431074baa2b5a5b4a0b460b4a8b380a3b652605254b1a3b1a0b150b140b1b671b251b731b031
private theorem box19941_27_gram68_checked : box19941_27_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram68_run (by decide +kernel)

private def box19941_27_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram67_right.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b143a1b671b251a051534184b064b021306120321043baa5b4a1b4a0b460b4a8b381b3b0732153b652605254b1a3b153b1a0b170b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_27_gram69_run0 : Option (Grid 12) := box19941_27_gram69_run0Rows.map Grid.ofRows
private theorem box19941_27_gram69_run0_eq : (box19941_27_gram67_right.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b143a1b671b251a051534184b064b021306120321043baa5b4a1b4a0b460b4a8b381b3b0732153b652605254b1a3b153b1a0b170b150b140b1b671b251b731b031)) = box19941_27_gram69_run0 := by decide +kernel

private def box19941_27_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram69_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b1))).map Grid.toRows)
private def box19941_27_gram69_run32 : Option (Grid 12) := box19941_27_gram69_run32Rows.map Grid.ofRows
private theorem box19941_27_gram69_run32_eq : (box19941_27_gram69_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b1)) = box19941_27_gram69_run32 := by decide +kernel

private def box19941_27_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram69_run32.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b48694918490842153))).map Grid.toRows)
private def box19941_27_gram69_run64 : Option (Grid 12) := box19941_27_gram69_run64Rows.map Grid.ofRows
private theorem box19941_27_gram69_run64_eq : (box19941_27_gram69_run32.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b48694918490842153)) = box19941_27_gram69_run64 := by decide +kernel

private def box19941_27_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram69_run64.bind (run row19941Orientation.signs 25 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b4))).map Grid.toRows)
private def box19941_27_gram69_run96 : Option (Grid 12) := box19941_27_gram69_run96Rows.map Grid.ofRows
private theorem box19941_27_gram69_run96_eq : (box19941_27_gram69_run64.bind (run row19941Orientation.signs 25 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b4)) = box19941_27_gram69_run96 := by decide +kernel

private theorem box19941_27_gram69_run : box19941_27_gram67_right.bind (run row19941Orientation.signs 121 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b143a1b671b251a051534184b064b021306120321043baa5b4a1b4a0b460b4a8b381b3b0732153b652605254b1a3b153b1a0b170b150b140b1b671b251b731b031) = box19941_27_gram69_run96 :=
  run_from_eq row19941Orientation.signs 32 89 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b143a1b671b251a051534184b064b021306120321043baa5b4a1b4a0b460b4a8b381b3b0732153b652605254b1a3b153b1a0b170b150b140b1b671b251b731b031 box19941_27_gram69_run0_eq (run_from_eq row19941Orientation.signs 32 57 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b1 box19941_27_gram69_run32_eq (run_from_eq row19941Orientation.signs 32 25 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b48694918490842153 box19941_27_gram69_run64_eq (box19941_27_gram69_run96_eq)))

def box19941_27_gram69 : Tree 12 := .close 121 0x31909130931093b891b491a4908480a3906292b1b251a0518490b980b940a940b26560b490625062653292a0b680a9b460b48694a253906264b163b192a1b680b940213061203210a2b561b460b486942153906264b192a1b251b680213061203210a2b5b26561b460b4869491849084215364b1b25184b0b680213061203210869480a32153b65264b1b251a0515341904184b021306120321061b4a0b460b49184a8b380a32153b6526052a3b150b140b143a1b671b251a051534184b064b021306120321043baa5b4a1b4a0b460b4a8b381b3b0732153b652605254b1a3b153b1a0b170b150b140b1b671b251b731b031
private theorem box19941_27_gram69_checked : box19941_27_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram69_run (by decide +kernel)

def box19941_27_gram67 : Tree 12 := .split 14 0x653263b8b671612060b49184a8b3b671a34184b0a9b4a1b443b140b1 1 11 (56469131784667) box19941_27_gram68 box19941_27_gram69
private theorem box19941_27_gram67_checked : box19941_27_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram67_run box19941_27_gram67_left_eq box19941_27_gram67_right_eq box19941_27_gram68_checked box19941_27_gram69_checked

private def box19941_27_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram66_right.bind (run row19941Orientation.signs 12 0x9184653263b8b67184b0612060b4b67171baa9b4a1b440b1))).map Grid.toRows)
private def box19941_27_gram70_run0 : Option (Grid 12) := box19941_27_gram70_run0Rows.map Grid.ofRows
private theorem box19941_27_gram70_run0_eq : (box19941_27_gram66_right.bind (run row19941Orientation.signs 12 0x9184653263b8b67184b0612060b4b67171baa9b4a1b440b1)) = box19941_27_gram70_run0 := by decide +kernel

private theorem box19941_27_gram70_run : box19941_27_gram66_right.bind (run row19941Orientation.signs 12 0x9184653263b8b67184b0612060b4b67171baa9b4a1b440b1) = box19941_27_gram70_run0 :=
  box19941_27_gram70_run0_eq

private def box19941_27_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram70_run0 0 0 1 11 (56469131784667) false).map Grid.toRows)
private def box19941_27_gram70_left : Option (Grid 12) := box19941_27_gram70_leftRows.map Grid.ofRows
private theorem box19941_27_gram70_left_eq : splitChild? row19941Orientation.signs box19941_27_gram70_run0 0 0 1 11 (56469131784667) false = box19941_27_gram70_left := by decide +kernel

private def box19941_27_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram70_run0 0 0 1 11 (56469131784667) true).map Grid.toRows)
private def box19941_27_gram70_right : Option (Grid 12) := box19941_27_gram70_rightRows.map Grid.ofRows
private theorem box19941_27_gram70_right_eq : splitChild? row19941Orientation.signs box19941_27_gram70_run0 0 0 1 11 (56469131784667) true = box19941_27_gram70_right := by decide +kernel

private def box19941_27_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram70_left.bind (run row19941Orientation.signs 32 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4869491849084a96480a3a2532153b6715341904184b064b061b0a6304310a2b5a5b4a1b4a0b460b4a8b3b652605254b1a3b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_27_gram71_run0 : Option (Grid 12) := box19941_27_gram71_run0Rows.map Grid.ofRows
private theorem box19941_27_gram71_run0_eq : (box19941_27_gram70_left.bind (run row19941Orientation.signs 32 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4869491849084a96480a3a2532153b6715341904184b064b061b0a6304310a2b5a5b4a1b4a0b460b4a8b3b652605254b1a3b1a0b150b140b1b671b251b731b031)) = box19941_27_gram71_run0 := by decide +kernel

private def box19941_27_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram71_run0.bind (run row19941Orientation.signs 19 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4))).map Grid.toRows)
private def box19941_27_gram71_run32 : Option (Grid 12) := box19941_27_gram71_run32Rows.map Grid.ofRows
private theorem box19941_27_gram71_run32_eq : (box19941_27_gram71_run0.bind (run row19941Orientation.signs 19 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4)) = box19941_27_gram71_run32 := by decide +kernel

private theorem box19941_27_gram71_run : box19941_27_gram70_left.bind (run row19941Orientation.signs 51 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4869491849084a96480a3a2532153b6715341904184b064b061b0a6304310a2b5a5b4a1b4a0b460b4a8b3b652605254b1a3b1a0b150b140b1b671b251b731b031) = box19941_27_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4869491849084a96480a3a2532153b6715341904184b064b061b0a6304310a2b5a5b4a1b4a0b460b4a8b3b652605254b1a3b1a0b150b140b1b671b251b731b031 box19941_27_gram71_run0_eq (box19941_27_gram71_run32_eq)

def box19941_27_gram71 : Tree 12 := .close 51 0xb84181b0849081308094b054906250626052653292a1635184b061b0b680a9402130321060b4869491849084a96480a3a2532153b6715341904184b064b061b0a6304310a2b5a5b4a1b4a0b460b4a8b3b652605254b1a3b1a0b150b140b1b671b251b731b031
private theorem box19941_27_gram71_checked : box19941_27_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram70_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram71_run (by decide +kernel)

private def box19941_27_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram70_right.bind (run row19941Orientation.signs 32 0xb65284b021303210a2b5b26561b460b4918480a3b671b251a051904184b064b0213061209184a8b380a321536052a3b150b140b184b0321071baa5b4a1b4a0b4a8b381b3b073215354b1a3b153b1a0b170b1b731b031))).map Grid.toRows)
private def box19941_27_gram72_run0 : Option (Grid 12) := box19941_27_gram72_run0Rows.map Grid.ofRows
private theorem box19941_27_gram72_run0_eq : (box19941_27_gram70_right.bind (run row19941Orientation.signs 32 0xb65284b021303210a2b5b26561b460b4918480a3b671b251a051904184b064b0213061209184a8b380a321536052a3b150b140b184b0321071baa5b4a1b4a0b4a8b381b3b073215354b1a3b153b1a0b170b1b731b031)) = box19941_27_gram72_run0 := by decide +kernel

private def box19941_27_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram72_run0.bind (run row19941Orientation.signs 11 0xb65284b021303210a2b5b26561b460b4918480a3b671))).map Grid.toRows)
private def box19941_27_gram72_run32 : Option (Grid 12) := box19941_27_gram72_run32Rows.map Grid.ofRows
private theorem box19941_27_gram72_run32_eq : (box19941_27_gram72_run0.bind (run row19941Orientation.signs 11 0xb65284b021303210a2b5b26561b460b4918480a3b671)) = box19941_27_gram72_run32 := by decide +kernel

private theorem box19941_27_gram72_run : box19941_27_gram70_right.bind (run row19941Orientation.signs 43 0xb65284b021303210a2b5b26561b460b4918480a3b671b251a051904184b064b0213061209184a8b380a321536052a3b150b140b184b0321071baa5b4a1b4a0b4a8b381b3b073215354b1a3b153b1a0b170b1b731b031) = box19941_27_gram72_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xb65284b021303210a2b5b26561b460b4918480a3b671b251a051904184b064b0213061209184a8b380a321536052a3b150b140b184b0321071baa5b4a1b4a0b4a8b381b3b073215354b1a3b153b1a0b170b1b731b031 box19941_27_gram72_run0_eq (box19941_27_gram72_run32_eq)

private def box19941_27_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram72_run32 0 0 3 11 (-135538463514768) false).map Grid.toRows)
private def box19941_27_gram72_left : Option (Grid 12) := box19941_27_gram72_leftRows.map Grid.ofRows
private theorem box19941_27_gram72_left_eq : splitChild? row19941Orientation.signs box19941_27_gram72_run32 0 0 3 11 (-135538463514768) false = box19941_27_gram72_left := by decide +kernel

private def box19941_27_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram72_run32 0 0 3 11 (-135538463514768) true).map Grid.toRows)
private def box19941_27_gram72_right : Option (Grid 12) := box19941_27_gram72_rightRows.map Grid.ofRows
private theorem box19941_27_gram72_right_eq : splitChild? row19941Orientation.signs box19941_27_gram72_run32 0 0 3 11 (-135538463514768) true = box19941_27_gram72_right := by decide +kernel

private def box19941_27_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram72_left.bind (run row19941Orientation.signs 32 0x81308094817380739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b07321539062653263b153b192a1b671b731b031213061203210))).map Grid.toRows)
private def box19941_27_gram73_run0 : Option (Grid 12) := box19941_27_gram73_run0Rows.map Grid.ofRows
private theorem box19941_27_gram73_run0_eq : (box19941_27_gram72_left.bind (run row19941Orientation.signs 32 0x81308094817380739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b07321539062653263b153b192a1b671b731b031213061203210)) = box19941_27_gram73_run0 := by decide +kernel

private def box19941_27_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram73_run0.bind (run row19941Orientation.signs 4 0x8130809481738073))).map Grid.toRows)
private def box19941_27_gram73_run32 : Option (Grid 12) := box19941_27_gram73_run32Rows.map Grid.ofRows
private theorem box19941_27_gram73_run32_eq : (box19941_27_gram73_run0.bind (run row19941Orientation.signs 4 0x8130809481738073)) = box19941_27_gram73_run32 := by decide +kernel

private theorem box19941_27_gram73_run : box19941_27_gram72_left.bind (run row19941Orientation.signs 36 0x81308094817380739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b07321539062653263b153b192a1b671b731b031213061203210) = box19941_27_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x81308094817380739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b07321539062653263b153b192a1b671b731b031213061203210 box19941_27_gram73_run0_eq (box19941_27_gram73_run32_eq)

def box19941_27_gram73 : Tree 12 := .close 36 0x81308094817380739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b07321539062653263b153b192a1b671b731b031213061203210
private theorem box19941_27_gram73_checked : box19941_27_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram73_run (by decide +kernel)

private def box19941_27_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram72_right.bind (run row19941Orientation.signs 31 0x9084906490626052653284b064b063a092a0a940a6306320a0b460b4908480b3a253906260526532a3b163b160b150b140b192a1b671b031213061203210))).map Grid.toRows)
private def box19941_27_gram74_run0 : Option (Grid 12) := box19941_27_gram74_run0Rows.map Grid.ofRows
private theorem box19941_27_gram74_run0_eq : (box19941_27_gram72_right.bind (run row19941Orientation.signs 31 0x9084906490626052653284b064b063a092a0a940a6306320a0b460b4908480b3a253906260526532a3b163b160b150b140b192a1b671b031213061203210)) = box19941_27_gram74_run0 := by decide +kernel

private theorem box19941_27_gram74_run : box19941_27_gram72_right.bind (run row19941Orientation.signs 31 0x9084906490626052653284b064b063a092a0a940a6306320a0b460b4908480b3a253906260526532a3b163b160b150b140b192a1b671b031213061203210) = box19941_27_gram74_run0 :=
  box19941_27_gram74_run0_eq

def box19941_27_gram74 : Tree 12 := .close 31 0x9084906490626052653284b064b063a092a0a940a6306320a0b460b4908480b3a253906260526532a3b163b160b150b140b192a1b671b031213061203210
private theorem box19941_27_gram74_checked : box19941_27_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram74_run (by decide +kernel)

def box19941_27_gram72 : Tree 12 := .split 43 0xb65284b021303210a2b5b26561b460b4918480a3b671b251a051904184b064b0213061209184a8b380a321536052a3b150b140b184b0321071baa5b4a1b4a0b4a8b381b3b073215354b1a3b153b1a0b170b1b731b031 3 11 (-135538463514768) box19941_27_gram73 box19941_27_gram74
private theorem box19941_27_gram72_checked : box19941_27_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram72_run box19941_27_gram72_left_eq box19941_27_gram72_right_eq box19941_27_gram73_checked box19941_27_gram74_checked

def box19941_27_gram70 : Tree 12 := .split 12 0x9184653263b8b67184b0612060b4b67171baa9b4a1b440b1 1 11 (56469131784667) box19941_27_gram71 box19941_27_gram72
private theorem box19941_27_gram70_checked : box19941_27_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram70_run box19941_27_gram70_left_eq box19941_27_gram70_right_eq box19941_27_gram71_checked box19941_27_gram72_checked

def box19941_27_gram66 : Tree 12 := .split 2 0xa051a1b4 4 11 (45173512966082) box19941_27_gram67 box19941_27_gram70
private theorem box19941_27_gram66_checked : box19941_27_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram60_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram66_run box19941_27_gram66_left_eq box19941_27_gram66_right_eq box19941_27_gram67_checked box19941_27_gram70_checked

def box19941_27_gram60 : Tree 12 := .split 13 0x65716120605250b140b1b07370817183817387b381b3b731b031 4 11 (39525703556789) box19941_27_gram61 box19941_27_gram66
private theorem box19941_27_gram60_checked : box19941_27_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram60_run box19941_27_gram60_left_eq box19941_27_gram60_right_eq box19941_27_gram61_checked box19941_27_gram66_checked

private def box19941_27_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram59_right.bind (run row19941Orientation.signs 32 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b061b063205310431080b3605250b140b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram75_run0 : Option (Grid 12) := box19941_27_gram75_run0Rows.map Grid.ofRows
private theorem box19941_27_gram75_run0_eq : (box19941_27_gram59_right.bind (run row19941Orientation.signs 32 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b061b063205310431080b3605250b140b1b031b073708187b381b3)) = box19941_27_gram75_run0 := by decide +kernel

private def box19941_27_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram75_run0.bind (run row19941Orientation.signs 30 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b652))).map Grid.toRows)
private def box19941_27_gram75_run32 : Option (Grid 12) := box19941_27_gram75_run32Rows.map Grid.ofRows
private theorem box19941_27_gram75_run32_eq : (box19941_27_gram75_run0.bind (run row19941Orientation.signs 30 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b652)) = box19941_27_gram75_run32 := by decide +kernel

private theorem box19941_27_gram75_run : box19941_27_gram59_right.bind (run row19941Orientation.signs 62 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b061b063205310431080b3605250b140b1b031b073708187b381b3) = box19941_27_gram75_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b061b063205310431080b3605250b140b1b031b073708187b381b3 box19941_27_gram75_run0_eq (box19941_27_gram75_run32_eq)

def box19941_27_gram75 : Tree 12 := .close 62 0x10b5b0645062b6526052653264b160b1b651635161b0b680654061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b061b063205310431080b3605250b140b1b031b073708187b381b3
private theorem box19941_27_gram75_checked : box19941_27_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram59_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram75_run (by decide +kernel)

def box19941_27_gram59 : Tree 12 := .split 6 0xb65254b1b671b251b051b731 3 11 (-129890654105475) box19941_27_gram60 box19941_27_gram75
theorem box19941_27_gram59_checked : box19941_27_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram59_run box19941_27_gram59_left_eq box19941_27_gram59_right_eq box19941_27_gram60_checked box19941_27_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
