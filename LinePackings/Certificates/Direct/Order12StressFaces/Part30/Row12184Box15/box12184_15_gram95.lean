module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram83_right.bind (run row12184Orientation.signs 14 0x53b7b3a2b26553a032a05360a25065205310a0756075a05260525170))).map Grid.toRows)
private def box12184_15_gram95_run0 : Option (Grid 12) := box12184_15_gram95_run0Rows.map Grid.ofRows
private theorem box12184_15_gram95_run0_eq : (box12184_15_gram83_right.bind (run row12184Orientation.signs 14 0x53b7b3a2b26553a032a05360a25065205310a0756075a05260525170)) = box12184_15_gram95_run0 := by decide +kernel

private theorem box12184_15_gram95_run : box12184_15_gram83_right.bind (run row12184Orientation.signs 14 0x53b7b3a2b26553a032a05360a25065205310a0756075a05260525170) = box12184_15_gram95_run0 :=
  box12184_15_gram95_run0_eq

private def box12184_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram95_run0 0 0 0 7 (187705735890370) false).map Grid.toRows)
private def box12184_15_gram95_left : Option (Grid 12) := box12184_15_gram95_leftRows.map Grid.ofRows
private theorem box12184_15_gram95_left_eq : splitChild? row12184Orientation.signs box12184_15_gram95_run0 0 0 0 7 (187705735890370) false = box12184_15_gram95_left := by decide +kernel

private def box12184_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram95_run0 0 0 0 7 (187705735890370) true).map Grid.toRows)
private def box12184_15_gram95_right : Option (Grid 12) := box12184_15_gram95_rightRows.map Grid.ofRows
private theorem box12184_15_gram95_right_eq : splitChild? row12184Orientation.signs box12184_15_gram95_run0 0 0 0 7 (187705735890370) true = box12184_15_gram95_right := by decide +kernel

private def box12184_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram95_left.bind (run row12184Orientation.signs 4 0xa6b5b67565326370))).map Grid.toRows)
private def box12184_15_gram96_run0 : Option (Grid 12) := box12184_15_gram96_run0Rows.map Grid.ofRows
private theorem box12184_15_gram96_run0_eq : (box12184_15_gram95_left.bind (run row12184Orientation.signs 4 0xa6b5b67565326370)) = box12184_15_gram96_run0 := by decide +kernel

private theorem box12184_15_gram96_run : box12184_15_gram95_left.bind (run row12184Orientation.signs 4 0xa6b5b67565326370) = box12184_15_gram96_run0 :=
  box12184_15_gram96_run0_eq

private def box12184_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram96_run0 0 0 0 5 (153504330869489) false).map Grid.toRows)
private def box12184_15_gram96_left : Option (Grid 12) := box12184_15_gram96_leftRows.map Grid.ofRows
private theorem box12184_15_gram96_left_eq : splitChild? row12184Orientation.signs box12184_15_gram96_run0 0 0 0 5 (153504330869489) false = box12184_15_gram96_left := by decide +kernel

private def box12184_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram96_run0 0 0 0 5 (153504330869489) true).map Grid.toRows)
private def box12184_15_gram96_right : Option (Grid 12) := box12184_15_gram96_rightRows.map Grid.ofRows
private theorem box12184_15_gram96_right_eq : splitChild? row12184Orientation.signs box12184_15_gram96_run0 0 0 0 5 (153504330869489) true = box12184_15_gram96_right := by decide +kernel

private def box12184_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram96_left.bind (run row12184Orientation.signs 32 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7b6a7b986a675b375b073653286b053a032a086b9a3b7b6a7b986a675b375637580a3b073653286b053a032a0a25086b9a3b7b6a7b0a5a675b375a075653253a0))).map Grid.toRows)
private def box12184_15_gram97_run0 : Option (Grid 12) := box12184_15_gram97_run0Rows.map Grid.ofRows
private theorem box12184_15_gram97_run0_eq : (box12184_15_gram96_left.bind (run row12184Orientation.signs 32 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7b6a7b986a675b375b073653286b053a032a086b9a3b7b6a7b986a675b375637580a3b073653286b053a032a0a25086b9a3b7b6a7b0a5a675b375a075653253a0)) = box12184_15_gram97_run0 := by decide +kernel

private def box12184_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram97_run0.bind (run row12184Orientation.signs 10 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7))).map Grid.toRows)
private def box12184_15_gram97_run32 : Option (Grid 12) := box12184_15_gram97_run32Rows.map Grid.ofRows
private theorem box12184_15_gram97_run32_eq : (box12184_15_gram97_run0.bind (run row12184Orientation.signs 10 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7)) = box12184_15_gram97_run32 := by decide +kernel

private theorem box12184_15_gram97_run : box12184_15_gram96_left.bind (run row12184Orientation.signs 42 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7b6a7b986a675b375b073653286b053a032a086b9a3b7b6a7b986a675b375637580a3b073653286b053a032a0a25086b9a3b7b6a7b0a5a675b375a075653253a0) = box12184_15_gram97_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7b6a7b986a675b375b073653286b053a032a086b9a3b7b6a7b986a675b375637580a3b073653286b053a032a0a25086b9a3b7b6a7b0a5a675b375a075653253a0 box12184_15_gram97_run0_eq (box12184_15_gram97_run32_eq)

private def box12184_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram97_run32 0 0 0 7 (176709175010836) false).map Grid.toRows)
private def box12184_15_gram97_left : Option (Grid 12) := box12184_15_gram97_leftRows.map Grid.ofRows
private theorem box12184_15_gram97_left_eq : splitChild? row12184Orientation.signs box12184_15_gram97_run32 0 0 0 7 (176709175010836) false = box12184_15_gram97_left := by decide +kernel

private def box12184_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram97_run32 0 0 0 7 (176709175010836) true).map Grid.toRows)
private def box12184_15_gram97_right : Option (Grid 12) := box12184_15_gram97_rightRows.map Grid.ofRows
private theorem box12184_15_gram97_right_eq : splitChild? row12184Orientation.signs box12184_15_gram97_run32 0 0 0 7 (176709175010836) true = box12184_15_gram97_right := by decide +kernel

private def box12184_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram97_left.bind (run row12184Orientation.signs 32 0xa16464b061b06498849661a440b186b064b0b4a084a086b9b6a7b986a675653240b140a1a8b086b032a0a1b7637580a3b173b073a2536532a8b0b170b130a3b7b375b075637053707130))).map Grid.toRows)
private def box12184_15_gram98_run0 : Option (Grid 12) := box12184_15_gram98_run0Rows.map Grid.ofRows
private theorem box12184_15_gram98_run0_eq : (box12184_15_gram97_left.bind (run row12184Orientation.signs 32 0xa16464b061b06498849661a440b186b064b0b4a084a086b9b6a7b986a675653240b140a1a8b086b032a0a1b7637580a3b173b073a2536532a8b0b170b130a3b7b375b075637053707130)) = box12184_15_gram98_run0 := by decide +kernel

private def box12184_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram98_run0.bind (run row12184Orientation.signs 5 0xa16464b061b064988496))).map Grid.toRows)
private def box12184_15_gram98_run32 : Option (Grid 12) := box12184_15_gram98_run32Rows.map Grid.ofRows
private theorem box12184_15_gram98_run32_eq : (box12184_15_gram98_run0.bind (run row12184Orientation.signs 5 0xa16464b061b064988496)) = box12184_15_gram98_run32 := by decide +kernel

private theorem box12184_15_gram98_run : box12184_15_gram97_left.bind (run row12184Orientation.signs 37 0xa16464b061b06498849661a440b186b064b0b4a084a086b9b6a7b986a675653240b140a1a8b086b032a0a1b7637580a3b173b073a2536532a8b0b170b130a3b7b375b075637053707130) = box12184_15_gram98_run32 :=
  run_from_eq row12184Orientation.signs 32 5 0xa16464b061b06498849661a440b186b064b0b4a084a086b9b6a7b986a675653240b140a1a8b086b032a0a1b7637580a3b173b073a2536532a8b0b170b130a3b7b375b075637053707130 box12184_15_gram98_run0_eq (box12184_15_gram98_run32_eq)

def box12184_15_gram98 : Tree 12 := .close 37 0xa16464b061b06498849661a440b186b064b0b4a084a086b9b6a7b986a675653240b140a1a8b086b032a0a1b7637580a3b173b073a2536532a8b0b170b130a3b7b375b075637053707130
private theorem box12184_15_gram98_checked : box12184_15_gram98.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram98_run (by decide +kernel)

private def box12184_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram97_right.bind (run row12184Orientation.signs 32 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b1739062653240a1a8b086b053a0b2a032a06370b170a250a13086b9b6a792b6b9865176b0a5a6756175b075a075607580a3b1736532a8b086b053a0b2a06370617051707130))).map Grid.toRows)
private def box12184_15_gram99_run0 : Option (Grid 12) := box12184_15_gram99_run0Rows.map Grid.ofRows
private theorem box12184_15_gram99_run0_eq : (box12184_15_gram97_right.bind (run row12184Orientation.signs 32 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b1739062653240a1a8b086b053a0b2a032a06370b170a250a13086b9b6a792b6b9865176b0a5a6756175b075a075607580a3b1736532a8b086b053a0b2a06370617051707130)) = box12184_15_gram99_run0 := by decide +kernel

private def box12184_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram99_run0.bind (run row12184Orientation.signs 32 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b17390626532))).map Grid.toRows)
private def box12184_15_gram99_run32 : Option (Grid 12) := box12184_15_gram99_run32Rows.map Grid.ofRows
private theorem box12184_15_gram99_run32_eq : (box12184_15_gram99_run0.bind (run row12184Orientation.signs 32 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b17390626532)) = box12184_15_gram99_run32 := by decide +kernel

private def box12184_15_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram99_run32.bind (run row12184Orientation.signs 12 0xb196b986b17691a461a4869486b064b0b4a084a0a980a130))).map Grid.toRows)
private def box12184_15_gram99_run64 : Option (Grid 12) := box12184_15_gram99_run64Rows.map Grid.ofRows
private theorem box12184_15_gram99_run64_eq : (box12184_15_gram99_run32.bind (run row12184Orientation.signs 12 0xb196b986b17691a461a4869486b064b0b4a084a0a980a130)) = box12184_15_gram99_run64 := by decide +kernel

private theorem box12184_15_gram99_run : box12184_15_gram97_right.bind (run row12184Orientation.signs 76 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b1739062653240a1a8b086b053a0b2a032a06370b170a250a13086b9b6a792b6b9865176b0a5a6756175b075a075607580a3b1736532a8b086b053a0b2a06370617051707130) = box12184_15_gram99_run64 :=
  run_from_eq row12184Orientation.signs 32 44 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b1739062653240a1a8b086b053a0b2a032a06370b170a250a13086b9b6a792b6b9865176b0a5a6756175b075a075607580a3b1736532a8b086b053a0b2a06370617051707130 box12184_15_gram99_run0_eq (run_from_eq row12184Orientation.signs 32 12 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b17390626532 box12184_15_gram99_run32_eq (box12184_15_gram99_run64_eq))

def box12184_15_gram99 : Tree 12 := .close 76 0xb196b986b17691a461a4869486b064b0b4a084a0a980a1306498a3b7b6a790b68496a675b37580a3653264b140b1a8b086b0b4a084a053a032a0b98086b9a3b7b6a790b6b986a2b5b2a5a675b375b17580a3b1739062653240a1a8b086b053a0b2a032a06370b170a250a13086b9b6a792b6b9865176b0a5a6756175b075a075607580a3b1736532a8b086b053a0b2a06370617051707130
private theorem box12184_15_gram99_checked : box12184_15_gram99.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram99_run (by decide +kernel)

def box12184_15_gram97 : Tree 12 := .split 42 0x80a3b073a8b0a3b7b37553a032a0613086b9a3b7b6a7b986a675b375b073653286b053a032a086b9a3b7b6a7b986a675b375637580a3b073653286b053a032a0a25086b9a3b7b6a7b0a5a675b375a075653253a0 0 7 (176709175010836) box12184_15_gram98 box12184_15_gram99
private theorem box12184_15_gram97_checked : box12184_15_gram97.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram97_run box12184_15_gram97_left_eq box12184_15_gram97_right_eq box12184_15_gram98_checked box12184_15_gram99_checked

private def box12184_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram96_right.bind (run row12184Orientation.signs 32 0x304143a0409890b684a0b98090b6b98680a3906240a1a8b086b0a13086b9a3b7b6a792b6b986a675b37580a3b2a05360a250652086b9b6a7b0a5a6756375a0756075a05260526520))).map Grid.toRows)
private def box12184_15_gram100_run0 : Option (Grid 12) := box12184_15_gram100_run0Rows.map Grid.ofRows
private theorem box12184_15_gram100_run0_eq : (box12184_15_gram96_right.bind (run row12184Orientation.signs 32 0x304143a0409890b684a0b98090b6b98680a3906240a1a8b086b0a13086b9a3b7b6a792b6b986a675b37580a3b2a05360a250652086b9b6a7b0a5a6756375a0756075a05260526520)) = box12184_15_gram100_run0 := by decide +kernel

private def box12184_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram100_run0.bind (run row12184Orientation.signs 4 0x304143a0409890b6))).map Grid.toRows)
private def box12184_15_gram100_run32 : Option (Grid 12) := box12184_15_gram100_run32Rows.map Grid.ofRows
private theorem box12184_15_gram100_run32_eq : (box12184_15_gram100_run0.bind (run row12184Orientation.signs 4 0x304143a0409890b6)) = box12184_15_gram100_run32 := by decide +kernel

private theorem box12184_15_gram100_run : box12184_15_gram96_right.bind (run row12184Orientation.signs 36 0x304143a0409890b684a0b98090b6b98680a3906240a1a8b086b0a13086b9a3b7b6a792b6b986a675b37580a3b2a05360a250652086b9b6a7b0a5a6756375a0756075a05260526520) = box12184_15_gram100_run32 :=
  run_from_eq row12184Orientation.signs 32 4 0x304143a0409890b684a0b98090b6b98680a3906240a1a8b086b0a13086b9a3b7b6a792b6b986a675b37580a3b2a05360a250652086b9b6a7b0a5a6756375a0756075a05260526520 box12184_15_gram100_run0_eq (box12184_15_gram100_run32_eq)

def box12184_15_gram100 : Tree 12 := .close 36 0x304143a0409890b684a0b98090b6b98680a3906240a1a8b086b0a13086b9a3b7b6a792b6b986a675b37580a3b2a05360a250652086b9b6a7b0a5a6756375a0756075a05260526520
private theorem box12184_15_gram100_checked : box12184_15_gram100.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram100_run (by decide +kernel)

def box12184_15_gram96 : Tree 12 := .split 4 0xa6b5b67565326370 0 5 (153504330869489) box12184_15_gram97 box12184_15_gram100
private theorem box12184_15_gram96_checked : box12184_15_gram96.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram96_run box12184_15_gram96_left_eq box12184_15_gram96_right_eq box12184_15_gram97_checked box12184_15_gram100_checked

private def box12184_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram95_right.bind (run row12184Orientation.signs 1 0xa170))).map Grid.toRows)
private def box12184_15_gram101_run0 : Option (Grid 12) := box12184_15_gram101_run0Rows.map Grid.ofRows
private theorem box12184_15_gram101_run0_eq : (box12184_15_gram95_right.bind (run row12184Orientation.signs 1 0xa170)) = box12184_15_gram101_run0 := by decide +kernel

private theorem box12184_15_gram101_run : box12184_15_gram95_right.bind (run row12184Orientation.signs 1 0xa170) = box12184_15_gram101_run0 :=
  box12184_15_gram101_run0_eq

def box12184_15_gram101 : Tree 12 := .close 1 0xa170
private theorem box12184_15_gram101_checked : box12184_15_gram101.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram101_run (by decide +kernel)

def box12184_15_gram95 : Tree 12 := .split 14 0x53b7b3a2b26553a032a05360a25065205310a0756075a05260525170 0 7 (187705735890370) box12184_15_gram96 box12184_15_gram101
theorem box12184_15_gram95_checked : box12184_15_gram95.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram95_run box12184_15_gram95_left_eq box12184_15_gram95_right_eq box12184_15_gram96_checked box12184_15_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
