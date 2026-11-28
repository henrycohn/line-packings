module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram288_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_25_gram289_run0 : Option (Grid 12) := box19941_25_gram289_run0Rows.map Grid.ofRows
private theorem box19941_25_gram289_run0_eq : (box19941_25_gram288_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_25_gram289_run0 := by decide +kernel

private theorem box19941_25_gram289_run : box19941_25_gram288_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_25_gram289_run0 :=
  box19941_25_gram289_run0_eq

private def box19941_25_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram289_run0 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram289_left : Option (Grid 12) := box19941_25_gram289_leftRows.map Grid.ofRows
private theorem box19941_25_gram289_left_eq : splitChild? row19941Orientation.signs box19941_25_gram289_run0 0 0 3 11 (-106521794291262) false = box19941_25_gram289_left := by decide +kernel

private def box19941_25_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram289_run0 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram289_right : Option (Grid 12) := box19941_25_gram289_rightRows.map Grid.ofRows
private theorem box19941_25_gram289_right_eq : splitChild? row19941Orientation.signs box19941_25_gram289_run0 0 0 3 11 (-106521794291262) true = box19941_25_gram289_right := by decide +kernel

private def box19941_25_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram289_left.bind (run row19941Orientation.signs 10 0x653265206320605250b1b073708187b381b3b731))).map Grid.toRows)
private def box19941_25_gram290_run0 : Option (Grid 12) := box19941_25_gram290_run0Rows.map Grid.ofRows
private theorem box19941_25_gram290_run0_eq : (box19941_25_gram289_left.bind (run row19941Orientation.signs 10 0x653265206320605250b1b073708187b381b3b731)) = box19941_25_gram290_run0 := by decide +kernel

private theorem box19941_25_gram290_run : box19941_25_gram289_left.bind (run row19941Orientation.signs 10 0x653265206320605250b1b073708187b381b3b731) = box19941_25_gram290_run0 :=
  box19941_25_gram290_run0_eq

private def box19941_25_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram290_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram290_left : Option (Grid 12) := box19941_25_gram290_leftRows.map Grid.ofRows
private theorem box19941_25_gram290_left_eq : splitChild? row19941Orientation.signs box19941_25_gram290_run0 0 0 4 11 (61157902896870) false = box19941_25_gram290_left := by decide +kernel

private def box19941_25_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram290_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram290_right : Option (Grid 12) := box19941_25_gram290_rightRows.map Grid.ofRows
private theorem box19941_25_gram290_right_eq : splitChild? row19941Orientation.signs box19941_25_gram290_run0 0 0 4 11 (61157902896870) true = box19941_25_gram290_right := by decide +kernel

private def box19941_25_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram290_left.bind (run row19941Orientation.signs 20 0xb6a7a0b4a6536153615265326320605250b140b1a34184b0b07370b1435143ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram291_run0 : Option (Grid 12) := box19941_25_gram291_run0Rows.map Grid.ofRows
private theorem box19941_25_gram291_run0_eq : (box19941_25_gram290_left.bind (run row19941Orientation.signs 20 0xb6a7a0b4a6536153615265326320605250b140b1a34184b0b07370b1435143ba71baa5b4a1b454b1)) = box19941_25_gram291_run0 := by decide +kernel

private theorem box19941_25_gram291_run : box19941_25_gram290_left.bind (run row19941Orientation.signs 20 0xb6a7a0b4a6536153615265326320605250b140b1a34184b0b07370b1435143ba71baa5b4a1b454b1) = box19941_25_gram291_run0 :=
  box19941_25_gram291_run0_eq

private def box19941_25_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram291_run0 0 0 1 11 (78169362169766) false).map Grid.toRows)
private def box19941_25_gram291_left : Option (Grid 12) := box19941_25_gram291_leftRows.map Grid.ofRows
private theorem box19941_25_gram291_left_eq : splitChild? row19941Orientation.signs box19941_25_gram291_run0 0 0 1 11 (78169362169766) false = box19941_25_gram291_left := by decide +kernel

private def box19941_25_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram291_run0 0 0 1 11 (78169362169766) true).map Grid.toRows)
private def box19941_25_gram291_right : Option (Grid 12) := box19941_25_gram291_rightRows.map Grid.ofRows
private theorem box19941_25_gram291_right_eq : splitChild? row19941Orientation.signs box19941_25_gram291_run0 0 0 1 11 (78169362169766) true = box19941_25_gram291_right := by decide +kernel

private def box19941_25_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram291_left.bind (run row19941Orientation.signs 32 0x906460539043536290626052653253b160b1b67163519041923164b061b0b6a0b68032502150b730a6306320531071baa3b4a1b461b4a0b460b486949384918484b380b38143b652605264b143b1a0b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_25_gram292_run0 : Option (Grid 12) := box19941_25_gram292_run0Rows.map Grid.ofRows
private theorem box19941_25_gram292_run0_eq : (box19941_25_gram291_left.bind (run row19941Orientation.signs 32 0x906460539043536290626052653253b160b1b67163519041923164b061b0b6a0b68032502150b730a6306320531071baa3b4a1b461b4a0b460b486949384918484b380b38143b652605264b143b1a0b150b140b1b671b251b051b731b031)) = box19941_25_gram292_run0 := by decide +kernel

private def box19941_25_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram292_run0.bind (run row19941Orientation.signs 15 0x906460539043536290626052653253b160b1b67163519041923164b061b0))).map Grid.toRows)
private def box19941_25_gram292_run32 : Option (Grid 12) := box19941_25_gram292_run32Rows.map Grid.ofRows
private theorem box19941_25_gram292_run32_eq : (box19941_25_gram292_run0.bind (run row19941Orientation.signs 15 0x906460539043536290626052653253b160b1b67163519041923164b061b0)) = box19941_25_gram292_run32 := by decide +kernel

private theorem box19941_25_gram292_run : box19941_25_gram291_left.bind (run row19941Orientation.signs 47 0x906460539043536290626052653253b160b1b67163519041923164b061b0b6a0b68032502150b730a6306320531071baa3b4a1b461b4a0b460b486949384918484b380b38143b652605264b143b1a0b150b140b1b671b251b051b731b031) = box19941_25_gram292_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x906460539043536290626052653253b160b1b67163519041923164b061b0b6a0b68032502150b730a6306320531071baa3b4a1b461b4a0b460b486949384918484b380b38143b652605264b143b1a0b150b140b1b671b251b051b731b031 box19941_25_gram292_run0_eq (box19941_25_gram292_run32_eq)

def box19941_25_gram292 : Tree 12 := .close 47 0x906460539043536290626052653253b160b1b67163519041923164b061b0b6a0b68032502150b730a6306320531071baa3b4a1b461b4a0b460b486949384918484b380b38143b652605264b143b1a0b150b140b1b671b251b051b731b031
private theorem box19941_25_gram292_checked : box19941_25_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram291_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram292_run (by decide +kernel)

private def box19941_25_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram291_right.bind (run row19941Orientation.signs 24 0x60b42153b6716120b6a7a3b460b4605250b140b1b6714351a051534171baa1b470b3b073a5b154b170b150b1b051b731))).map Grid.toRows)
private def box19941_25_gram293_run0 : Option (Grid 12) := box19941_25_gram293_run0Rows.map Grid.ofRows
private theorem box19941_25_gram293_run0_eq : (box19941_25_gram291_right.bind (run row19941Orientation.signs 24 0x60b42153b6716120b6a7a3b460b4605250b140b1b6714351a051534171baa1b470b3b073a5b154b170b150b1b051b731)) = box19941_25_gram293_run0 := by decide +kernel

private theorem box19941_25_gram293_run : box19941_25_gram291_right.bind (run row19941Orientation.signs 24 0x60b42153b6716120b6a7a3b460b4605250b140b1b6714351a051534171baa1b470b3b073a5b154b170b150b1b051b731) = box19941_25_gram293_run0 :=
  box19941_25_gram293_run0_eq

private def box19941_25_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram293_run0 0 0 3 11 (-112192280715561) false).map Grid.toRows)
private def box19941_25_gram293_left : Option (Grid 12) := box19941_25_gram293_leftRows.map Grid.ofRows
private theorem box19941_25_gram293_left_eq : splitChild? row19941Orientation.signs box19941_25_gram293_run0 0 0 3 11 (-112192280715561) false = box19941_25_gram293_left := by decide +kernel

private def box19941_25_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram293_run0 0 0 3 11 (-112192280715561) true).map Grid.toRows)
private def box19941_25_gram293_right : Option (Grid 12) := box19941_25_gram293_rightRows.map Grid.ofRows
private theorem box19941_25_gram293_right_eq : splitChild? row19941Orientation.signs box19941_25_gram293_run0 0 0 3 11 (-112192280715561) true = box19941_25_gram293_right := by decide +kernel

private def box19941_25_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram293_left.bind (run row19941Orientation.signs 32 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0b6806180b6a761b48694918481738073605250b140b1b67184b064b0a630612071bab6a760b487b381b380b370b3b0736532b671b73164b0a630632061203210))).map Grid.toRows)
private def box19941_25_gram294_run0 : Option (Grid 12) := box19941_25_gram294_run0Rows.map Grid.ofRows
private theorem box19941_25_gram294_run0_eq : (box19941_25_gram293_left.bind (run row19941Orientation.signs 32 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0b6806180b6a761b48694918481738073605250b140b1b67184b064b0a630612071bab6a760b487b381b380b370b3b0736532b671b73164b0a630632061203210)) = box19941_25_gram294_run0 := by decide +kernel

private def box19941_25_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram294_run0.bind (run row19941Orientation.signs 24 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0))).map Grid.toRows)
private def box19941_25_gram294_run32 : Option (Grid 12) := box19941_25_gram294_run32Rows.map Grid.ofRows
private theorem box19941_25_gram294_run32_eq : (box19941_25_gram294_run0.bind (run row19941Orientation.signs 24 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0)) = box19941_25_gram294_run32 := by decide +kernel

private theorem box19941_25_gram294_run : box19941_25_gram293_left.bind (run row19941Orientation.signs 56 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0b6806180b6a761b48694918481738073605250b140b1b67184b064b0a630612071bab6a760b487b381b380b370b3b0736532b671b73164b0a630632061203210) = box19941_25_gram294_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0b6806180b6a761b48694918481738073605250b140b1b67184b064b0a630612071bab6a760b487b381b380b370b3b0736532b671b73164b0a630632061203210 box19941_25_gram294_run0_eq (box19941_25_gram294_run32_eq)

def box19941_25_gram294 : Tree 12 := .close 56 0x8094906292b1b980b26560b49062927197617261b680618061b486949184908472536052653264b197816351904184b0b6806180b6a761b48694918481738073605250b140b1b67184b064b0a630612071bab6a760b487b381b380b370b3b0736532b671b73164b0a630632061203210
private theorem box19941_25_gram294_checked : box19941_25_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram293_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram294_run (by decide +kernel)

private def box19941_25_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram293_right.bind (run row19941Orientation.signs 12 0x654065306520531060b46052653250b140b1b03164b06320))).map Grid.toRows)
private def box19941_25_gram295_run0 : Option (Grid 12) := box19941_25_gram295_run0Rows.map Grid.ofRows
private theorem box19941_25_gram295_run0_eq : (box19941_25_gram293_right.bind (run row19941Orientation.signs 12 0x654065306520531060b46052653250b140b1b03164b06320)) = box19941_25_gram295_run0 := by decide +kernel

private theorem box19941_25_gram295_run : box19941_25_gram293_right.bind (run row19941Orientation.signs 12 0x654065306520531060b46052653250b140b1b03164b06320) = box19941_25_gram295_run0 :=
  box19941_25_gram295_run0_eq

def box19941_25_gram295 : Tree 12 := .close 12 0x654065306520531060b46052653250b140b1b03164b06320
private theorem box19941_25_gram295_checked : box19941_25_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram293_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram295_run (by decide +kernel)

def box19941_25_gram293 : Tree 12 := .split 24 0x60b42153b6716120b6a7a3b460b4605250b140b1b6714351a051534171baa1b470b3b073a5b154b170b150b1b051b731 3 11 (-112192280715561) box19941_25_gram294 box19941_25_gram295
private theorem box19941_25_gram293_checked : box19941_25_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram291_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram293_run box19941_25_gram293_left_eq box19941_25_gram293_right_eq box19941_25_gram294_checked box19941_25_gram295_checked

def box19941_25_gram291 : Tree 12 := .split 20 0xb6a7a0b4a6536153615265326320605250b140b1a34184b0b07370b1435143ba71baa5b4a1b454b1 1 11 (78169362169766) box19941_25_gram292 box19941_25_gram293
private theorem box19941_25_gram291_checked : box19941_25_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram290_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram291_run box19941_25_gram291_left_eq box19941_25_gram291_right_eq box19941_25_gram292_checked box19941_25_gram293_checked

private def box19941_25_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram290_right.bind (run row19941Orientation.signs 6 0x63206052b073703171baa1b4))).map Grid.toRows)
private def box19941_25_gram296_run0 : Option (Grid 12) := box19941_25_gram296_run0Rows.map Grid.ofRows
private theorem box19941_25_gram296_run0_eq : (box19941_25_gram290_right.bind (run row19941Orientation.signs 6 0x63206052b073703171baa1b4)) = box19941_25_gram296_run0 := by decide +kernel

private theorem box19941_25_gram296_run : box19941_25_gram290_right.bind (run row19941Orientation.signs 6 0x63206052b073703171baa1b4) = box19941_25_gram296_run0 :=
  box19941_25_gram296_run0_eq

private def box19941_25_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram296_run0 0 0 4 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram296_left : Option (Grid 12) := box19941_25_gram296_leftRows.map Grid.ofRows
private theorem box19941_25_gram296_left_eq : splitChild? row19941Orientation.signs box19941_25_gram296_run0 0 0 4 11 (66828389321169) false = box19941_25_gram296_left := by decide +kernel

private def box19941_25_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram296_run0 0 0 4 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram296_right : Option (Grid 12) := box19941_25_gram296_rightRows.map Grid.ofRows
private theorem box19941_25_gram296_right_eq : splitChild? row19941Orientation.signs box19941_25_gram296_run0 0 0 4 11 (66828389321169) true = box19941_25_gram296_right := by decide +kernel

private def box19941_25_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram296_left.bind (run row19941Orientation.signs 32 0x71bab6a76375b7546152653274ba6375b754653263756532637565326375653274ba637565326375b754653264b074bab6a76375b754653263756532b671a671435175ba74ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_25_gram297_run0 : Option (Grid 12) := box19941_25_gram297_run0Rows.map Grid.ofRows
private theorem box19941_25_gram297_run0_eq : (box19941_25_gram296_left.bind (run row19941Orientation.signs 32 0x71bab6a76375b7546152653274ba6375b754653263756532637565326375653274ba637565326375b754653264b074bab6a76375b754653263756532b671a671435175ba74ba71baa5b4a1b454b140b1)) = box19941_25_gram297_run0 := by decide +kernel

private def box19941_25_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram297_run0.bind (run row19941Orientation.signs 8 0x71bab6a76375b7546152653274ba6375))).map Grid.toRows)
private def box19941_25_gram297_run32 : Option (Grid 12) := box19941_25_gram297_run32Rows.map Grid.ofRows
private theorem box19941_25_gram297_run32_eq : (box19941_25_gram297_run0.bind (run row19941Orientation.signs 8 0x71bab6a76375b7546152653274ba6375)) = box19941_25_gram297_run32 := by decide +kernel

private theorem box19941_25_gram297_run : box19941_25_gram296_left.bind (run row19941Orientation.signs 40 0x71bab6a76375b7546152653274ba6375b754653263756532637565326375653274ba637565326375b754653264b074bab6a76375b754653263756532b671a671435175ba74ba71baa5b4a1b454b140b1) = box19941_25_gram297_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x71bab6a76375b7546152653274ba6375b754653263756532637565326375653274ba637565326375b754653264b074bab6a76375b754653263756532b671a671435175ba74ba71baa5b4a1b454b140b1 box19941_25_gram297_run0_eq (box19941_25_gram297_run32_eq)

private def box19941_25_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram297_run32 0 0 1 11 (78169362169766) false).map Grid.toRows)
private def box19941_25_gram297_left : Option (Grid 12) := box19941_25_gram297_leftRows.map Grid.ofRows
private theorem box19941_25_gram297_left_eq : splitChild? row19941Orientation.signs box19941_25_gram297_run32 0 0 1 11 (78169362169766) false = box19941_25_gram297_left := by decide +kernel

private def box19941_25_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram297_run32 0 0 1 11 (78169362169766) true).map Grid.toRows)
private def box19941_25_gram297_right : Option (Grid 12) := box19941_25_gram297_rightRows.map Grid.ofRows
private theorem box19941_25_gram297_right_eq : splitChild? row19941Orientation.signs box19941_25_gram297_run32 0 0 1 11 (78169362169766) true = box19941_25_gram297_right := by decide +kernel

private def box19941_25_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram297_left.bind (run row19941Orientation.signs 14 0x654065305310637560b46052653275b154b150b140b1b671b051b031))).map Grid.toRows)
private def box19941_25_gram298_run0 : Option (Grid 12) := box19941_25_gram298_run0Rows.map Grid.ofRows
private theorem box19941_25_gram298_run0_eq : (box19941_25_gram297_left.bind (run row19941Orientation.signs 14 0x654065305310637560b46052653275b154b150b140b1b671b051b031)) = box19941_25_gram298_run0 := by decide +kernel

private theorem box19941_25_gram298_run : box19941_25_gram297_left.bind (run row19941Orientation.signs 14 0x654065305310637560b46052653275b154b150b140b1b671b051b031) = box19941_25_gram298_run0 :=
  box19941_25_gram298_run0_eq

def box19941_25_gram298 : Tree 12 := .close 14 0x654065305310637560b46052653275b154b150b140b1b671b051b031
private theorem box19941_25_gram298_checked : box19941_25_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram297_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram298_run (by decide +kernel)

private def box19941_25_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram297_right.bind (run row19941Orientation.signs 32 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a675637561b460b4b654653275b164b06370b6a760b4a6536532b671a051a341703164b0613071bab6a76375a5b4a1b460b46052653275b154b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_25_gram299_run0 : Option (Grid 12) := box19941_25_gram299_run0Rows.map Grid.ofRows
private theorem box19941_25_gram299_run0_eq : (box19941_25_gram297_right.bind (run row19941Orientation.signs 32 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a675637561b460b4b654653275b164b06370b6a760b4a6536532b671a051a341703164b0613071bab6a76375a5b4a1b460b46052653275b154b150b140b1b671b051b731)) = box19941_25_gram299_run0 := by decide +kernel

private def box19941_25_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram299_run0.bind (run row19941Orientation.signs 20 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a6756375))).map Grid.toRows)
private def box19941_25_gram299_run32 : Option (Grid 12) := box19941_25_gram299_run32Rows.map Grid.ofRows
private theorem box19941_25_gram299_run32_eq : (box19941_25_gram299_run0.bind (run row19941Orientation.signs 20 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a6756375)) = box19941_25_gram299_run32 := by decide +kernel

private theorem box19941_25_gram299_run : box19941_25_gram297_right.bind (run row19941Orientation.signs 52 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a675637561b460b4b654653275b164b06370b6a760b4a6536532b671a051a341703164b0613071bab6a76375a5b4a1b460b46052653275b154b150b140b1b671b051b731) = box19941_25_gram299_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a675637561b460b4b654653275b164b06370b6a760b4a6536532b671a051a341703164b0613071bab6a76375a5b4a1b460b46052653275b154b150b140b1b671b051b731 box19941_25_gram299_run0_eq (box19941_25_gram299_run32_eq)

def box19941_25_gram299 : Tree 12 := .close 52 0xa671a65161b0b630652060a761b4a0b4b054b063b6535062653264b1b6a163b0613060a7a675637561b460b4b654653275b164b06370b6a760b4a6536532b671a051a341703164b0613071bab6a76375a5b4a1b460b46052653275b154b150b140b1b671b051b731
private theorem box19941_25_gram299_checked : box19941_25_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram297_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram299_run (by decide +kernel)

def box19941_25_gram297 : Tree 12 := .split 40 0x71bab6a76375b7546152653274ba6375b754653263756532637565326375653274ba637565326375b754653264b074bab6a76375b754653263756532b671a671435175ba74ba71baa5b4a1b454b140b1 1 11 (78169362169766) box19941_25_gram298 box19941_25_gram299
private theorem box19941_25_gram297_checked : box19941_25_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram297_run box19941_25_gram297_left_eq box19941_25_gram297_right_eq box19941_25_gram298_checked box19941_25_gram299_checked

private def box19941_25_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram296_right.bind (run row19941Orientation.signs 32 0xa971a961976161a7a67575b4a974a67491746152653297b1b7a174a164b0637074bab6a7617560759184b75475a1a671703184b075ba74ba71baa9b4a5b4a1b474b154b140b1))).map Grid.toRows)
private def box19941_25_gram300_run0 : Option (Grid 12) := box19941_25_gram300_run0Rows.map Grid.ofRows
private theorem box19941_25_gram300_run0_eq : (box19941_25_gram296_right.bind (run row19941Orientation.signs 32 0xa971a961976161a7a67575b4a974a67491746152653297b1b7a174a164b0637074bab6a7617560759184b75475a1a671703184b075ba74ba71baa9b4a5b4a1b474b154b140b1)) = box19941_25_gram300_run0 := by decide +kernel

private def box19941_25_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram300_run0.bind (run row19941Orientation.signs 3 0xa971a9619761))).map Grid.toRows)
private def box19941_25_gram300_run32 : Option (Grid 12) := box19941_25_gram300_run32Rows.map Grid.ofRows
private theorem box19941_25_gram300_run32_eq : (box19941_25_gram300_run0.bind (run row19941Orientation.signs 3 0xa971a9619761)) = box19941_25_gram300_run32 := by decide +kernel

private theorem box19941_25_gram300_run : box19941_25_gram296_right.bind (run row19941Orientation.signs 35 0xa971a961976161a7a67575b4a974a67491746152653297b1b7a174a164b0637074bab6a7617560759184b75475a1a671703184b075ba74ba71baa9b4a5b4a1b474b154b140b1) = box19941_25_gram300_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa971a961976161a7a67575b4a974a67491746152653297b1b7a174a164b0637074bab6a7617560759184b75475a1a671703184b075ba74ba71baa9b4a5b4a1b474b154b140b1 box19941_25_gram300_run0_eq (box19941_25_gram300_run32_eq)

def box19941_25_gram300 : Tree 12 := .close 35 0xa971a961976161a7a67575b4a974a67491746152653297b1b7a174a164b0637074bab6a7617560759184b75475a1a671703184b075ba74ba71baa9b4a5b4a1b474b154b140b1
private theorem box19941_25_gram300_checked : box19941_25_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram296_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram300_run (by decide +kernel)

def box19941_25_gram296 : Tree 12 := .split 6 0x63206052b073703171baa1b4 4 11 (66828389321169) box19941_25_gram297 box19941_25_gram300
private theorem box19941_25_gram296_checked : box19941_25_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram290_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram296_run box19941_25_gram296_left_eq box19941_25_gram296_right_eq box19941_25_gram297_checked box19941_25_gram300_checked

def box19941_25_gram290 : Tree 12 := .split 10 0x653265206320605250b1b073708187b381b3b731 4 11 (61157902896870) box19941_25_gram291 box19941_25_gram296
private theorem box19941_25_gram290_checked : box19941_25_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram289_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram290_run box19941_25_gram290_left_eq box19941_25_gram290_right_eq box19941_25_gram291_checked box19941_25_gram296_checked

private def box19941_25_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram289_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_25_gram301_run0 : Option (Grid 12) := box19941_25_gram301_run0Rows.map Grid.ofRows
private theorem box19941_25_gram301_run0_eq : (box19941_25_gram289_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_25_gram301_run0 := by decide +kernel

private theorem box19941_25_gram301_run : box19941_25_gram289_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_25_gram301_run0 :=
  box19941_25_gram301_run0_eq

def box19941_25_gram301 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_25_gram301_checked : box19941_25_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram289_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram301_run (by decide +kernel)

def box19941_25_gram289 : Tree 12 := .split 2 0xb251b051 3 11 (-106521794291262) box19941_25_gram290 box19941_25_gram301
theorem box19941_25_gram289_checked : box19941_25_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram288_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram289_run box19941_25_gram289_left_eq box19941_25_gram289_right_eq box19941_25_gram290_checked box19941_25_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
